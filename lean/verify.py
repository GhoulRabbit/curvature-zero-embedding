"""Run from a Lean 4.19.0 environment with the matching mathlib on LEAN_PATH."""
from pathlib import Path
import hashlib, os, re, subprocess, sys, tempfile

root = Path(__file__).resolve().parent
modules = ("OuterWeights", "Descent", "ConcretePath")
lean = os.environ.get("LEAN", "lean")
version = subprocess.run([lean, "--version"], check=True, capture_output=True).stdout.decode()
if "version 4.19.0," not in version and "version 4.19.0 " not in version:
    raise RuntimeError(version)
print("Lean 4.19.0")
declarations = []
allowed = {"propext", "Quot.sound", "Classical.choice"}
with tempfile.TemporaryDirectory() as tmp:
    work = Path(tmp)
    deps = [str(Path(d).resolve()) for d in os.environ.get("LEAN_PATH","").split(os.pathsep) if d]
    env = dict(os.environ, LEAN_PATH=os.pathsep.join([tmp] + deps))
    def run(*args):
        p = subprocess.run([lean, "-j", "1", "-DwarningAsError=true", *args],
            cwd=work, env=env, capture_output=True)
        log = (p.stdout+p.stderr).decode("utf-8","replace").replace("\r","")
        if p.returncode != 0:
            raise RuntimeError(log)
        return log.strip()
    for module in modules:
        data = (root/(module+".lean")).read_bytes().replace(b"\r\n",b"\n")
        src = data.decode("utf8")
        if re.search(r"\b(sorry|admit|axiom|opaque|unsafe|native_decide|set_option)\b",src):
            raise RuntimeError(module)
        (work/(module+".lean")).write_bytes(data)
        names = re.findall(r"(?m)^theorem ([\w.']+)",src)
        prefix = "OuterWeights.Path." if module == "ConcretePath" else "OuterWeights."
        declarations.extend(prefix+n for n in names)
        log = run("-o", module+".olean", module+".lean")
        if log: raise RuntimeError(log)
        print(module, len(names), hashlib.sha256(data).hexdigest())
    if len(set(declarations))!=len(declarations): raise RuntimeError("duplicate")
    code = "\n".join(["import Descent", "import ConcretePath"] +
        ["#print axioms "+n for n in declarations])+"\n"
    (work/"Check.lean").write_bytes(code.encode())
    lines = run("Check.lean").splitlines()
    for name, row in zip(declarations,lines,strict=True):
        if not row.startswith("'"+name+"' "): raise RuntimeError(row)
        if "depends on axioms: [" in row:
            deps = {n.strip() for n in row.split("[",1)[1].rstrip("]").split(",")}
            if not deps <= allowed: raise RuntimeError(row)
        elif "does not depend on any axioms" not in row: raise RuntimeError(row)
        print(row)
print("Checked",len(declarations),"theorems.")
