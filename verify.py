"""Finite consistency checks for 'Smooth isometric embedding in six dimensions at curvature zeros of three-manifolds'.

Run: python -I verify.py    (Python 3.10+, no third-party packages).
All identities use exact rational arithmetic. This is not a PDE proof.
"""
from fractions import Fraction as Q
from itertools import product, combinations, combinations_with_replacement

if not __debug__:
    raise RuntimeError("Please run without -O so that all assertions execute.")


# A polynomial is a sparse dict from exponent tuples to coefficients.
def plus(*polys):
    ans = {}
    for p in polys:
        for mon, c in p.items():
            ans[mon] = ans.get(mon, 0) + c
    return {mon: c for mon, c in ans.items() if c}


def scale(k, p):
    return {m: k * c for m, c in p.items() if k * c}


def prod(*polys):
    result = polys[0]
    for p in polys[1:]:
        r = {}
        for m, a in result.items():
            for n, b in p.items():
                e = tuple(i + j for i, j in zip(m, n, strict=True))
                r[e] = r.get(e, 0) + a * b
        result = {m: a for m, a in r.items() if a}
    return result


def var(i, d):
    return {tuple(int(j == i) for j in range(d)): Q(1)}


def step(i, p, delta):
    r = {}
    for m, c in p.items():
        u = list(m)
        u[i] += delta
        if u[i] >= 0:
            r[tuple(u)] = c / u[i] if delta == 1 else c * m[i]
    return r


def diff(i, p):
    return step(i, p, -1)


def integ(i, p):
    return step(i, p, 1)


D = range(3)


def jet_tests():
    count = 0
    for h in range(3, 10):
        for a in range(h + 1):
            for b in range(h + 1 - a):
                for s, t in combinations_with_replacement(D, 2):
                    f = [[{} for _ in D] for _ in D]
                    f[s][t] = f[t][s] = {(a, b, h-a-b): Q(1)}
                    U, w, tan = [], [], []
                    for i in D:
                        j, k = (i+1) % 3, (i+2) % 3
                        U.append(scale(Q(1, 2), plus(
                            integ(j, f[i][j]), integ(k, f[i][k]),
                            scale(-1, diff(i, integ(j, integ(k, f[j][k])))))))
                        w.append(plus(diff(i, U[i]), scale(Q(-1, 2), f[i][i])))
                        tan.append(plus(U[i], scale(-1, prod(var(i, 3), w[i]))))
                    for i in D:
                        for j in D:
                            change = plus(diff(i, tan[j]), diff(j, tan[i]),
                                          prod(var(i, 3), diff(j, w[i])),
                                          prod(var(j, 3), diff(i, w[j])))
                            assert change == f[i][j]
                    count += 1
    print("Homogeneous jet corrections, degrees 3 through 9:", count, "basis inputs")


def bianchi_tests():
    # Simultaneous polynomial identities in n, x, ell and the six entries of A.
    n, x, ell = [[var(i + j, 15) for i in D] for j in (0, 3, 6)]
    A = [[None] * 3 for _ in D]
    for k, (i, j) in enumerate(combinations_with_replacement(D, 2)):
        A[i][j] = A[j][i] = var(9+k, 15)

    def form(u, v):
        return plus(*(prod(u[i], A[i][j], v[j]) for i in D for j in D))

    def dot(u, v):
        return plus(*(prod(u[i], v[i]) for i in D))

    p, t = dot(n, x), dot(ell, x)
    F = plus(prod(form(n, n), t, t),
             scale(Q(-4, 5), prod(form(n, ell), t, p)),
             scale(Q(1, 10), prod(form(ell, ell), p, p)))
    assert not plus(*(diff(i, diff(i+3, F)) for i in D))
    # Check the other rank-one candidate with nine free entries of L.
    L = [[var(6+3*i+j, 15) for j in D] for i in D]
    z = plus(*(prod(n[i], L[i][j], x[j]) for i in D for j in D))
    tr = plus(*(L[i][i] for i in D))
    square = plus(*(prod(n[i], L[i][j], L[j][k], x[k])
                    for i, j, k in product(D, repeat=3)))
    Dz2 = plus(*(diff(i, diff(i+3, prod(z, z))) for i in D))
    assert Dz2 == scale(2, plus(square, prod(tr, z)))
    print("Bianchi identities for the two primitive degrees: exact")


def frames():
    for case in (1, 2):
        vals = [Q(1, 10), Q(3, 10), Q(3, 5)] if case == 1 else [-3, 1, 2]
        for j, k in combinations(D, 2):
            x, y = vals[j], vals[k]
            c = x*y if case == 1 else Q(x+y, 3)
            A, C = c-Q(2, 5)*y, c-Q(2, 5)*x
            B = c-Q(1, 5)*(x+y) + (Q(1, 20) if case == 1 else 0)
            # In case 1 the multiplier may have either sign. In case 2 it is negative.
            for sign in ([-1, 1] if case == 1 else [-1]):
                assert A*C > B*B or sign*B < 0 or A*C < 0
    # Hyperbolicity via the real characteristic polynomial of TH.
    count = 0
    for a, b, c in product(range(-8, 9), repeat=3):
        # All roots real and nonnegative iff discriminant, sum and product are nonnegative.
        nonnegative = (b*b - (b*b-a*c) >= 0 and b >= 0 and b*b-a*c >= 0)
        condition = a*c-b*b > 0 or b < 0 or a*c < 0
        assert condition == (not nonnegative)
        count += 1
    print("Frame limits: both cases. Binary Hamilton sign grid:", count)


def schur():
    # Work with independent eta and c; cross-multiply to avoid division.
    x, y, z, a, b, c = [var(i, 6) for i in range(6)]
    a00, a11, a22 = scale(-2, prod(a, x)), scale(-2, prod(b, y)), scale(-2, prod(c, z))
    det = plus(prod(a00, a11, a22), scale(2, prod(x, y, z)),
               scale(-1, prod(a00, x, x)), scale(-1, prod(a11, y, y)),
               scale(-1, prod(a22, z, z)))
    # -det / (2 det D) = a*x + (x*y*z + b*y^3 + c*z^3) / (x^2-4*b*c*y*z)
    denom = plus(prod(x, x), scale(-4, prod(b, c, y, z)))
    assert scale(Q(1, 2), det) == plus(prod(a, x, denom), prod(x, y, z),
                                       prod(b, y, y, y), prod(c, z, z, z))
    print("Scalar Schur complement: polynomial identity in all six variables")


def scales():
    delta = Q(1, 16)
    cost = 1-2*delta
    assert cost == Q(7, 8) and 1-2*cost == Q(-3, 4)
    assert 1-3*cost < -1 and delta*(100-1) > 1
    assert Q(1, 64)*2 < delta and Q(3, 4) > Q(1, 2)
    # A >= 10000. For l=ceil(2^-26*(2^18*A+2)), D*=l+d+4, d<A/100, so D* <= A/64.
    amin = 10000
    assert Q(amin, 100)+Q(amin, 256)+Q(2, 2**26)+5 < Q(amin, 64)
    assert Q(1, 100)+Q(1, 256) < Q(1, 64)
    # K < A/100 and each correction tail must be small against N^(-5A/6).
    assert 2*Q(1, 100)+Q(4, amin)+Q(2, 64)-1 < -Q(5, 6)
    assert Q(128, 64) == 2
    # Each residual exponent minus the target exponent is bounded by an affine
    # function of A. Check its slope and value at the lower endpoint.
    worst = None
    for j in range(256):
        u, v = 1+Q(3*j, 5), 1+Q(3*(j+1), 5)
        nj, Lj = 1+Q(j, 256), 1+Q(2*j+1, 512)
        assert Lj-nj == Q(1, 512) and Lj < 2
        assert nj-Q(1, 512) >= Q(1, 64)
        for constant, slope in [(2, -512+v),
                                (2, -Q(4, 5)+Q(2, 64)-u+v),
                                (2, -512+Q(2, 64)-u+v),
                                (7, Q(4, 64)-2*u+v)]:
            assert slope < 0
            value = constant + slope*amin
            assert value < -2
            worst = value if worst is None else max(worst, value)
    assert v > 128 and v*amin > 128*(amin+1)
    print("Block estimates: all 1,024 affine inequalities for A >= 10000")
    print("Maximum exponent excess at 10000:", worst)




def homogeneous_curvature():
    # Basis for divergence-free symmetric matrices of each degree. Free data:
    # a symmetric 2x2 block everywhere, plus three entries on the plane.
    x = [var(i, 3) for i in D]
    biv = [(1, 2), (2, 0), (0, 1)]
    ix = {(a, b): (i, 1) for i, (a, b) in enumerate(biv)}
    ix.update({(b, a): (i, -1) for i, (a, b) in enumerate(biv)})
    total = 0
    trace = set()
    tangent = set()
    fourth = set()
    for m in range(2, 9):
        count = 0
        for i, j in combinations_with_replacement(D, 2):
            for a in range(m+1):
                for b in range(m+1-a):
                    if j == 2 and a+b != m:
                        continue
                    M = [[{} for _ in D] for _ in D]
                    M[i][j] = M[j][i] = {(a, b, m-a-b): Q(1)}
                    for k in D:
                        M[2][k] = M[k][2] = plus(M[2][k], scale(-1, integ(2, plus(
                            diff(0, M[0][k]), diff(1, M[1][k])))))
                    if m == 3 and a == 0 and b == 2:
                        assert j < 2
                        tangent.add((i,j))
                        for l, k in combinations_with_replacement(D, 2):
                            assert all(ind[2] for ind in M[l][k])
                            assert M[l][k].get((0,2,1),0) == int((i,j)==(l,k))
                    if m == 4 and a == 0 and b == 4:
                        fourth.add((i,j))
                        for l, k in combinations_with_replacement(D, 2):
                            assert M[l][k].get((0,4,0),0) == int((i,j)==(l,k))
                    if m == 3 and a+b == m:
                        trace.add((i, j, a))
                        for l, k in combinations_with_replacement(D, 2):
                            at_plane = {ind: c for ind, c in M[l][k].items() if not ind[2]}
                            assert at_plane == ({(a, b, 0): Q(1)} if (i, j) == (l, k) else {})
                    for k in D:
                        assert not plus(*(diff(l, M[k][l]) for l in D))

                    def R(i, k, j, l):
                        if i == k or j == l:
                            return {}
                        r, sign = ix[i, k]
                        v, sign2 = ix[j, l]
                        return scale(sign*sign2, M[r][v])

                    h = [[scale(Q(-2, (m+2)*(m+3)), plus(*(
                        prod(R(r, k, v, l), x[k], x[l]) for k, l in product(D, repeat=2))))
                        for v in D] for r in D]
                    for r in D:
                        assert not plus(*(prod(h[r][k], x[k]) for k in D))
                    for r, (i1, j1) in enumerate(biv):
                        for k, (p, q) in enumerate(biv):
                            rec = scale(Q(1, 2), plus(diff(j1, diff(p, h[i1][q])),
                                diff(i1, diff(q, h[j1][p])),
                                scale(-1, diff(j1, diff(q, h[i1][p]))),
                                scale(-1, diff(i1, diff(p, h[j1][q])))))
                            assert rec == M[r][k]
                    count += 1
        assert count == 3*(m+1)*(m+4)//2
        total += count
    assert len(trace) == 24 and len(tangent)==3 and len(fourth)==6
    print("Curvature reconstruction, degrees 2 to 8:", total,
          "basis inputs including all", len(trace), "cubic trace directions")


def planar_cubics():
    # The discriminant of x^3-3xy^2 and 3x^2y-y^3 in a variable pencil.
    a, b = var(0, 2), var(1, 2)
    A, B, C, E = a, scale(3, b), scale(-3, a), scale(-1, b)
    disc = plus(prod(B, B, C, C), scale(-4, prod(A, C, C, C)),
                scale(-4, prod(B, B, B, E)), scale(-27, prod(A, A, E, E)),
                scale(18, prod(A, B, C, E)))
    norm = plus(prod(a, a), prod(b, b))
    assert disc == scale(108, prod(norm, norm))
    print("Every nonzero member of the example pencil has positive discriminant")


def normal_form():
    """Construct J by finite conjugation. Check its equation in the original chart."""
    import random
    from math import factorial
    rng = random.Random(2601214)
    t, u, w, v, z = [var(i, 5) for i in range(5)]

    def weight(m):
        return 3*(m[0]+m[1]+m[3])+2*(m[2]+m[4])

    def cut(p, k=10, j=0):
        return {m: c for m, c in p.items() if j <= weight(m) <= k and c}

    def bracket(q, a, degree=1):
        # {zeta*q, zeta^degree*a}/zeta^degree
        qd = [diff(i, q) for i in range(5)]
        ad = [diff(i, a) for i in range(5)]
        ql = plus(q, scale(-1, prod(u, qd[1])), scale(-1, prod(v, qd[3])))
        al = plus(scale(degree, a), scale(-1, prod(u, ad[1])), scale(-1, prod(v, ad[3])))
        return cut(plus(prod(qd[1], ad[0]), scale(-1, prod(qd[0], ad[1])),
                        prod(qd[3], ad[2]), scale(-1, prod(qd[2], ad[3])),
                        prod(ql, ad[4]), scale(-1, prod(qd[4], al))))

    def lie(g, f):
        result = f
        a = f
        for i in range(1, 5):
            a = bracket(g, a)
            if not a:
                break
            result = plus(result, scale(Q(1, factorial(i)), a))
        return result

    def generator(f, gamma):
        # Invert rotation on the nonconstant Fourier modes of oscillator degree <= 3.
        def rot(p):
            return plus(scale(2, prod(u, diff(0, p))),
                        scale(-2*gamma, prod(t, diff(1, p))))
        out = {}
        for k in (1, 2, 3):
            terms = {m: c for m, c in f.items() if m[0]+m[1] == k}
            first = rot(terms)
            if k == 1:
                g = scale(-Q(1, 4*gamma), first)
            elif k == 2:
                g = scale(-Q(1, 16*gamma), first)
            else:
                # (L^2+4g)(L^2+36g)=0
                g = scale(-Q(1, 144*gamma*gamma),
                          plus(rot(rot(first)), scale(40*gamma, first)))
            assert rot(plus(terms, scale(-1, rot(g)))) == {}
            out = plus(out, g)
        return out

    all_mons = [m for m in product(range(4), range(4), range(6), range(4), range(6))
                if 7 <= weight(m) <= 10]
    count = 0
    for gamma, seed in product((1, 2, 5), range(4)):
        b = seed+1
        c = (seed % 3 - 1) * Q(b**3, 2)
        F = scale(gamma+1, plus(prod(w, w, w), scale(-3*b*b, prod(w, z, z)),
                                 scale(2*c, prod(z, z, z))))
        E = plus(prod(u, u), scale(gamma, prod(t, t)))
        e = plus(prod(v, v), scale(-1, F))
        q = plus(E, scale(-1, e), {m: Q(rng.randrange(-3, 4), 5) for m in all_mons})
        half_tu = scale(Q(1, 2), prod(t, u))
        Z = plus(z, half_tu)
        assert cut(bracket(q, Z, 0), 6) == plus(prod(v, v), F)
        f, gs = q, []
        for j in range(7, 11):
            part = cut(f, j, j)
            if j == 10:
                # Express the degree-six potential in Z=z+tu/2.
                part = plus(part, scale(-1, prod(diff(4, F), half_tu)))
            g = generator(part, gamma)
            gs.append(g)
            f = lie(g, f)
        assert not bracket(f, E)
        J = E
        for g in reversed(gs):
            J = lie(scale(-1, g), J)
        assert cut(J, 6) == E
        assert not bracket(q, J)
        assert bracket(q, J, 0) == prod(E, diff(4, F))
        assert cut(bracket(q, prod(Z, Z, Z), 0)) == scale(3, prod(z, z, plus(prod(v, v), F)))
        assert plus(prod(w, diff(2, F)), prod(z, diff(4, F))) == scale(3, F)
        count += 1
    print("Weight-ten normal forms:", count, "exact inputs over", len(all_mons), "allowed monomials")


def period():
    # e, V normalized by the switching energy. Include the limiting saddle.
    count = 0
    for i, j in product(range(100), range(75)):
        e, V = Q(i, 20), Q(j, 20)
        if e == V == 0:
            continue
        if e == 1 and 5*V != 3:
            continue
        if e != 1 and (1-e)*(5*V-3*e) <= 0:
            continue
        drift = 3*(2*V-e)-e*(5*V-3*e)
        assert drift == (6-5*e)*V + 3*e*(e-1)
        assert drift > 0
        if e <= 1 or 5*e >= 6:
            assert drift >= 3*e/5
        count += 1
    assert count > 2000
    # For y'=sqrt(1-y/3)/(1-y/2), y''=(4-y)/(12*(1-y/2)^3).
    y = var(0, 1)
    one = {(0,): Q(1)}
    a = plus(one, scale(-Q(1, 3), y))
    b = plus(one, scale(-Q(1, 2), y))
    numer = plus(prod(diff(0, a), b), scale(-2, prod(a, diff(0, b))))
    assert scale(6, numer) == plus(scale(4, one), scale(-1, y))
    print("Inverse-potential derivative and averaged drift signs:", count, "rational cases")


def flat_reference():
    # An oblique upper triangular frame and its inverse transpose.
    T = ((1, 2, -3), (0, 1, 3), (0, 0, 1))
    invT = ((1, 0, 0), (-2, 1, 0), (9, -3, 1))
    for i, j in product(D, repeat=2):
        assert sum(T[k][i]*invT[k][j] for k in D) == int(i == j)

    def velocity(i, t):
        # Rational parametrization of the circle.
        c, s = (1-t*t)/(1+t*t), 2*t/(1+t*t)
        f, g = (1+c)/2, (c-1)/2
        x = [f*T[k][i] - g*invT[k][i] for k in D]
        y = [f*T[k][i] + g*invT[k][i] for k in D] + [s*(k == i) for k in D]
        return x, y

    def dot(a, b):
        return sum(u*v for u, v in zip(a, b, strict=True))

    ts = [Q(k, 3) for k in range(-5, 6)]
    count = 0
    for (i, j), t, u in product(product(D, repeat=2), ts, ts):
        if i == j and t != u:
            continue
        x, y = velocity(i, t)
        xx, yy = velocity(j, u)
        assert dot(x, xx) == dot(y, yy)
        count += 1
    print("Oblique flat reference: Gram equalities for", count, "velocity pairs")


def multiplier():
    # Leading terms at the anisotropic scaling |nu| ~ |x|^(m/2).
    # Check the even-order cancellation by expansion, leaving D and sign free.
    x, y, z, u, v, Dv, sign = [var(i, 7) for i in range(7)]
    K0 = prod(u, v)
    count = 0
    for m in range(4, 23, 2):
        for a in range(m+1):
            for b in range(m+1-a):
                p = {(a, b, m-a-b, 0, 0, 0, 0): Q(1)}
                q = plus(K0, p)
                dily = plus(prod(x, diff(0, q)), prod(y, diff(1, q)))
                along = plus(scale(2, K0), scale(-1, dily))
                hz = plus(q, scale(-2, K0))
                e = plus(prod(sign, hz), scale(-2, prod(sign, Dv, along)),
                         prod(plus(sign, scale(4, prod(sign, Dv))), q),
                         scale(2, prod(sign, Dv, z, diff(2, p))))
                expect = plus(scale(2, prod(sign, p)),
                              scale(4+2*m, prod(sign, Dv, p)))
                assert e == expect
                count += 1
    print("Even-order multiplier: all", count, "monomial inputs in degrees 4 to 22")
    # xi_t,xi_w are dual to t=x+y and w=x-y.
    assert prod(plus(u, v), plus(u, scale(-1, v))) == plus(prod(u, u), scale(-1, prod(v, v)))
    h = prod(plus(x, y, z), plus(x, y, z))
    assert diff(2, h) == diff(0, h)
    # Change now to (x,y,z) = (t,w,z) after checking the original tilt.
    h = prod(plus(x, z), plus(x, z))
    # Direction (v_t,v_w,v_z)=(-1,r,1) kills the quadratic base term.
    r = var(5, 7)
    assert not plus(diff(2, h), scale(-1, diff(0, h)), prod(r, diff(1, h)))
    q2 = plus(prod(u, u), scale(-1, prod(v, v)), h)
    G0 = scale(-1, prod(y, v))
    HG = plus(*(plus(prod(diff(i+3, q2), diff(i, G0)),
                     scale(-1, prod(diff(i, q2), diff(i+3, G0)))) for i in (0, 1)))
    assert plus(HG, q2) == plus(prod(u, u), prod(v, v), h)
    # Weyl lower term including the scalar row normalization.
    dc = diff(2, h)
    lower, div = scale(2, dc), scale(-2, dc)
    row = scale(Q(-1, 2), plus(lower, scale(Q(-1, 2), div)))
    assert not plus(row, scale(Q(3, 2), dc))
    for m in range(4, 23, 2):
        qp = plus(scale(-1, prod(*([x]*m))), prod(*([y]*m)), prod(*([z]*m)))
        potential = plus(qp, scale(-1, prod(x, diff(0, qp))), prod(y, diff(1, qp)))
        assert potential == plus(scale(m-1, prod(*([x]*m))), scale(m+1, prod(*([y]*m))),
                                 prod(*([z]*m)))
    print("Tilted frequency, row normalization, oscillator and saddle identities")


def gluing():
    for l in range(2, 4098):
        a = 4*(l+2)
        beta = Q(11, 12)
        assert a-12 == 4*(l-1) and a-12 >= Q(l, 2)-beta >= 0
        assert 1+Q(l, 2)-Q(a, 2)+(2+beta)/2 < 0
        assert 1+beta-6+(2+beta)/2 < 0
        assert 1+beta <= 1+Q(l, 2)
        assert 1+beta+beta-max(3, Q(l, 2)) <= 0
    print("Mixed estimates: first 4,096 product lengths")



def slow_normal_form(plane=False):
    """Test both weights, including the pullback of Z in every generator."""
    from math import comb
    from functools import lru_cache
    import random
    rng = random.Random(47707 if plane else 47277)
    top, q0, slow = (7,4,1) if plane else (14,6,2)
    t, u, w, v, z = [var(i, 5) for i in range(5)]

    @lru_cache(None)
    def deg(m):
        return (q0//2)*(m[0]+m[1]+m[3])+slow*(m[2]+m[4])

    def fine(m):
        if plane: return 2*deg(m)
        return 4*(m[0]+m[1]+m[3])+3*m[2]+2*m[4]

    def trunc(f, a, b):
        return {m:c for m,c in f.items() if deg(m)<=a or fine(m)<=b}

    def shift(f, sign):
        # Substitute z + sign*t*u/2.
        out = {}
        for (i,j,k,l,n), val in f.items():
            for a in range(n+1):
                m = (i+a,j+a,k,l,n-a)
                if deg(m)>top:
                    break
                out[m] = out.get(m, 0) + comb(n,a)*Q(sign,2)**a * val
        return plus(out)

    def bracket(f, g, homog=1):
        # Compute {zeta f, zeta^homog g}/zeta^homog, truncated at top.
        out = {}
        def put(m, value):
            out[m] = out.get(m,0)+value
        for m, x in f.items():
            i,j,k,l,n = m
            d = deg(m)
            for p, y in g.items():
                a,b,c,h,r = p
                d1 = d+deg(p)
                if d1>top+q0:
                    continue
                if j*a-i*b:
                    put((i+a-1,j+b-1,k+c,l+h,n+r), (j*a-i*b)*x*y)
                if d1<=top+slow+q0//2 and l*c-k*h:
                    put((i+a,j+b,k+c-1,l+h-1,n+r), (l*c-k*h)*x*y)
                val = (1-j-l)*r-n*(homog-b-h)
                if d1<=top+slow and val:
                    put((i+a,j+b,k+c,l+h,n+r-1), val*x*y)
        return plus(out)

    def lie(g,f):
        a, out = f, f
        for i in range(1,11):
            a = scale(Q(1,i), bracket(g,a))
            if not a:
                return out
            out = plus(out,a)
        raise ArithmeticError("Lie series exceeded weight cutoff")

    def rot(f):
        return plus(scale(2, prod(u,diff(0,f))),scale(-2*gamma,prod(t,diff(1,f))))

    def generator(f):
        # mean projection = product_{l=1}^4(1+L^2/(4 gamma l^2))
        a, g = f, {}
        for l in range(1,5):
            v = scale(Q(1,4*gamma*l*l),rot(a))
            g = plus(g,scale(-1,v))
            a = plus(a,rot(v))
        assert not rot(a)
        assert not rot(plus(f,scale(-1,rot(g))))
        return g

    allowed = [m for m in product(range(5),range(5),range(8),range(5),range(8))
               if q0+1 <= deg(m) <= top and fine(m) >= 9]
    runs = 0
    for gamma,k,L,gcoef in [(1,1,1,1),(3,1,5,7),(7,6,9,-2),(2,3,5,-1),(1,0,4,-2),(2,0,7,3)]:
        F = plus(scale(k,prod(z,w,w)),scale(L,prod(w,w,w)),scale(gcoef,prod(z,z,z,z)))
        if plane:
            F = plus(scale(L,prod(w,w,w,w)),scale(k,prod(z,w,w,w)),
                     scale(-gamma-2,prod(z,z,w,w)),scale(gcoef,prod(z,z,z,z)),
                     scale(Q(1,2),prod(w,z,z,z)))
        E = plus(prod(u,u),scale(gamma,prod(t,t)))
        R = {m:Q(rng.choice([-3,-2,-1,1,2,3]),7) for m in allowed}
        q = plus(E,scale(-1,prod(v,v)),F,R)
        Z = plus(z,scale(Q(1,2),prod(t,u)))
        assert not trunc(plus(bracket(q,Z,0),scale(-1,prod(v,v)),scale(-1,F)),q0,8)
        f = q
        gs = []
        for j in range(q0+1,top+1):
            part = {m:c for m,c in shift(f,-1).items() if deg(m)==j}
            gen = shift(generator(part),1)
            assert all(deg(m)>=j and fine(m)>=9 for m in gen)
            gs.append(gen)
            f = lie(gen,f)
        assert not bracket(f,E)
        J = E
        for gen in reversed(gs):
            J = lie(scale(-1,gen),J)
        assert not trunc(plus(J,scale(-1,E)),q0,8)
        assert not bracket(q,J)
        assert not trunc(plus(bracket(q,J,0),scale(-1,prod(E,diff(4,F)))),7 if plane else 10,14)
        runs += 1
    print("Quartic plane normal forms to weight seven:" if plane else "Repeated-root normal forms to outer weight fourteen:", runs,
          "dense rational inputs each with",len(allowed),"higher monomials")


def plane_invariants():
    # For g(y)=sqrt(1+b*y-a*y^2), differentiate y*g explicitly, clearing denominators.
    y,b,a = [var(i,3) for i in D]
    one = {(0,0,0):Q(1)}
    u = plus(one,prod(b,y),scale(-1,prod(a,y,y)))
    # Numerator at step j represents (d/dy)^j[y*g] divided by u^(1/2-j).
    num = y
    for j in range(3):
        num = plus(prod(u,diff(0,num)),scale(Q(1,2)-j,prod(diff(0,u),num)))
    assert num == scale(-Q(3,4),prod(plus(scale(4,a),prod(b,b)),plus(one,scale(Q(1,2),prod(b,y)))))
    w,z,v = [var(i,3) for i in D]
    for i in range(5):
        f = prod(*([w]*i+[z]*(4-i)))
        assert plus(prod(w,diff(0,f)),prod(z,diff(1,f)))==scale(4,f)
    e,a,V = [var(i,3) for i in D]
    drift = plus(scale(4,prod(a,plus(scale(2,V),scale(-1,e)))),
                 prod(e,plus(scale(4,e),scale(-6,V))))
    rest = plus(prod(plus(scale(8,a),scale(-6,e)),plus(V,scale(-Q(2,3),e))),
                scale(Q(4,3),prod(a,e)))
    assert drift==rest
    # Rank of value and derivative at one or two distinct points, degree four.
    def rank(M):
        M=[[Q(x) for x in r] for r in M]
        row=0
        for j in range(len(M[0])):
            i=next((i for i in range(row,len(M)) if M[i][j]),None)
            if i is None: continue
            M[i],M[row]=M[row],M[i]
            for k in range(row+1,len(M)):
                q=M[k][j]/M[row][j]
                M[k]=[a-q*b for a,b in zip(M[k],M[row],strict=True)]
            row+=1
        return row
    for x in range(-8,9):
        for y in range(-8,9):
            rows=[]
            for t in [x,y]:
                rows.extend([[1,t,t*t,t**3,t**4],[0,1,2*t,3*t*t,4*t**3]])
            assert rank(rows)==(2 if x==y else 4)
    # Explicit equal exits. Covectors and their dual vectors are rows and columns.
    N=[[1,0,1],[1,1,1],[-2,-1,-1]]
    E=[[0,-1,-1],[-1,1,0],[1,1,1]]
    assert [[sum(a*b for a,b in zip(r,c)) for c in zip(*E)] for r in N]==[[int(i==j) for j in D] for i in D]
    assert [sum(N[i][s]*N[j][s] for s in range(2)) for i,j in combinations(D,2)]==[1,-2,-3]
    def potential(W,Z):
        return -(W-4*Z)*(W-9*Z)
    for i in [0,1]:
        z=E[0][i]-E[0][2]
        w=3*z+2*(E[1][i]-E[1][2])
        assert -potential(w*w,z*z)==[24,16][i]
    assert potential(Q(13,2),1)==Q(25,4) and potential(0,1)==-36
    print("Quartic period curvature, Euler and average identities. Binary quartic evaluation ranks on 289 pairs")

def double_pole():
    # The negative pole. R = eps + G, B = k W^2. A full rotation has mean B = R/2.
    e,G,B,d = [var(i,4) for i in range(4)]
    R = plus(e,G)
    V2 = plus(R,scale(-1,B))
    T = plus(V2,scale(-1,B),G)
    P = plus(B,scale(-4,G))
    f = plus(e,scale(-7,G))
    real = plus(prod(e,P), scale(28,prod(G,T)))
    def mean(p):
        assert all(m[2]<=1 for m in p)
        return plus(p,prod(diff(2,p),plus(scale(Q(1,2),R),scale(-1,B))))
    b = plus(e,scale(Q(-7,2),G))
    expect = plus(scale(Q(1,2),prod(b,b)),scale(Q(175,8),prod(G,G)))
    assert mean(T) == G and mean(P) == scale(Q(1,2),f)
    assert mean(real) == expect
    assert mean(plus(real,scale(2,prod(d,P,f)))) == plus(expect,prod(d,f,f))
    # All limiting frame choices, and dimensions of the exceptional sets.
    for aa,hh in product((-1,1),(-1,0,1)):
        ds = (1,1,-2)
        ts = [Q(1,3)]*3
        if hh>0:
            ts = (1,1,-1) if aa>0 else (1,-1,1)
        for j,k in combinations(D,2):
            if aa*ds[j]*ds[k]<0:
                main = hh*ts[j]*ts[k] if hh else aa*(ts[j]*ds[k]+ts[k]*ds[j])
                assert main < 0
    assert min(24,24-13+2+6) == 19
    assert 6*(21+28)-19 == 275
    # Endpoints of the two log-affine scale counts.
    for b in [3,4]:
        assert 4*b-2 <= Q(7,4)*2*b
        assert 2*b < 4*b-2 and 1+2*b-2*b >= Q(2*b,8)
    print("Double-root frame signs, endpoint weights and rotating drift: exact")


def saddle_polynomials():
    # Slow changes of base coordinates applied to a general cubic.
    k,L,w,z,a,b,c,d = [var(i,8) for i in range(8)]
    F = plus(prod(k,z,w,w), prod(L,w,w,w))
    shift = plus(prod(a,w,w),prod(b,z,w),prod(d,z,z))
    mult = plus(scale(-4,prod(a,w)),scale(-2,prod(b,z)),scale(4,prod(c,z)))
    change = plus(prod(mult,F),scale(-1,prod(shift,diff(2,F))),
                  scale(-1,prod(c,z,z,diff(3,F))))
    assert all(m[2]+m[3]==4 for m in change)
    assert {m:x for m,x in change.items() if m[2]==1} == scale(-2,prod(k,d,w,z,z,z))
    assert {m:x for m,x in change.items() if m[2]==4} == scale(-7,prod(L,a,w,w,w,w))
    assert not [m for m in change if m[2]==0]
    assert diff(5,change)==plus(scale(-5,prod(L,w,w,w,z)),scale(-4,prod(k,z,z,w,w)))
    assert diff(6,change)==plus(scale(4,prod(L,w,w,w,z)),scale(3,prod(k,z,z,w,w)))
    assert -5*3+4*4 == 1
    # Q=q1/(3 L^2 w) and Q'=q2/(3 L^2 w^2). Check 2F Q'+F_w Q=P0.
    q1 = plus(prod(k,L,w),scale(-2,prod(k,k,z)))
    q2 = plus(prod(diff(2,q1),w),scale(-1,q1))
    assert q2==scale(2,prod(k,k,z))
    assert plus(scale(2,prod(F,q2)),prod(w,diff(2,F),q1)) == prod(scale(3,prod(L,L,w,w)),diff(3,F))
    # Exact discriminant for the regularized linear saddle.
    y,U = [var(i,2) for i in range(2)]
    one = {(0,0):Q(1)}
    t = plus(one,scale(-1,y))
    b1 = plus(one,scale(-3,y))
    two = plus(scale(2,one),scale(-1,y))
    L0 = plus(prod(y,y,U,U),prod(two,b1,U),two)
    disc = plus(scale(4,prod(y,y)),scale(-1,prod(two,b1,b1)))
    assert disc==prod(t,t,plus(scale(9,y),scale(-2,one)))
    lin = plus(scale(2,prod(y,y,U)),prod(two,b1))
    assert scale(4,prod(y,y,L0))==plus(prod(lin,lin),prod(two,disc))
    # Strengthened inequality at x=0 via a(1-a) domination.
    # 8/3*(1-a+a^2) -4a^2+2a^3 has positive degree-3 Bernstein coefficients.
    from math import comb
    coef=[Q(8,3),-Q(8,3),-Q(4,3),Q(2)]
    bc=[sum(coef[j]*Q(comb(i,j),comb(3,j)) for j in range(i+1)) for i in range(4)]
    assert min(bc)>0
    # Identity for the full leading drift. Keep the H-linear error as a term.
    w,z,v,k,L,C,A,D,B=[var(i,9) for i in range(9)]
    one={(0,)*9:Q(1)}
    m=plus(one,scale(-1,A))
    l=plus(one,scale(2,D))
    n=plus(scale(Q(5,4),one),scale(2,prod(D,m)))
    z3=prod(z,z,z)
    z4=prod(z,z3)
    F=plus(prod(k,z,w,w),prod(L,w,w,w))
    H=plus(prod(v,v),scale(-1,F))
    e=plus(H,prod(C,z4))
    P0=diff(1,F)
    P=plus(P0,scale(-4,prod(C,z3)))
    T=plus(prod(v,v),F,scale(-1,prod(C,z4)))
    Xwv=plus(scale(-2,prod(v,v)),scale(-1,prod(w,diff(0,F))))
    assert Xwv==plus(scale(-5,prod(v,v)),scale(3,H),prod(z,P0))
    # f=a C z^4 - E. XG_b includes HP0. Substitute E=e.
    f=plus(prod(A,C,z4),scale(-1,e))
    B6=prod(B,z3)
    calc=plus(scale(4,prod(A,C,z3,T)),scale(-1,prod(e,P)),
              scale(2,prod(plus(prod(D,P),B6),f)),prod(l,H,P0),
              prod(n,C,z3,Xwv))
    goal=plus(prod(C,z3,plus(prod(plus(scale(8,A),scale(-5,n)),v,v),
                  scale(Q(1,4),prod(z,P0)),prod(plus(scale(4,l),scale(-4,A),scale(3,n)),H))),
              prod(m,C,plus(scale(4,prod(l,C)),scale(-2,B)),z3,z4),
              scale(-2,prod(B6,H)))
    assert calc==goal
    assert 8*Q(31,32)-5*(Q(5,4)+Q(1,32))>1
    print("Saddle bridge: coordinate map, pole cancellation, smoothing discriminant, drift exact")


def saddle_filtration():
    # t, u, w, v, z, for all low monomials at once
    mono = list(product(range(5),range(5),range(7),range(5),range(7)))
    dot = lambda m,w: sum(x*y for x,y in zip(m,w,strict=True))
    outer = (3,3,2,3,2)
    inner = (4,4,3,4,2)
    have = [m for m in mono if dot(m,outer)>=9 and dot(m,inner)<=10]
    assert set(have)=={(0,0,0,0,5),(1,0,0,0,3),(0,1,0,0,3),(0,0,0,1,3)}
    for m in mono:
        if dot(m,outer)<9 or m==(0,0,0,1,3):
            continue
        assert dot(m,inner)>=10 and dot(m,(2,2,2,2,1))>=5
        assert dot(m,(6,6,4,6,3))>=13
        if m[2]:
            assert dot(m,inner)>=11 and dot(m,(2,2,2,2,1))>=6
        if m[3]:
            assert dot(m,inner)>=11
    # rho=r^2, eta=r^b, h=r^c, p1=r^(c+1-2b). Worst cases c=2b.
    for b in (3,4):
        assert 4*b-2 <= 2+3*b
        for c in (2*b,2*b+1,4*b):
            p=c+1-2*b
            assert p>=1
            target=min(6+2*b,5+c)
            assert 2*p+4+2*b>=target+1
            assert 3*p+4+2*b>=target+2
            assert c+2+2*b>=target+1
            assert 2+b+c<=Q(11,6)*c
            assert 2*Q(11,12)==Q(11,6)
    print("Repeated-root endpoint orders, triple-root weights and quantum error bounds")


def saddle_smoothing():
    # Exact samples parameterized by y=-x q at x=-1. Recover s^2 indirectly.
    # V=v^2; A=delta (s^2+(V-1)^2/R^2), q=y, A=(1-y)/y^2.
    count=0
    for j in range(1,101):
        y=Q(j,100)
        for k in range(401):
            V=Q(k,40)
            X=y*y/(2-y)
            main=X*V*V+(1-3*y)*V+1
            E=4*Q(1,256)*y*X*V*V*(V-1)**2/(V+1)**2
            assert main>=0 and 2*E<=main
            assert (V-1)**2 <= 128*(V+1)*main
            assert main or (V==1 and y==1)
            count+=1
    print("Linear saddle lower bounds:",count,"exact grid pairs (diagnostic)")


def layer_identities():
    # alpha = lam (P dt + Q dr + dw); compute alpha wedge d alpha.
    t,r,w = [var(i,3) for i in D]
    one = {(0,0,0): Q(1)}
    lam = plus(one,t,r,prod(w,w))
    p = plus(prod(t,r),w,prod(t,w,w))
    q = plus(prod(r,w),t,prod(r,r,w))
    def wedge(q):
        a = [prod(lam,p),prod(lam,q),lam]
        terms = []
        for i in D:
            j,k = (i+1)%3,(i+2)%3
            terms.append(prod(a[i],plus(diff(j,a[k]),scale(-1,diff(k,a[j])))))
        return plus(*terms)
    count = 0
    for i,j,k in product(range(8),repeat=3):
        if i+j+k>7:
            continue
        h = {(i,j,k): Q(1)}
        delta = plus(wedge(plus(q,h)),scale(-1,wedge(q)))
        assert delta==prod(lam,lam,plus(diff(0,h),scale(-1,prod(p,diff(2,h))),prod(diff(2,p),h)))
        count+=1

    # Leading Hamilton identities with H=h^2 variable and V=V(t).
    t,s,u,v,h2,ht,hs,V,Vt,k,l = [var(i,11) for i in range(11)]
    basis = {(0,)*11: Q(1)}
    kinetic = plus(prod(u,u),scale(-1,prod(h2,v,v)))
    sym = plus(kinetic,V)
    def H(g):
        qt=plus(Vt,scale(-1,prod(ht,v,v)))
        qs=scale(-1,prod(hs,v,v))
        return plus(prod(diff(2,sym),diff(0,g)),prod(diff(3,sym),diff(1,g)),
                    scale(-1,prod(qt,diff(2,g))),scale(-1,prod(qs,diff(3,g))))
    a=scale(-1,prod(s,v))
    b=prod(t,u)
    assert plus(H(a),sym)==plus(prod(u,u),prod(h2,v,v),V,scale(-1,prod(s,hs,v,v)))
    assert plus(H(b),scale(-1,prod(l,sym)))==plus(
        prod(plus(scale(2,basis),scale(-1,l)),u,u),prod(l,h2,v,v),
        scale(-1,prod(l,V)),scale(-1,prod(t,Vt)),prod(t,ht,v,v))
    for sig in (1,-1):
        assert H(plus(a,b,scale(-sig,prod(k,u))))==plus(
            scale(2,prod(u,u)),scale(2,prod(h2,v,v)),scale(-1,prod(s,hs,v,v)),
            prod(plus(t,scale(-sig,k)),plus(prod(ht,v,v),scale(-1,Vt))))
    # Wave operator in the interior of a flat interval, before division by e.
    at,bs,h,tau,rho = [var(i,5) for i in range(5)]
    p=prod(at,plus(tau,prod(h,rho)))
    r=prod(bs,plus(tau,scale(-1,prod(h,rho))))
    assert plus(prod(p,r),prod(r,p))==scale(2,prod(at,bs,plus(prod(tau,tau),scale(-1,prod(h,h,rho,rho)))))
    # The example uses (-1,0),(1,0),(0,sqrt(3)); second component stored in units of sqrt(3).
    y=((-1,0),(1,0),(0,1))
    for eps in (Q(-1,10), Q(1,10)):
        for i in D:
            j,k=(i+1)%3,(i+2)%3
            val=sum((y[j][s]-y[i][s])*(y[k][s]-y[i][s])*a for s,a in enumerate((1,3*(1+eps))))
            assert val>=Q(17,10)
    print("Coframe transport:",count,"polynomial inputs. Layer multipliers, flat wave symbol and oscillating Hessian endpoints")

def fifth_form(ww,zz,rapid,gcoef,dense):
    """Test both weights, including the pullback of Z in every generator."""
    from math import comb
    from functools import lru_cache
    import random
    rng = random.Random(54781+ww*7+gcoef)
    top,q0,slow = 4*rapid-zz,2*rapid,zz
    if ww==zz: top=18
    t, u, w, v, z = [var(i, 5) for i in range(5)]

    @lru_cache(None)
    def deg(m):
        return rapid*(m[0]+m[1]+m[3])+ww*m[2]+zz*m[4]

    def fine(m):
        if ww!=zz: return 3*deg(m)
        return 5*(m[0]+m[1]+m[3])+4*m[2]+2*m[4]

    def trunc(f, a, b):
        return {m:c for m,c in f.items() if deg(m)<=a or fine(m)<=b}

    def shift(f, sign):
        # Substitute z + sign*t*u/2.
        out = {}
        for (i,j,k,l,n), val in f.items():
            for a in range(n+1):
                m = (i+a,j+a,k,l,n-a)
                if deg(m)>top:
                    break
                out[m] = out.get(m, 0) + comb(n,a)*Q(sign,2)**a * val
        return plus(out)

    def bracket(f, g, homog=1):
        # Compute {zeta f, zeta^homog g}/zeta^homog, truncated at top.
        out = {}
        def put(m, value):
            out[m] = out.get(m,0)+value
        for m, x in f.items():
            i,j,k,l,n = m
            d = deg(m)
            for p, y in g.items():
                a,b,c,h,r = p
                d1 = d+deg(p)
                if d1>top+q0:
                    continue
                if j*a-i*b:
                    put((i+a-1,j+b-1,k+c,l+h,n+r), (j*a-i*b)*x*y)
                if d1<=top+ww+q0//2 and l*c-k*h:
                    put((i+a,j+b,k+c-1,l+h-1,n+r), (l*c-k*h)*x*y)
                val = (1-j-l)*r-n*(homog-b-h)
                if d1<=top+slow and val:
                    put((i+a,j+b,k+c,l+h,n+r-1), val*x*y)
        return plus(out)

    def lie(g,f):
        a, out = f, f
        for i in range(1,11):
            a = scale(Q(1,i), bracket(g,a))
            if not a:
                return out
            out = plus(out,a)
        raise ArithmeticError("Lie series exceeded weight cutoff")

    def rot(f):
        return plus(scale(2, prod(u,diff(0,f))),scale(-2*gamma,prod(t,diff(1,f))))

    def generator(f):
        # mean projection = product_{l=1}^6(1+L^2/(4 gamma l^2))
        a, g = f, {}
        for l in range(1,7):
            v = scale(Q(1,4*gamma*l*l),rot(a))
            g = plus(g,scale(-1,v))
            a = plus(a,rot(v))
        assert not rot(a)
        assert not rot(plus(f,scale(-1,rot(g))))
        return g

    allowed = [m for m in product(range(7),range(7),range(10),range(7),range(10))
               if (9 if ww==zz else q0+1) <= deg(m) <= top and fine(m)>=13]
    if not dense:
        allowed=rng.sample(allowed,min(63,len(allowed)))
    for gamma,k,L in [(3,2,5)]:
        if ww==zz:
            F=plus(scale(k,prod(z,w,w)),scale(L,prod(w,w,w)),scale(gcoef,prod(z,z,z,z,z)),prod(z,z,z,z,z,z))
        elif ww==6:
            F=plus(scale(L,prod(w,w,w)),scale(gcoef,prod(w,z,z,z)))
        else:
            F=plus(scale(L,prod(w,w,w)),scale(gcoef,prod(z,z,z,z,z)))
        E = plus(prod(u,u),scale(gamma,prod(t,t)))
        R = {m:Q(rng.choice([-3,-2,-1,1,2,3]),7) for m in allowed}
        q = plus(E,scale(-1,prod(v,v)),F,R)
        if ww==zz:
            A = {(0,)*5:Q(1)}
            for _ in range(6):
                A=plus({(0,)*5:Q(1)},prod(A,plus(w,z)))
            q=trunc(plus(E,prod(A,plus(F,scale(-1,prod(v,v)))),R),18,0)
        Z = plus(z,scale(Q(1,2),prod(t,u)))
        assert not trunc(plus(bracket(q,Z,0),scale(-1,prod(v,v)),scale(-1,F)),q0,9)
        f = q
        gs = []
        for j in range(q0+1,top+1):
            part = {m:c for m,c in shift(f,-1).items() if deg(m)==j}
            gen = shift(generator(part),1)
            assert all(deg(m)>=j and fine(m)>=13 for m in gen)
            gs.append(gen)
            f = lie(gen,f)
        assert not bracket(f,E)
        J = E
        for gen in reversed(gs):
            J = lie(scale(-1,gen),J)
        assert not trunc(plus(J,scale(-1,E)),8 if ww==zz else q0,12)
        assert not bracket(q,J)
        assert not trunc(plus(bracket(q,J,0),scale(-1,prod(E,diff(4,F)))),10 if ww==zz else top,10)
        print("Tangent parabola normal form",ww,zz,rapid,"sign",gcoef,len(allowed),"terms to weight",top)


def fifth_tests():
    # Leading quintic drift, retaining the entire H-linear term.
    w,z,v,k,L,C,A,D,B=[var(i,9) for i in range(9)]
    one={(0,)*9:Q(1)}
    m=plus(one,scale(-1,A))
    l=plus(one,scale(2,D))
    n=plus(scale(Q(5,4),one),scale(2,prod(D,m)))
    z4=prod(z,z,z,z)
    z5=prod(z,z4)
    F=plus(prod(k,z,w,w),prod(L,w,w,w))
    H=plus(prod(v,v),scale(-1,F))
    e=plus(H,prod(C,z5))
    P0=diff(1,F)
    P=plus(P0,scale(-5,prod(C,z4)))
    T=plus(prod(v,v),F,scale(-1,prod(C,z5)))
    Xwv=plus(scale(-2,prod(v,v)),scale(-1,prod(w,diff(0,F))))
    assert Xwv==plus(scale(-5,prod(v,v)),scale(3,H),prod(z,P0))
    # f=a C z^5 - E. XG_b includes HP0. Substitute E=e.
    f=plus(prod(A,C,z5),scale(-1,e))
    B8=prod(B,z4)
    calc=plus(scale(5,prod(A,C,z4,T)),scale(-1,prod(e,P)),
              scale(2,prod(plus(prod(D,P),B8),f)),prod(l,H,P0),
              prod(n,C,z4,Xwv))
    goal=plus(prod(C,z4,plus(prod(plus(scale(10,A),scale(-5,n)),v,v),
                  scale(Q(1,4),prod(z,P0)),prod(plus(scale(5,l),scale(-5,A),scale(3,n)),H))),
              prod(m,C,plus(scale(5,prod(l,C)),scale(-2,B)),z4,z5),
              scale(-2,prod(B8,H)))
    assert calc==goal
    assert 10*Q(31,32)-5*(Q(5,4)+Q(1,32))>1

    # The drift at the opposite pole.
    e,G = var(0,2),var(1,2)
    d=plus(e,scale(Q(-9,2),G))
    assert plus(scale(Q(1,2),prod(e,plus(e,scale(-9,G)))),scale(45,prod(G,G)))==plus(
        scale(Q(1,2),prod(d,d)),scale(Q(279,8),prod(G,G)))

    # Formal Leibniz expansion of A P + D(I-AU); the model X annihilates H and U.
    A,P,D,I,H,U,pa,xp,xd,yp,yd,qz,pu,R=[var(i,14) for i in range(14)]
    delta=plus(I,scale(-1,prod(A,plus(H,U))))
    t=plus(I,scale(-1,prod(A,U)))
    gprime=plus(prod(pa,P),prod(A,plus(prod(A,xp),yp)),
                prod(plus(prod(A,xd),yd),t),
                prod(D,plus(prod(I,qz),R,scale(-1,prod(pa,U)),scale(-1,prod(A,pu)))))
    assert gprime==plus(prod(A,A,plus(xp,prod(xd,H))),prod(A,xd,delta),
        prod(pa,P),prod(A,yp),prod(yd,t),prod(D,plus(prod(I,qz),R,scale(-1,prod(pa,U)),scale(-1,prod(A,pu)))))
    assert plus(prod(A,xd,delta),scale(-1,prod(A,xd,I)))==scale(-1,prod(A,A,xd,plus(H,U)))

    # Jet transport. z=s+d*s^2+..., t=-a*s^2/2+..., w=lambda*s^2+...
    # Test the entire scalar polynomial, leaving all perturbations independent.
    s,a,b,d,j,k,x,y,A,K,M,N,P,T,V,L,lam=[var(i,17) for i in range(17)]
    s2=prod(s,s)
    s3=prod(s,s2)
    t=plus(scale(Q(-1,2),prod(a,s2)),prod(b,s3),prod(x,s2,s2))
    w=plus(prod(lam,s2),prod(k,s3),prod(y,s2,s2))
    z=plus(s,prod(d,s2),prod(j,s3))
    shape=plus(t,scale(Q(1,2),prod(a,z,z)))
    curvature=plus(prod(A,shape,shape),prod(K,w,w,z),prod(L,w,w,w),
        prod(M,t,w,z),prod(N,t,t,z),prod(P,w,z,z,z),prod(T,t,z,z,z),prod(V,z,z,z,z,z))
    f=plus(prod(K,lam,lam),prod(plus(P,scale(Q(-1,2),prod(a,M))),lam),V,
           scale(Q(1,4),prod(a,a,N)),scale(Q(-1,2),prod(a,T)))
    assert {u:c for u,c in curvature.items() if u[0]<=5}==prod(s2,s3,f)

    # Exact exponent checks. Put eta=r^d, h=r^j, j >= 2d. For affine
    # comparisons we test the vertices and large j as additional diagnostics.
    pts=((Q(3),Q(6)),(Q(5),Q(10)),(Q(3),Q(10)))
    for d,j in pts+tuple((d,j+100) for d,j in pts):
        p=j+1-2*d
        Wb=8+2*d
        Eq=6+2*j-2*d
        beta=2*d-2
        assert p>=1 and p>=j/10 and 4*d-2<=Q(9,5)*j
        assert 2*p+4+2*d==Eq and beta>=4
        assert 4+d>=1+beta and 4+d>=7 and 4+d+10>=9+2*d
        assert 3+beta+10==11+2*d
        for outer,inner,goal in ((9,13,3+2*d),(7,9,4+d),(19,19,9+2*d)):
            assert outer+(d-3)*(inner-outer)/2>=goal
        assert 2*p+beta+2*d>=Eq and p+j+2*beta>=Eq and 2*j+beta>=Eq
        assert 2*(j-2*d)+7+2*d>=Eq
        assert 6+j-2*d+2*p+2*d>=Eq+2
        assert 6+j-2*d+3+2*d>=Wb+1
        assert 5*j/6+2*p+2*d>=Eq+1
        assert 5*j/6+3+2*d>=Wb
        if j<=10:
            assert 5*j/3+2*d-4>=11*j/6+Q(1,3)
        if j>=10:
            assert 5*j/3+2*d-4>=Wb+Q(14,3)
    for a,b in ((6,4),(10,6)):
        l=3*a//2
        assert 3*b+l>2*l and l+2*b>2*l-b
        assert Q(4*l-b,4*l)<Q(11,12)
        assert 2*l-(a+l)==a//2 and 12*a%b==0
        # Euler average, including 2*V + mean(w F_w)=0.
        e,V=var(0,2),var(1,2)
        assert plus(scale(3*a,plus(V,scale(-1,e))),scale(2*a,V))==scale(a,plus(scale(5,V),scale(-3,e)))
    print("Quintic drift, opposite pole, perturbed energy, tangent jets, scale comparisons and cusp averages exact")

def acceleration_checks():
    # Coefficients in the null basis P_i,Q_i,N_i of the proof.
    def dot(a,b):
        return sum(x*y for x,y in zip(a,b,strict=True))
    def ip(a,b):
        return 2*dot(a[:3],b[3:6])+2*dot(a[3:6],b[:3])+dot(a[6:],b[6:])
    def unit(j):
        return tuple(int(i==j) for i in D)
    zeros=(0,0,0)
    P=[unit(i)+zeros+zeros for i in D]
    count=0
    for r in range(-4,5):
        for shear in (False,True):
            U=[[Q(2*r-3*i+int(shear)*(j+2)*(i-1),3) for j in D] for i in D]
            N=[tuple(U[l][i] for l in D)+zeros+unit(i) for i in D]
            B=[tuple(-dot(U[i],U[j]) for j in D)+unit(i)+tuple(-2*U[i][j] for j in D) for i in D]
            for i,j in product(D,repeat=2):
                assert ip(P[i],P[j])==ip(P[i],N[j])==ip(B[i],N[j])==ip(B[i],B[j])==0
                assert ip(P[i],B[j])==2*(i==j) and ip(N[i],N[j])==(i==j)
            def direction(i,t):
                return tuple((p-t*t*q+2*t*n)/(1+t*t) for p,q,n in zip(P[i],B[i],N[i],strict=True))
            for i,j,a,b in product(D,D,range(-2,3),range(-2,3)):
                if i==j and a!=b: continue
                assert ip(direction(i,Q(a,5)),direction(j,Q(b,5)))==0
                count+=1

    # The common acceleration contribution to the level derivative. Keep
    # the limiting coplanar frame, the section and its sign symbolic.
    ai,aj,ak,K,M=[var(i,5) for i in range(5)]
    dj=plus(aj,scale(-1,ai))
    dk=plus(ak,scale(-1,ai))
    assert plus(prod(M,K,dk),scale(-1,prod(M,K,dj)))==prod(M,K,plus(ak,scale(-1,aj)))
    assert prod(K,dj,dk)==plus(prod(K,aj,ak),scale(-1,prod(K,ai,aj)),
        scale(-1,prod(K,ai,ak)),prod(K,ai,ai))
    # Virial for q=u^2-H v^2+omega*D (zero-order zeta factors removed).
    # Clear D to avoid dividing by anything in the polynomial algebra.
    u,v,H,Hs,D0,Ds,om,phi,c,Hz,Dz=[var(i,11) for i in range(11)]
    q=plus(prod(u,u),scale(-1,prod(H,v,v)),prod(om,D0))
    qs=plus(scale(-1,prod(Hs,v,v)),prod(om,Ds))
    qz=plus(scale(-1,prod(Hz,v,v)),prod(om,Dz))
    HG=plus(scale(-1,prod(v,diff(1,q))),scale(-1,prod(phi,qs)),prod(phi,v,qz))
    assert plus(prod(D0,HG),prod(phi,Ds,q))==plus(
        prod(phi,Ds,u,u),prod(plus(scale(2,prod(D0,H)),scale(-1,prod(phi,Ds,H)),prod(phi,D0,Hs)),v,v),
        prod(D0,phi,v,qz))
    # At the axis p=c*sigma. The potential derivative cancels in the
    # imaginary term after the additional order-zero conjugation.
    assert Q(-1,2)*(2+1)+Q(3,2)==0
    # Square the saturation lower bound, testing both near and far.
    n=0
    for rho,M,x in product((Q(1,10),Q(1,100),Q(1,1000)),(1,10,100,10000),range(-50,51)):
        q0=Q(x,31)**3
        left=(rho*M*q0*q0)**2
        right=min(M*q0*q0,rho*abs(q0))**2*(rho*rho+M*M*q0*q0)
        assert 2*left>=right
        n+=1
    print("Accelerated reference:",count,"velocity pairs, level derivative, signed virial and",n,"saturation checks")


def transverse_checks():
    t,s,z,u,v=[var(i,5) for i in range(5)]
    one={(0,0,0,0,0):Q(1)}
    def minus(A,B):return plus(A,scale(-1,B))
    def rad(A):return plus(prod(t,diff(0,A)),prod(s,diff(1,A)))
    def mean(A):return {m:c/(2+m[0]+m[1]) for m,c in A.items()}
    def curl(A,B):
        return plus(diff(0,B),scale(-1,diff(1,A)),prod(A,diff(2,B)),scale(-1,prod(B,diff(2,A))))
    cnt=0
    for j,k,l in product(range(8),range(8),range(4)):
        f={(j,k,l,0,0):Q((j-2*k+3*l+1) or 1)}
        assert mean(plus(scale(2,f),rad(f)))==f
        A,B=scale(-1,prod(s,mean(f))),prod(t,mean(f))
        assert curl(A,B)==f and not plus(prod(t,A),prod(s,B))
        for r,co in [(A,scale(-1,s)),(B,t)]:
            assert plus(r,rad(r))==prod(co,f)
        assert rad(integ(1,f))==integ(1,plus(f,rad(f)))
        cnt+=1
    # Compare direct canonical Hamilton differentiation at zeta=1 to
    # differentiation with the two lifted, noncommuting momenta.
    nn=0
    for c in (-2,1,3):
        A=plus(t,prod(s,z),scale(c,prod(t,t)))
        B=plus(prod(t,z,z),prod(t,s),scale(c,s))
        m=(plus(u,A),plus(v,B))
        Az,Bz=diff(2,A),diff(2,B)
        F=curl(A,B)
        C=plus(one,prod(t,z),prod(s,s))
        for j,k in product(range(3),repeat=2):
            q=prod(C,*([m[0]]*j+[m[1]]*k))
            qu,qv=diff(3,q),diff(4,q)
            qt,qs,qz=[minus(diff(i,q),plus(prod(qu,diff(i,A)),prod(qv,diff(i,B)))) for i in range(3)]
            h0=minus(q,plus(prod(m[0],qu),prod(m[1],qv)))
            hz=plus(qz,prod(Az,qu),prod(Bz,qv))
            l=plus(one,scale(2,t),scale(c,s))
            d=plus(t,scale(-3,s),scale(c,one))
            G=plus(prod(l,m[0]),prod(d,m[1]))
            direct=plus(prod(qu,diff(0,G)),prod(qv,diff(1,G)),
                prod(minus(q,plus(prod(u,qu),prod(v,qv))),diff(2,G)),
                prod(minus(prod(u,diff(2,q)),diff(0,q)),l),
                prod(minus(prod(v,diff(2,q)),diff(1,q)),d))
            lifted=plus(prod(m[0],plus(scale(2,qu),scale(c,qv))),prod(m[1],minus(qu,scale(3,qv))),
                scale(-1,prod(l,plus(qt,prod(A,qz)))),scale(-1,prod(d,plus(qs,prod(B,qz)))),
                prod(F,minus(prod(d,qu),prod(l,qv))),prod(plus(prod(l,Az),prod(d,Bz)),h0),prod(G,hz))
            assert direct==lifted
            nn+=1
    def kinetic(j,k,L,a=0):
        kin=prod(plus(u,scale(j,v)),plus(u,scale(k,v)))
        return plus(scale(a,kin),
            prod(plus(scale(L[0],u),scale(L[2],v)),diff(3,kin)),
            prod(plus(scale(L[1],u),scale(L[3],v)),diff(4,kin)))
    def coeff(P,u,v):
        return P.get((0,0,0,2,0),0)*u*u+P.get((0,0,0,1,1),0)*u*v+P.get((0,0,0,0,2),0)*v*v
    ns=0
    for den in range(2,132):
        e=Q(1,den)
        slopes=(-1-e,Q(-1),Q(1))
        for i,(sig,delta,mu) in enumerate([(1,-e,1),(-1,-2*e,1+e),(1,0,1+e)]):
            j,k=[v for m,v in enumerate(slopes) if m!=i]
            L=(-delta/2,-sig,-sig*mu,delta/2)
            Y=kinetic(j,k,L)
            a,b=coeff(Y,-j,1),coeff(Y,-k,1)
            assert a==(k-j)*(e if i==0 else e+e*e) and b==(k-j)*e
            assert coeff(Y,-j-k,2)==a+b and min(a,b)>0
            R=(j+k)/2
            for h in (-37,41):
                y=kinetic(j,k,(-h,0,R,-1-h),2*h+1)
                assert y==plus(prod(plus(u,scale(R,v)),plus(u,scale(R,v))),scale(((j-k)/2)**2,prod(v,v)))
            z0=kinetic(j,k,(1,0,2*R,-1))
            assert z0==scale(2,y)
            ns+=1
    print("Two transverse variables:",cnt,"radial identities,",nn,"lifted Hamilton brackets,",ns,"strict frame tests and three shear tests per frame")


if __name__ == "__main__":
    transverse_checks()
    acceleration_checks()
    for ww,zz,rap in [(2,2,3),(6,4,9),(10,6,15)]:
        for sig in (-1,1):
            fifth_form(ww,zz,rap,sig,True)
    fifth_tests()
    layer_identities()
    saddle_polynomials()
    saddle_filtration()
    saddle_smoothing()
    double_pole()
    slow_normal_form()
    slow_normal_form(plane=True)
    plane_invariants()
    jet_tests()
    bianchi_tests()
    frames()
    homogeneous_curvature()
    planar_cubics()
    period()
    normal_form()
    gluing()
    flat_reference()
    schur()
    multiplier()
    scales()
