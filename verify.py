"""Exact finite checks for version 3.0 of
Smooth isometric embedding in six dimensions at curvature zeros of three-manifolds.

Run python -I verify.py with Python 3.10 or newer. Only the standard library
is needed. Assertions must be enabled. No files, network access, or TeX are
required. The computations test identities, sample inputs and exponents.
The analytic estimates and nonlinear iteration require a mathematical proof.
"""

if not __debug__:
    raise RuntimeError('Run without -O so that assertions execute.')


def earlier_tests():
    """Finite consistency checks for 'Smooth isometric embedding in six dimensions at curvature zeros of three-manifolds'.

    Run: python -I verify.py    (Python 3.10+, no third-party packages).
    All identities use exact rational arithmetic. This is not a PDE proof.
    """
    from fractions import Fraction as Q
    from itertools import product, combinations, combinations_with_replacement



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


def contact():
    """Finite exact checks for the finite contact tests, Python 3.10+.
    No third-party modules, no file access. This checks algebra, not the PDE estimates.
    """
    from fractions import Fraction as Q
    from itertools import product
    from math import comb


    class Poly:
        """Small exact Laurent ring on named variables."""
        def __init__(self,p=0):
            if isinstance(p,Poly):
                self.p=p.p
            elif isinstance(p,str):
                self.p={((p,1),):Q(1)}
            elif isinstance(p,dict):
                self.p={k:Q(v) for k,v in p.items() if v}
            elif not p:
                self.p={}
            else:
                self.p={():Q(p)}
        def __add__(self,b):
            ans=self.p.copy()
            for k,v in Poly(b).p.items():
                ans[k]=ans.get(k,0)+v
            return Poly(ans)
        __radd__=__add__
        def __neg__(self):return Poly({k:-v for k,v in self.p.items()})
        def __sub__(self,b):return self+-Poly(b)
        def __rsub__(self,b):return Poly(b)+-self
        def __mul__(self,b):
            ans={}
            for k,a in self.p.items():
                for j,v in Poly(b).p.items():
                    m=dict(k)
                    for x,n in j:m[x]=m.get(x,0)+n
                    key=tuple(sorted((x,e) for x,e in m.items() if e))
                    ans[key]=ans.get(key,0)+a*v
            return Poly(ans)
        __rmul__=__mul__
        def __pow__(self,n):
            if n<0:
                assert len(self.p)==1
                (k,v),=self.p.items()
                return Poly({tuple((x,n*i) for x,i in k):v**n})
            out=Poly(1)
            for _ in range(n):out*=self
            return out
        def __truediv__(self,b):return self*Poly(b)**-1
        def __rtruediv__(self,b):return Poly(b)*self**-1
        def __eq__(self,b):return not (self-b).p
        def d(self,x):
            out=Poly()
            for k,v in self.p.items():
                a=dict(k).get(x,0)
                if a:out+=Poly({k:v*a})/Poly(x)
            return out
        def sub(self,**kwargs):
            out=Poly()
            for k,v in self.p.items():
                m=Poly(v)
                for x,n in k:m*=kwargs.get(x,Poly(x))**n
                out+=m
            return out

    def vars_(names):return tuple(Poly(n) for n in names.split())

    def algebra():
        n,D,G,e=vars_('n D G e')
        c=2*n-1
        assert e*(e-c*G)/2 + n*c*G**2 == (e-c*G/2)**2/2+c*(6*n+1)*G**2/8
        k,L,z,w,v,x=vars_('k L z w v x')
        F=k*z*w*w+L*w**3
        H=v*v-F
        d=2*k*k*z/(3*L*L)
        q=k/(3*L)-d/w
        assert 2*F*q.d('w')+F.d('w')*q==k*w*w
        def X(f):return -2*v*f.d('w')-F.d('w')*f.d('v')
        assert X(-v*H*q)==H*k*w*w+2*d*H**2/(w*w)
        l=1+2*D
        f=-l*k*(x**3/3-k*z*x)/(L**2)
        assert -L*f.d('x')-l*k*(x*x-k*z)/L==0

        assert (-l*v*q).sub(v=w*x).sub(w=(x*x-k*z)/L)==f
        y=Poly('y')
        f=v*(v*v-y*y)/y
        assert -v*f.d('y')-y*f.d('v')==(v*v-y*y)**2/(y*y)
        a0,U,P,H=vars_('a0 U P H')
        b1=l-2*D*a0+Q(1,4)
        drift=l*(H+U)*n-l*z*P + a0*n*(2*v*v-H-U)+2*D*a0*(z*P-n*U)
        drift+=b1*(-5*v*v+3*H+z*P)
        desired=(2*n*a0-5*b1)*v*v+z*P/4+n*l*(1-a0)*U+(n*(l-a0)+3*b1)*H
        assert drift==desired
        assert 2*4*Q(31,32)-5*(Q(5,4)+Q(1,32))>1
        A,Aw,Az,a,aw,az,av=vars_('A Aw Az a aw az av')
        F=w*w*A
        Fw=2*w*A+w*w*Aw
        Fz=w*w*Az
        H=v*v-F
        P=a*Fz-az*H
        dw=-av*H-2*a*v
        dv=aw*H-a*Fw+v*P
        dz=v*(av*H+2*a*v)-a*H
        assert -Fw*dw+2*v*dv-Fz*dz==H*(2*v*aw+Fw*av-2*v*v*az-v*av*Fz+a*Fz)
        branch=dict(v=w*x,A=x*x)
        assert dw.sub(**branch)==-2*a*w*x
        assert dz.sub(**branch)==2*a*w*w*x*x
        assert ((w*dv-v*dw)/(w*w)).sub(**branch)==-a*w*(Aw-w*x*Az)
        print('ok: pole average, cubic transport, singular smoothing, drift and branch velocities')

    def exponents():
        assert sum(6*comb(i+2,2) for i in range(5,9))==780
        def codim(n):return 11+6*(n-3)+2*(n//2-1)+5*((n-1)//2-1)
        assert [codim(n) for n in range(4,7)]==[19,30,38]
        for n in range(4,101):
            # Exact interval endpoints. All compared exponents are affine in eta and h
            # on each side of h = r^(2n). h=r^H, eta=r^B.
            for B in (3,n):
                for H in (2*B,2*n,4*n):
                    if H<2*B:continue
                    p1=H+1-2*B
                    Eq=6+2*H-2*B
                    Wh=H*(2-Q(1,2*n))
                    Wb=2*n-2+2*B
                    assert p1>=1 and p1>=Q(H,2*n)
                    assert 4*B-2<=min(Wh,Wb)
                    assert 4+2*B+2*p1==Eq
                    assert (2*B-H)+3*p1+3+2*B==Eq
                    assert (2-H)+3*(H-2)+3+2*B>=2*H
                    assert min(p1,2*p1+2*B-H,2*B-2,H)>0
                    remainder=(2-Q(1,n))*H+2*B-4
                    if H>=2*n:assert remainder-Wb>=2*n-4
                    if H<=2*n:assert remainder-Wh>=1
                    # At the negative pole, derivative and action remainders.
                    assert 2*n+1-2*B>=1
                    assert 4*n-1-(4*B-2)>=1
            for t,w,s in product(range(3),range(4),range(n+2)):
                old=t*n+w*(n-1)+2*s
                new=old+t+w
                if old>2*n:
                    assert new>=2*n+2
                    if new==2*n+2 and t+w:
                        assert t+w==1 and t==n%2
        print('ok: dimensions, weight recurrence and endpoint inequalities for 4 <= n <= 100')

    def arc_counts():
        """Check freedom of the highest-order curvature entries by exact rank."""
        # Assign the six binary entries on t=0 and three entries of the extra quotient derivative.
        # Every prescription gives a homogeneous, symmetric, divergence-free tensor.
        s,w,t=vars_('s w t')
        coords=['s','w','t']
        def integ_t(p):
            result=Poly()
            for mono,c in p.p.items():
                result+=Poly({mono:c})*t/(dict(mono).get('t',0)+1)
            return result
        pairs=[(i,j) for i in range(3) for j in range(i,3)]
        qblock=[(i,j) for i,j in pairs if j<2]
        checks=0
        for degree in (3,4,5,6,7,8,9,10):
            for choice in range(15):
                a=[[Poly() for _ in range(3)] for _ in range(3)]
                i,j=(pairs+pairs+qblock)[choice]
                a[i][j]=a[j][i]=[s**degree,s**(degree-1)*w,s**(degree-1)*t][choice//6]
                for j in range(3):
                    a[2][j]=a[j][2]=a[2][j]-integ_t(a[0][j].d('s')+a[1][j].d('w'))
                assert all(sum(a[i][j].d(coords[i]) for i in range(3))==0 for j in range(3))
                def data(f):return f.sub(s=1,w=0,t=0)
                u=[data(a[i][j]) for i,j in pairs]+[data(a[i][j].d('w')) for i,j in pairs]+[data(a[i][j].d('t')) for i,j in qblock]
                assert all(z==int(k==choice) for k,z in enumerate(u))
                checks+=1
        print(f'ok: {checks} prescribed independent curvature variations in degrees 3 through 10')

    algebra()
    exponents()
    arc_counts()
    return Poly, Q, vars_, comb


def weighted(Poly, Q, vars_, comb):
    """Exact consistency checks for Sections 38–42, no network or external packages."""

    def signs():
        t,w,v,z,y,h,L,k,D,C,d,n,a,U,H,P=vars_('t w v z y h L k D C d n a U H P')
        # z^d represented by T, F_z by d k T w^2 / z.
        T=Poly('T')
        F=w*w*(k*T+L*w)
        q=d*T/z*(k/(3*L)-2*k*k*T/(3*L*L*w))
        assert 2*F*q.d('w')+F.d('w')*q==d*k*T*w*w/z
        assert q.d('w')==2*d*k*k*T*T/(3*L*L*z*w*w)
        l=1+2*D
        b1=d*(l-2*D*a+Q(1,16))
        actual=(l*(H+U)*n-l*d*P + a*n*(2*v*v-H-U)+2*D*a*(d*P-n*U)
            +b1*(-5*v*v+3*H+P))
        claimed=(2*n*a-5*b1)*v*v+d*P/16+n*l*(1-a)*U+(n*(l-a)+3*b1)*H
        assert actual==claimed
        assert 6*Q(127,128)-5*(Q(129,128)+Q(1,16))>0
        e,G=vars_('e G')
        c=2*n/d-1
        assert d*e*(e-c*G)/2+n*c*G**2==d*(e-c*G/2)**2/2+c*(n-d*c/8)*G**2
        M,b=vars_('M b')
        F=y*y*(k+b*y+M*y*y)
        # C here stands for C times chi'(y) in the multiplier.
        assert (2*(1+C*y)*F+y*F.d('y'))/y**2==4*k+5*b*y+6*M*y*y+2*C*y*(k+b*y+M*y*y)
        print("ok: general saddle signs, drift, centres, quartic escape")

    def scales():
        checks=0
        for nu in range(1,25):
            for n in range(3*nu+1,117):
                # h = r^H, eta = r^B. Affine bounds at the endpoints.
                for B in (3*nu,n):
                    for H in (2*B,2*n,4*n):
                        checks+=1
                        p1=H+nu-2*B
                        m0=6*nu-2+2*B
                        Wb=2*n-2+2*B
                        Eq=8*nu-2+2*H-2*B
                        Wh=H*(2-Q(1,2*n))
                        assert p1>=nu and p1>=Q(H*nu,2*n)
                        assert 4*B-2<=min(Wb,Wh)
                        assert Eq==m0+2*p1
                        assert (2*B-H)+3*p1+5*nu-2+2*B==Eq
                        assert (2-H)+3*(H-2)+5*nu-2+2*B>=2*H
                        assert H-2-p1>=5*nu-2
                        assert p1*2+2*B-H>=2*nu
                        assert (2*B-2)+2*p1+5*nu-2+2*B>=Eq
                        assert H+p1+5*nu-2+2*B>=Eq
                        # At the centre of the saddle h <= r^(2n).
                        if B==n:
                            m=Q(H+nu-2*n,2)
                            assert 2*m+7*nu-2+H==Eq
                            assert m>=Q(nu,2)
                        rem=(2-Q(1,n))*H+2*B-6*nu+2
                        if H>=2*n:assert rem-Wb>=2*n-6*nu+2
                        if H<=2*n:assert rem-Wh>=1
                assert 2*n-6*nu>0 and 5*nu-2>0 and 2-Q(3*nu,n)>0
                # Weighted recurrence. Test all terms capable of joining the next face.
                for t,w in ((0,0),(0,1),(1,0),(2,0),(1,1),(0,2),(0,3)):
                    for s in range(0,n+1):
                        old=2*s+n*t+(n-nu)*w
                        nex=old+t+w
                        if old>2*n and nex==2*n+2:
                            assert t+w<=1
                            assert (s,t,w) in ((n+1,0,0),((n+1)//2,1,0),((n+1+nu)//2,0,1))
        # Quartic open branch: errors divided by h^2, and the Young inequality.
        assert 8-3*6+12==2 and 2-3*2+12==8 and 14-2*6==2
        for n in range(5,201):
            assert 8*(1-Q(1,n))>6 and 8*(2-Q(1,n))>14
            q=Q(2*n-1,n-1)
            dual=Q(2*n-1,n)
            assert 1/q+1/dual==1 and q*(1-Q(1,n))==2-Q(1,n)
            assert dual*n==2*n-1
        print(f"ok: {checks} endpoint checks for 1 <= nu <= 24, 3 nu < n <= 116")

    def translations():
        A,L,B,c,f,x,t,M=vars_('A L B c f x t M')
        D=2*f*A-B*c
        N=f*B-3*L*c*c-2*M*c
        P=f*f*A-L*c**3-M*c**2-N*c
        face=A*t*t+(B*x+D)*t+L*x**3+M*x*x+N*x+P
        assert face.sub(t=t-f,x=x+c)==A*t*t+B*x*t+L*x**3+(M+3*c*L)*x*x
        r,s,u=vars_('r s u')
        det=r*A*M-A*u*u/4-M*s*s/4-r*B*B/4+B*s*u/4
        p,q=vars_('p q')
        gauge=det.sub(r=A*p*p+B*p*q+M*q*q,s=-2*A*p-B*q,u=-B*p-2*M*q)
        assert gauge==0
        assert det.sub(M=0,r=0,u=0)==0
        S=4*L*c**3+4*M*c*c+4*N*c+4*P
        assert A*S==(B*c+D)**2
        assert sum(6*comb(i+2,2) for i in range(5,8))==510
        assert 510-(13*5-26)==471 and 780-(13*5-26)==741
        assert 24+2+6+6-1+2==39
        for N in range(3,100):
            assert 11+3+15*(N-3)-(2*N-5)==13*N-26
        print("ok: triple translations, common kernel, dimensions through seven and eight")

    signs()
    scales()
    translations()


def returning(Poly, Q, vars_, comb):
    """Exact finite consistency checks for the resultant, returning loop and tangent axes.

    The checks concern the identities below. They do not establish the symbol
    estimates, the Nash-Moser step, or existence for arbitrary metrics.
    """

    def resultant():
        a,b,c,e,T,f,B,L,u,v,w,s=vars_("a b c e T f B L u v w s")
        res=c*c-f*a*c+b*a*a
        assert 4*res==(2*c-f*a)**2-(f*f-4*b)*a*a
        assert res.sub(c=e-a*T)==a*a*(T*T+f*T+b)-(2*T+f)*a*e+e*e
        assert res.sub(c=v*w**3,a=u*s*w,f=B*s*w,b=L*w**3)==(
            v*v*w**6+u*(L*u-B*v)*s*s*w**5)
        p,m=vars_("p m")
        r=m+p
        assert 2*m*(3*p+r)/(2*p)-4*r==m*m/p-4*p
        assert 6*m-4*r==2*(m-2*p) and 5*m+2*p-4*r==m-2*p
        assert 8*m-4*(m+1)==4*m-4
        print("ok: two resultant identities, outer coefficients, four stopping bounds")

    def loop():
        y,H,Hp,I,L,w,v,z,k,l,M,D,n,a,U,S,P=vars_("y H Hp I L w v z k l M D n a U S P")
        Qy=-y+3*I/H
        derivative=-1+3-3*I*Hp/H**2
        assert 2*H**2*derivative+2*H*Hp*Qy==4*H**2-2*y*H*Hp
        F=w*w*(k*z*z+l*z*w+M*w*w)
        assert z*F.d('z')==4*F-w*F.d('w')
        # Leading X(wv) = -2 v^2 - w F_w.
        assert -2*v*v-w*F.d('w')==-6*v*v+4*(v*v-F)+z*F.d('z')
        lam=1+2*D
        b=lam-2*D*a+Q(1,8)
        actual=lam*(S+U)*n-lam*P+a*n*(2*v*v-S-U)+2*D*a*(P-n*U)
        actual+=b*(-6*v*v+4*S+P)
        expected=(2*n*a-6*b)*v*v+P/8+n*lam*(1-a)*U+(n*(lam-a)+4*b)*S
        assert actual==expected
        assert 10*Q(127,128)-6*(1+Q(1,128)+Q(1,8))>3
        # Exact projection from X(v/w) to X(v/(w z)) on H=0.
        x,A,B=vars_("x A B")
        Xratio=-a*w*(z*A-w*z*x*B)
        Xz=2*a*w*w*z*z*x*x
        assert (Xratio/z-x*Xz/z)/(a*w)==-A+w*x*B-2*w*z*x**3
        sats=0
        for n0 in range(5,201):
            for E in (4,n0):
                for H0 in (2*E,2*n0,4*n0):
                    p1=H0+2-2*E
                    assert p1>=2 and p1>=Q(H0,n0)
                    Eq=10+2*H0-2*E
                    Wb=2*n0-2+2*E
                    Wh=(2-Q(1,2*n0))*H0
                    assert 6+2*E+2*p1==Eq
                    assert 2*E-H0+3*p1+4+2*E==Eq
                    assert 2-H0+3*(H0-2)+4+2*E>=2*H0
                    assert (2*E-2)+2*p1+4+2*E>=Eq
                    assert H0+p1+4+2*E>=Eq
                    if E==n0:
                        m=Q(H0,2)+1-n0
                        assert 2*m+8+H0==Eq and m>=1
                    rem=(2-Q(1,n0))*H0+2*E-6
                    if H0<=2*n0:assert rem>=Wh+1
                    if H0>=2*n0:assert rem>=Wb+2*n0-6
                    sats+=1
        print(f"ok: returning separatrix, projected field, restored drift, {sats} scale endpoints")

    def tangent():
        x,y,z,t,u,v,a,b,c,d,e,D,delta=vars_("x y z t u v a b c d e D delta")
        # B_0 = [a,b;c,d]. Check generality over a basis of the potential.
        lag=(e+a+d)/2
        G=lag*z+((1+3*D)*(a*x+b*y)-lag*D*x+delta*y/2)*u
        G+=((1+3*D)*(c*x+d*y)-lag*D*y+delta*x/2)*v
        A=e-lag+D*(3*e-4*lag)
        for potential in [z*z,z*x*x,z*x*y,z*y*y]+[x**i*y**(4-i) for i in range(5)]:
            q=u*v+potential
            drift=(v*G.d('x')+u*G.d('y')+(potential-u*v)*G.d('z')
                 -potential.d('x')*G.d('u')-potential.d('y')*G.d('v')
                 +2*D*lag*z*q.d('z')+A*q)
            P=e*potential-(a*x+b*y)*potential.d('x')-(c*x+d*y)*potential.d('y')
            target=(1+3*D)*(P+b*u*u+c*v*v)+delta*(u*u+v*v-y*q.d('x')-x*q.d('y'))/2
            assert drift==target
        S=x*x+y*y
        assert (x*S*S).d('x')==S*S+4*x*x*S
        assert (S.d('x')+0)/2==x and (S.d('y')+0)/2==y
        assert 4*a*(-S*S*a)-(S*a)**2==-5*a*a*S*S
        for order in range(3,201):
            assert 15*(order-2)-(2*order-4)==13*(order-2)
        assert 6*comb(8,2)-13==155 and 6*comb(9,2)-13==203
        assert 6*comb(10,2)-13==257
        assert 780-min(52,64,24+22,37+8,37+11)==735
        print("ok: third-cone multiplier on all 9 basis polynomials, example, jet counts")

    def repair():
        # Realize a basis for each independent transverse curvature block.
        s,u,v=vars_("s u v")
        axes=('s','u','v')
        def double(g,i,j):return g.d(axes[i]).d(axes[j])
        def integ(g):
            return sum((Poly({m:c})*u/(dict(m).get("u",0)+1) for m,c in g.p.items()),Poly())
        tests=0
        for k in (2,3):
            for block in range(3):
                hdeg=k-block
                for r in range(hdeg+1):
                    p=u**r*v**(hdeg-r)
                    h=[[Poly() for _ in range(3)] for _ in range(3)]
                    if block==0:h[0][0]=-2*p
                    if block==1:h[0][2]=h[2][0]=2*integ(p)
                    if block==2:h[2][2]=-2*integ(integ(p))
                    def curv(i,j,a,b):
                        return (double(h[i][b],j,a)+double(h[j][a],i,b)
                                 -double(h[j][b],i,a)-double(h[i][a],j,b))/2
                    for A in (1,2):
                        for B in (1,2):
                            assert curv(0,A,0,B)==(double(p,A,B) if block==0 else 0)
                        assert curv(0,A,1,2)==(p.d(axes[A]) if block==1 else 0)
                    assert curv(1,2,1,2)==(p if block==2 else 0)
                    tests+=1
        assert tests==15
        print("ok: 6 quadratic and 9 cubic transverse curvature repairs")

    def bound():
        s,w,t=vars_('s w t')
        for N in range(3,201):
            assert 2*N-3>=N
            assert 15*(N-2)-(2*N-4)==13*(N-2)
            if N>=4:
                assert 2*(N-2)>N-1 and 2*(N-1)>N
            M=Q(3*(N-1),2)
            assert M>=N and M-1-Q(N-1,2)>=N-2
            if N%2 or N>64:continue
            k=N-1
            P=w**5/20-s**k*w**3/2
            def along(f):
                y=Poly('y')
                return f.sub(s=y*y,w=y**k)
            def order(f):
                return min((dict(m).get('y',0) for m in f.p),default=100000)
            assert along(P.d('w').d('w').d('w'))==0
            assert order(along(P.d('w').d('w')))==3*k
            for i in ('s','w'):
                for j in ('s','w'):
                    F=P.d(i).d(j)
                    assert order(along(F))>=3*k
                    for l in ('s','w'):
                        assert order(along(F.d(l)))>=3*k-2
        print("ok: critical arc exponents N=3..200, explicit sharp examples even N=4..64")

    resultant()
    loop()
    tangent()
    repair()
    bound()


def powers():
    """Exact checks of the metric examples and numerical inequalities of Section 47.

    Python 3.10+ standard library only. The tests use the first-kind Christoffel
    symbols of the full three-dimensional metric, independently of the curvature
    formulas stated in the text. They do not verify the analytic argument.
    """
    from fractions import Fraction as Q
    from itertools import combinations_with_replacement


    O=(0,0,0)

    class P:
        """A sparse rational polynomial in s,w,t."""
        def __init__(self, x=0):
            if isinstance(x,dict):
                self.c={a:q for a,q in x.items() if q}
            elif isinstance(x,P):
                self.c=x.c
            else:
                self.c={O:Q(x)} if x else {}
        def __add__(self,x):
            d=self.c.copy()
            for a,q in P(x).c.items(): d[a]=d.get(a,0)+q
            return P(d)
        __radd__=__add__
        def __neg__(self):return P({a:-q for a,q in self.c.items()})
        def __sub__(self,x):return self+(-P(x))
        def __rsub__(self,x):return -self+x
        def __eq__(self,x):return self.c==P(x).c
        def __mul__(self,x):
            d={}
            for (i,j,k),p in self.c.items():
                for (l,m,n),q in P(x).c.items():
                    a=(i+l,j+m,k+n)
                    d[a]=d.get(a,0)+p*q
            return P(d)
        __rmul__=__mul__
        def __truediv__(self,n):return self*Q(1,n)
        def __pow__(self,n):
            assert isinstance(n,int) and n>=0
            if n==0:return P(1)
            if n==1:return self
            a=self**(n//2)
            return a*a*(self if n%2 else 1)
        def d(self,i):
            d={}
            for a,q in self.c.items():
                if a[i]:
                    b=list(a)
                    b[i]-=1
                    d[tuple(b)]=q*a[i]
            return P(d)
        def part(self,d,tdeg=None):
            return P({a:q for a,q in self.c.items() if sum(a)==d and (tdeg is None or a[2]==tdeg)})
        def order(self,k):
            # s=x^2, w=x^k (or w=0 if k=None), t=0.
            d={}
            for (i,j,l),q in self.c.items():
                if l or (j and k is None):continue
                r=2*i+(k or 0)*j
                d[r]=d.get(r,0)+q
            return min((r for r,q in d.items() if q),default=10**9)
        def att0(self):return P({a:q for a,q in self.c.items() if a[2]==0})

    s,w,t=[P({a:Q(1)}) for a in ((1,0,0),(0,1,0),(0,0,1))]
    planes=[(0,1),(0,2),(1,2)]
    def curvature(U,f):
        g=[U**2,P(1),f**2]
        delta=g[0]*g[2]
        den=[g[2],delta,g[0]]
        def G(i,j):return g[i] if i==j else P()
        def C(i,j,k):return (G(j,k).d(i)+G(i,k).d(j)-G(i,j).d(k))/2
        def R(i,j,k,l):
            result=(G(i,l).d(j).d(k)+G(j,k).d(i).d(l)-G(i,k).d(j).d(l)-G(j,l).d(i).d(k))*delta/2
            for a in range(3):
                result+=den[a]*(C(i,l,a)*C(j,k,a)-C(i,k,a)*C(j,l,a))
            return result
        a,b,c,d,e,h=[R(*p,*q) for p,q in combinations_with_replacement(planes,2)]
        assert a==-delta*U*U.d(1).d(1) and b==c==0
        assert d==-delta*f*(f.d(0).d(0)+U*U.d(1)*f.d(1))+U*f**3*U.d(0)*f.d(0)
        assert e==-delta*f*f.d(0).d(1)+U*f**3*U.d(1)*f.d(0)
        assert h==-delta*f*f.d(1).d(1)
        return delta,(a,b,c,d,e,h)

    def metric_test(mode,N,typ,k=None):
        assert typ in ('ordinary','triple','quartic')
        if typ=='ordinary':
            U=1-s*w**4/12
            D=s*w**2
        elif typ=='triple':
            U=1-w**5/20
            D=w**3
        else:
            U=1-s**2*w**4/12-w**6/30
            D=s**2*w**2+w**4
        f=1-s**2*t**2/2
        if mode=='third':
            f-=t*(s**2*w**2/2+w**4/12)
        elif mode=='integral':
            f-=s**(N+2)/((N+1)*(N+2))
        elif mode=='quartic-four':
            f+=-t*w**4/12+t*s**3*w**2/2
        elif mode=='triple-odd':
            U=P(1)
            assert k is not None and 3<=k<N and k%2==1
            f+=-w**5/20+s**k*w**3/2
        else:
            raise ValueError(mode)
        delta,tup=curvature(U,f)
        a,b,c,d,e,h=tup
        assert delta.c[O]==1 and all(sum(i)>=4 for i in (delta-1).c)
        for i,R in enumerate(tup):
            assert R.part(0)==R.part(1)==0
            assert R.part(2)==(t**2 if i==3 else 0)
            assert R.part(3,0)==(D if typ!='quartic' and i==(5 if mode=='triple-odd' else 0) else 0)
        if typ=='quartic':
            L=d+2*a
            S=L.part(3).d(2).att0()
            H=L.part(4,0)
            assert H==2*D and a.part(4,0)==D
            assert 4*H-S**2==8*s**2*w**2+(7 if mode=='third' else 8)*w**4
        if mode=='third':
            assert h.d(2).part(2)==s**2+w**2
        elif mode=='integral':
            assert d.d(2).part(1)==2*t and all(i[2]>=1 for i in d.d(2).c)
            assert d.att0().part(N)==s**N and all(i[0]>=N for i in d.att0().c)
        elif mode=='quartic-four':
            assert h.d(2)==(delta*f+t*(delta*f).d(2))*(w**2-s**3)
        else:
            assert h==delta*f*(w**3-3*s**k*w)
            assert h.d(1)==(delta*f).d(1)*(w**3-3*s**k*w)+3*delta*f*(w**2-s**k)
        aim=(9 if mode=='quartic-four' else 3*k if mode=='triple-odd' else 2*N)
        # delta is a positive unit. The tested order is the minimum over all
        # components of delta*R and all 18 derivatives with one radial factor.
        orders=[R.order(k) for R in tup]+[2+R.d(j).order(k) for R in tup for j in range(3)]
        assert min(orders)==aim,(mode,N,typ,k,aim,min(orders))
        return 1

    def inequalities():
        checks=0
        for N in range(3,401):
            q=Q(N-1,2)
            kN=N-1 if N%2==0 else N-2
            M=max(Q(N),Q(3*kN,2))
            M4=Q(9,2) if N==4 else Q(N)
            assert N-2>=q and 1+2*q==N and M>=N
            if N>=4:
                assert M4-3>=q
                for j in range(3,N):
                    assert (M>=Q(3*j,2)) if j%2 else (M-1-Q(j,2)>=q)
                    checks+=1
            for k in range(N+1):
                if k<N-q:
                    assert N-k>q
                else:
                    assert k+q>=N
                checks+=1
        return checks

    print('Exact comparisons in the upper bound:',inequalities())
    n=sum(metric_test('third',3,t) for t in ('ordinary','triple','quartic'))
    n+=metric_test('quartic-four',4,'quartic',3)
    for N in [*range(4,23),31,32,63,64,127,128]:
        n+=metric_test('integral',N,'ordinary')
        if N==5:n+=metric_test('integral',N,'triple')
        if N>=5:n+=metric_test('integral',N,'quartic')
        k=N-1 if N%2==0 else N-2
        if 3*k>2*N:n+=metric_test('triple-odd',N,'triple',k)
    print('Analytic metric tests:',n)
    print('Each metric tested in 6 independent curvature entries and 18 weighted first derivatives.')
    print('Sharp path orders verified by exact substitution. No claim of PDE verification.')
    return P, s, w, t, planes, O


def fibers(P, s, w, t, planes, O):
    """Exact checks of the model and the coefficient ranks in the revised Section 46.
    The full symmetric 2x2 block includes a metric with a nonzero off-diagonal.
    """
    from itertools import combinations_with_replacement as pairs
    from fractions import Fraction as Q


    components=list(pairs(planes,2))
    def leading(g,i,j,k,l):
        return (g[i][l].d(j).d(k)+g[j][k].d(i).d(l)-g[i][k].d(j).d(l)-g[j][l].d(i).d(k))/2

    def check_metric(N,K):
        a,b,c=K
        g=[[1+t**4*a+w**(N+1),t**4*b,P()],[t**4*b,1+t**4*c,P()],[P(),P(),P(1)]]
        d=g[0][0]*g[1][1]-g[0][1]**2
        assert d.c[O]==1
        adj=[[g[1][1],-g[0][1],P()],[-g[0][1],g[0][0],P()],[P(),P(),d]]
        def gamma(i,j,k):return (g[j][k].d(i)+g[i][k].d(j)-g[i][j].d(k))/2
        def curvature(i,j,k,l):
            return d*leading(g,i,j,k,l)+sum(
              adj[u][v]*(gamma(i,l,u)*gamma(j,k,v)-gamma(i,k,u)*gamma(j,l,v))
              for u in range(3) for v in range(3))
        A=[0,0,0,-6*a,-6*b,-6*c]
        B=[-Q(N*(N+1),2),0,0,0,0,0]
        # Inspect components after multiplying by det g, a smooth unit.
        for i,(p,q) in enumerate(components):
            R=curvature(*p,*q)
            assert leading(g,*p,*q)==A[i]*t**2+B[i]*w**(N-1)
            E=R-d*(A[i]*t**2+B[i]*w**(N-1))
            # Support of the quadratic remainder in the ideal (t^3,w^N)^2.
            assert all(k>=6 or (k>=3 and j>=N) or j>=2*N for _,j,k in E.c)
            assert all(k>=1 for _,j,k in R.d(2).c)
            # With t=O(s^(N-1)), w=O(s^2), the last-order conditions read
            # 0 for the values and w derivatives, 2A*t_{N-1} for t derivatives.
            def vorder(F):return min((m+2*j+(N-1)*k for m,j,k in F.c),default=10**9)
            assert vorder(R)>N
            assert vorder(R.d(1))>N-1
            assert vorder(R.d(2)-2*A[i]*t)>N-1
            assert R.d(0)==0
        return 1

    def rank(columns):
        pivots={}
        for V in columns:
            v=list(V)
            for i in range(len(v)):
                c=v[i]
                if not c:continue
                if i not in pivots:
                    pivots[i]=[a/c for a in v]
                    break
                v=[a-c*b for a,b in zip(v,pivots[i])]
        return len(pivots)

    def check_rank(N):
        columns=[]
        for p,q in pairs(range(3),2):
            for j in range(4):
                for k in range(4-j):
                    g=[[P() for u in range(3)] for v in range(3)]
                    g[p][q]=g[q][p]=s**(N+2-j-k)*w**j*t**k
                    C=[leading(g,*u,*v) for u,v in components]
                    V=[R.c.get((N,0,0),Q(0)) for R in C]
                    W=[R.c.get((N-1,1,0),Q(0)) for R in C]
                    T=[R.c.get((N-1,0,1),Q(0)) for R in C]
                    columns.append(V+W+T)
        assert len(columns)==60 and all(len(c)==18 for c in columns)
        assert rank(columns)==15 and rank([c[:12]+c[15:] for c in columns])==15
        return 1

    # Both signs in rank one and rank two, plus indefinite and mixed components.
    cases=[(1,0,0),(-1,0,0),(1,1,1),(-1,2,-4),(3,2,3),(-3,2,-3),(0,1,0),(1,4,-2)]
    levels=[*range(4,13),16,31,32,127,128]
    print("Model checks:",sum(check_metric(N,K) for N in levels for K in cases))
    print("Exact ranks of 18 measurements and 15 selected measurements:",
          sum(check_rank(N) for N in [3,*levels]),"orders tested, both ranks 15.")


def outer():
    """Finite checks of the outer weight correction. No PDE verification."""
    from fractions import Fraction as Q

    def witness():
        # w=z=0, v=x^3, h=x^7.  r^12=x^12(1+x^2), eta^2=x^6(1+x).
        # Cubes avoid taking a nonrational root.  Here e_*=x^6, gamma=1.
        for k in range(1,81):
            x=Q(1,2**k)
            h=x**7
            eta2=x**6+h
            r12=x**12+h*h
            wb2=r12*eta2**2
            assert wb2==x**24*(1+x*x)*(1+x)**2
            ratio10cubed=eta2**3/r12
            ratio12squared=eta2**2/r12
            assert ratio10cubed==x**6*(1+x)**3/(1+x*x)
            assert x**6<=ratio10cubed<4*x**6
            assert 1<=ratio12squared<2
            assert x**6>h and h*h/r12<x*x
        print('Old bound fails on the explicit equatorial family, 80 exact samples.')

    def exponents():
        # Spatial scales of w,z are both r^2. v has scale r^3, h<=r^6.
        # deg X=1.  Each slow w-v contraction costs at least one power of r.
        fast_moments=0
        tests=0
        for name,top in [('simple',10),('positive quartic',10),
                         ('negative quartic',12),('negative fifth',14)]:
            ladder=list(range(top,6,-1))
            assert ladder[-1]==7 and len(ladder)==top-6
            assert top-1==ladder[0]-1
            remaining=top
            for j in ladder:
                assert j==remaining
                a=Q(j-4,2)
                assert a>0 and 3+2*a==j-1
                assert 4+2*a==6+2*(a-1)==j
                assert (j-1)+1==j
                assert (j-1)+2>=j+1
                assert (j-1)+4==j+3
                assert (j-1)+6==j+5
                assert j-6>=0 # bounded replacement multiplier
                # All rapid moments up to four letters, including both endpoints.
                for k in range(5):
                    assert 12+Q(j,2)-3*k>=0
                    fast_moments+=1
                for order in range(1,13):
                    # Worst Taylor remainder from the slow factor, with eight letters.
                    assert 6*(order-1)-3*order+24+(j-1)>=j+1
                    tests+=1
                remaining-=1
            assert remaining==6
            print(name,ladder)
        print('Moment orders:',fast_moments,'Taylor remainder comparisons:',tests)

    witness()
    exponents()
    print('PASS. These are finite arithmetic checks.')


def run():
    print('Sections 1 to 33', flush=True)
    earlier_tests()
    print('\nFinite contact and curvature variations', flush=True)
    Poly, Q, vars_, comb = contact()
    print('\nWeighted saddles and dimension counts', flush=True)
    weighted(Poly, Q, vars_, comb)
    print('\nReturning trajectories and tangent axes', flush=True)
    returning(Poly, Q, vars_, comb)
    print('\nSharp exponents and metric examples', flush=True)
    P, s, w, t, planes, O = powers()
    print('\nFibers of the finite arc condition', flush=True)
    fibers(P, s, w, t, planes, O)
    print('\nSection 18. Outer weights and descent', flush=True)
    outer()
    print('\nArithmetic checks passed. These tests cover explicit formulas, selected')
    print('families and degree comparisons. The analytic arguments are in the paper.')


if __name__ == '__main__':
    run()
