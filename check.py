"""Check the paper: references, the Lean names in claims.md, the tables against the programs in checks/, and the displayed inequalities on examples.
Python 3.10 or later, no other packages. The examples use floating point and are not a proof. The programs in checks/ are part of the proof."""
from itertools import product, combinations
from math import asin, atan, comb, cos, cosh, erf, exp, factorial, lgamma, log, pi, prod, sin, sinh, sqrt
from pathlib import Path
from fractions import Fraction
import json, random, re, subprocess, sys

root = Path(__file__).resolve().parent
K = 2/pi; k0 = sqrt(K); TOL = 1e-9
G = lambda r: K*asin(r)
u_ = lambda z: 1/sqrt(1-z*z)
J = lambda z: G(z)/z
h_ = lambda z, y: erf(z*u_(z)*y/sqrt(2))/z
chi = lambda z, y: k0*u_(z)*abs(y)-abs(h_(z, y))
chiN = lambda z: K*u_(z)-J(z)
n_ = lambda z: K*z*z*(1-2*z*z)*u_(z)
c_ = lambda z: K*z*z*u_(z)**3/2
df = lambda j: prod(range(j, 0, -2)) if j > 0 else 1
sinc = lambda y: sin(y)/y if y else 1.
RS = [.5001, .56, .6, .635, .7, .75, .82, .9]


def ok(a, b, what):
    assert a <= b+TOL*(1+abs(b)), (what, a, b)


def quad(f, a, b, n=400):
    s = (b-a)/n
    return s/3*sum((1 if i in (0, n) else 4 if i % 2 else 2)*f(a+i*s) for i in range(n+1))


def structure():
    order = re.findall(r"\\input\{(\w+)\}", (root/"paper/main.tex").read_text())
    src = "\n".join((root/f"paper/{x}.tex").read_text() for x in order)
    for ref, target in (("(?:eq)?ref", "label"), ("cite", "bibitem")):
        refs = {x.strip() for y in re.findall(r"\\"+ref+r"(?:\[[^\]]*\])?\{([^{}]*)\}", src) for x in y.split(",")}
        tags = re.findall(r"\\"+target+r"\{([^{}]*)\}", src)
        assert refs <= set(tags), refs-set(tags)
        assert len(tags) == len(set(tags))
        if ref == "cite":
            assert refs == set(tags), set(tags)-refs
    print("All references and citations have a target, and every source is cited.")


def names():
    """Look up the Lean names of claims.md in the files that its rows give, and compare the certificate of Section 7 with its copy in Lean."""
    count = 0
    for line in (root/"claims.md").read_text().splitlines():
        cells = [c.strip() for c in re.split(r"(?<!\\)\|", line)[1:-1]]
        if len(cells) != 4 or cells[2] in ("File", "---", ""):
            continue
        text = "".join((root/f"lean/{x.strip()}.lean").read_text() for x in cells[2].split(","))
        for name in re.findall(r"`([^`]*)`", cells[1]):
            last = re.escape(name.split(".")[-1])
            assert re.search(r"(?m)^(?:noncomputable |protected )*(?:theorem|lemma|def|structure|abbrev) (?:[\w.]+\.)?"+last+r"(?![\w'])", text), (name, cells[2])
            count += 1
    rows = sorted((r[0]//2, *r[1:10], *map(tuple, r[10:])) for r in map(json.loads, (root/"checks/finite.jsonl").read_text().splitlines()))
    lean = [eval(r.replace("⟨", "(").replace("⟩", ")")) for r in re.findall(r"def r\d+ : Row := (.*)", (root/"lean/Below/Grid/Data.lean").read_text())]
    assert rows == sorted((*r[:10], *(tuple(v) for v, _ in r[10])) for r in lean)
    print(count, "names of the claim index found in their files. The certificate is the one in Lean.")


def programs():
    names = ("tilt", "small", "scalar", "finite", "polar", "shrink", "factors", "dual")
    runs = {x: subprocess.Popen([sys.executable, "-B", str(root/f"checks/{x}.py")], stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True) for x in names}
    out = {}
    for name, run in runs.items():
        out[name], err = run.communicate()
        assert run.returncode == 0, err
    table = re.findall(r"&(\d+)&(\d+)&(\d+)&(\d+)&(\.\d+)", (root/"paper/finite.tex").read_text())
    found = re.findall(r"(\d+) (\d+) rows, min slack ([\d.]+) quadrature (\d+) u intervals (\d+)", out["finite"])
    assert len(found) == 3 and [(n, a, t, u, m) for n, a, t, u, m in table] == [(n, a, t, u, m[1:8]) for n, a, m, t, u in found], (table, found)
    assert [l.split()[-1] for l in out["tilt"].splitlines()] == ["16", "1", "6714", "20"]
    tex = (root/"paper/inverse.tex").read_text()
    rows = [list(map(int, re.findall(r"&(\d+)", l))) for l in tex.splitlines() if re.match(r"\$\.\d+\$ to", l)]
    last = [list(map(int, l.split()[1:])) for l in out["shrink"].splitlines() if l.startswith("last")]
    assert [r[3:] for r in rows] == [l[3:] for l in last] and sum(l[2] for l in last) == 2805
    sys.path.insert(0, str(root/"checks")); import dual
    assert {(r[2], r[6]) for r in rows} == {(C, h) for _, _, C, h, _ in dual.rows}
    gaps = {l.split()[0]: (l.split()[3], l.split()[-1]) for l in out["dual"].splitlines() if "gap" in l}
    text = (root/"paper/bounds.tex").read_text()
    table = {a: (n, g) for a, n, g in re.findall(r"\$\.(\d+)\$ to \$\.\d+\$&(\d+)&(\d+)", text)}
    assert table == gaps and sum(int(n) for n, _ in gaps.values()) == 68
    print("The eight programs pass, and the tables agree with them.")


def factors():
    for r in RS:
        w = r*r; e = .01 if r <= .71 else .02 if r <= .8 else .05
        for q in [i/12 for i in range(13)]:
            y = r*q; P = (w-y)**2/3+(1-w)*y*y/6
            Q = 8*max(y-w, 0)**3/45+(1-w)*y*y*max(7*y-6*w, 0)/45; H = 4*w*w/3+.95*y*y
            for u in [i/8 for i in range(1, 90)]:
                S, O = 2*w*u, w*q*u
                a, b = sqrt(S+2*O), sqrt(max(S-2*O, 0)); s, t = (a+b)/2, (a-b)/2
                A, B = cos(s)*cos(t), sin(s)*sin(t)/r
                p, m = exp((w-y)*u)*(A+B), exp((w+y)*u)*(A-B)
                g, g2 = exp((1-y)**2*u*u/2), exp((1+y)**2*u*u/2)
                ok(abs(p), g, "growth"); ok(abs(m), g2, "growth")
                ok(abs(p), exp(-P*u*u)+(Q+e*(1-y)**3)*u**3*g, "positive factor")
                ok(abs(p-m), y*(4*w*u*u/3+H*u**3)*g2, "difference")
    for p in [.05, .08, .125, .2, .25]:
        m = 1/p; a = (m-3)/6; b = .03+.15*max(m-8, 0)
        for i in range(1, 400):
            u = i/20
            ok((1-3*p)/24*u**4-.0007*u**6, u*u/2+log(1-p+p*cos(u))/p, "log")
            w = i/40
            F, T = exp(w/2)*(1-p+p*cos(sqrt(m*w))), exp(w/2)*sinc(sqrt(m*w))
            ok(1, F, "F_m"); ok(log(F), min(m*w*w/24, a*w*w/4+.0375*w**3), "log F_m"); ok(1-T/F, a*w+.225*w*w, "quotient")
            ok(a*w-m*m*w*w/120, 1-T/F, "global lower quotient")
            if m*w <= 9.8:
                ok(a*w-b*w*w, 1-T/F, "lower quotient"); ok(1-T, a*w+.1*w*w, "T_m")
            if w <= 1:
                F, T = exp(w/2)*cos(sqrt(w)), exp(w/2)*sinc(sqrt(w))
                ok(1-F, w*w/12+.035*w**3, "F_1"); ok(w/3, T-F, "T-F"); ok(T-F, w/3*exp(w/2), "T-F"); ok(T, exp(w/3), "T_1")
    for i in range(1, 80):
        y = i/8; g = quad(lambda t: t*exp(-t*t/2)*cos(y*t), 0, 9, 1200); dg = ((1-y*y)*g-1)/y
        ok(g, max(1-y*y/2.25, 0), "g0"); ok(-1/3, g, "g0"); ok(abs(y*y*g), 1.8 if y >= 1.5 else 2.25, "g0"); ok(abs(y**3*dg), 4.5, "g0'")
    print("One-factor bounds hold on grids.")


def cubes():
    """Functions on small cubes, with all coefficients by enumeration."""
    from fractions import Fraction as Fr
    # Lemma (half): the polynomial in d, multiplied out, and its Bernstein coefficients on [0, 1/2]
    c = [Fr(6366, 10000)-Fr(565, 1000), -1+Fr(1, 2), Fr(6366, 60000)+2*Fr(565, 1000), Fr(-1), Fr(-1, 6), Fr(0), Fr(1, 3)]
    for t in (.1, .3, .5):
        ok(abs(sum(float(k)*t**i for i, k in enumerate(c))-(.6366*(1+t*t/6)-t-(1-2*t*t)*(.565-t/2+t**4/6))), 0, "polynomial")
    bern = [sum(Fr(comb(i, k), comb(6, k))*c[k]/2**k for k in range(i+1)) for i in range(7)]
    assert bern == [Fr(179, 2500), Fr(449, 15000), Fr(5321, 600000), Fr(431, 200000), Fr(641, 225000), Fr(149, 45000), Fr(1, 2400)]
    rng = random.Random(289); count = 0
    for n in (3, 4, 5):
        states = list(product((0, 1, -1), repeat=n)); xs = list(product((1, -1), repeat=n))
        for r in RS[:: (1 if n < 5 else 3)]:
            for _ in range(2):
                while True:
                    a = [rng.choice([1, 1, 1, 2, 2, 3, 5]) for _ in range(n)]
                    if all(sum(map(int.__mul__, a, x)) for x in xs): break
                sg = lambda y: (y > 1e-12)-(y < -1e-12)
                p = (1-r)/2; d = sqrt(p); tau = 2*p; D_ = 2*r-1; eta = r/(2*(1-p)); m = 1/p; ph = .5
                sets = [S for j in range(1, n+1, 2) for S in combinations(range(n), j)]
                mean = lambda f, S: sum(f(x)*prod(x[i] for i in S) for x in xs)/len(xs)
                f = lambda x: sg(sum(map(int.__mul__, a, x)))
                fh = {S: mean(f, S) for S in sets}
                x_ = sqrt(sum(fh[(i,)]**2 for i in range(n))); v = [fh[(i,)]/x_ for i in range(n)]
                B, D = sum(t**4 for t in v), sum(t**6 for t in v); mu = max(v)
                prob = [prod(p/2 if s else 1-p for s in y) for y in states]
                def coef(g):
                    vals = [g(y) for y in states]; out = {}
                    for S in sets:
                        rest = [i for i in range(n) if i not in S]
                        for k in range(len(rest)+1):
                            for T in combinations(rest, k):
                                c = 0
                                for y, w, z in zip(states, prob, vals):
                                    if z and all(y[i] for i in S):
                                        c += w*z*prod(y[i]/d for i in S)*prod(((y[i] != 0)-p)/sqrt(p*(1-p)) for i in T)
                                out[S, T] = c
                    return out
                E = lambda fn: sum(w*fn(sum(map(float.__mul__, v, y))/d) for y, w in zip(states, prob))
                EU = lambda fn: sum(fn(sum(t*s for t, s in zip(v, x))) for x in xs)/len(xs)
                gh = coef(lambda y: sg(sum(map(int.__mul__, a, y))))
                dot = sum(d**(len(S)-1)*fh[S]*gh[S, ()] for S in sets)
                Sr = sum(r**len(S)*fh[S]**2 for S in sets)
                assert abs(dot-(1-Sr)/(2*d)) < 1e-9
                if max(fh[(i,)] for i in range(n)) >= .5: ok(G(r), Sr, "a large coefficient excludes failure")
                gP = sum(2.**(1-len(S))*eta**len(T)*c*c for (S, T), c in gh.items()); ok(gP, 2/3, "three vectors")
                xp = sum(v[i]*gh[(i,), ()] for i in range(n)); delta = k0-xp
                zeta = [gh[(i,), ()]-xp*v[i] for i in range(n)]
                L = sum(t*t for t in zeta)+eta*sum(gh[(i,), (k,)]**2 for i in range(n) for k in range(n) if i != k)
                M, C = mu*mu, B
                U0 = k0*(1-1/(2*(1-15*max(p-1/6, 0)**2))); d0 = max(0, k0/p*((1-3*p)/24-.0021*M/p))
                kk = min(M, D_/(2*r)); Fs = 1+(r/tau-1)*kk-r/tau*kk*kk
                ok(d0*B, delta, "delta"); ok(r/(tau*Fs)*max(U0-(C+tau/r)*delta/B, 0)**2*B, L, "mask")
                # two squares
                al, be = d, u_(d)/(2*u_(ph)); H = {S: k0*(-1)**(len(S)//2)*df(len(S)-2)*prod(v[i] for i in S) for S in sets}
                hz = lambda z: {S: mean(lambda x: h_(z, sum(t*s for t, s in zip(v, x))), S) for S in sets}
                hd, hr = hz(d), hz(r)
                gd = coef(lambda y: h_(d, sum(t*s for t, s in zip(v, y))/d)-2*be*h_(ph, sum(t*s for t, s in zip(v, y))/d))
                nz = lambda q, vec: sum(q**(len(S)-1)*c*c for S, c in vec.items())
                Lz = lambda z: J(z)-nz(z, {S: H[S]*z**((len(S)-1)/2) for S in sets}) if 0 else J(z)-sum(z**(len(S)-1)*H[S]**2 for S in sets)
                dcU = lambda z: EU(lambda y: chi(z, y))-chiN(z); dcV = lambda z: E(lambda y: chi(z, y))-chiN(z)
                aa = {S: hd[S]-2*al*hr[S]-(d**(len(S)-1)-2*al*r**(len(S)-1))*H[S] for S in sets}
                a1 = {S: hd[S]-d**(len(S)-1)*H[S] for S in sets}
                bb = {(S, T): c-(0 if T else (d**(len(S)-1)-2*be*ph**(len(S)-1))*H[S]) for (S, T), c in gd.items()}
                F = {S: fh[S]-H[S] for S in sets}; Q = {(S, T): c-(0 if T else H[S]) for (S, T), c in gh.items()}
                def second(A, sub):
                    return (sum(d**(len(S)-1)*F[S]*Q[S, ()] for S in sets)-al*sum(r**(len(S)-1)*(fh[S]-sub[S])**2 for S in sets)
                            -be*sum(2.**(1-len(S))*eta**len(T)*c*c for (S, T), c in Q.items())
                            -sum(A[S]*F[S] for S in sets)-sum(bb[q]*Q[q] for q in Q))
                common = Lz(d)-be*Lz(ph)+2*be*dcV(ph)-dcV(d)-sum(H[S]*bb[S, ()] for S in sets)
                left = dot-J(d)+al*(J(r)-Sr/r)+be*(2/3-gP)
                s1 = second(aa, H); sub = {S: r**(1-len(S))*hr[S] for S in sets}; s2 = second(a1, sub)
                ok(left, common-al*Lz(r)+2*al*dcU(r)-dcU(d)-sum(H[S]*aa[S] for S in sets)+s1, "two squares")
                keep = nz(1/r, hr)-J(r)+2*dcU(r)       # the smallest value of 2 kappa u_r c B in (keep)
                ok(left, common+al*keep-dcU(d)-sum(H[S]*a1[S] for S in sets)+s2, "two squares, second form")
                rho = (tau/r)**2/(4*al*be); mix = sum(2.**(len(S)-1)*eta**-len(T)*c*c for (S, T), c in bb.items() if T)
                b0 = sqrt(nz(2, {S: bb[S, ()] for S in sets})); plus = lambda A: {S: c for S, c in A.items() if len(S) > 1}
                deg1 = lambda A: sqrt(sum(A[(i,)]**2 for i in range(n)))
                circ = sqrt(nz(2, {S: (d/r)**(len(S)-1)*c for S, c in plus(aa).items()}))
                ok(s1, (x_-k0)*deg1(aa)+nz(1/r, plus(aa))/(4*al)+(b0+circ/(2*al))**2/(4*be*(1-rho))+mix/(4*be), "completed")
                e = sqrt(nz(1/tau, plus(a1))); om = sqrt(nz(tau, plus({S: sub[S]-H[S] for S in sets}))); kq = tau/r
                ok(s2, (x_-k0)*deg1(a1)+e*om+(om+b0)**2/(4*be)+kq*kq*(e+(b0+om)/(2*be))**2/(4*al-kq*kq/be)+mix/(4*be), "completed, second form")
                S_ = (m-1)/4*(c_(d)-2*be*c_(ph)); assert abs(S_+K*u_(d)*m*D_/24) < 1e-9
                assert abs(rho**2-(1-D_)**3*(3+D_)/(3*(1+D_)**4)) < 1e-9
                count += 1
    print("Peres' identity, the three vectors, the mask and both forms of the two squares hold for", count, "halfspaces on small cubes.")


def vectors():
    """The inverse norm, the moments and the pairings for vectors with one large and many equal weights."""
    rows = [(.5, .6, 500, 8170), (.6, .65, 400, 9490), (.65, .707, 400, 12998), (.707, .75, 400, 17561), (.75, .8, 300, 20526),
            (.8, .83, 245, 24449), (.83, .85, 205, 25660), (.85, .875, 165, 28197), (.875, .89, 130, 28794), (.89, .9, 110, 29481)]
    for lo, hi, C, R in rows:
        for r in (lo, hi):
            for head in (1, 4):
                n = int(1e5/C*(1.05 if head == 1 else 3)); N2 = head**2+n; B = (head**4+n)/N2**2
                if B > C/1e5: n *= 2; N2 = head**2+n; B = (head**4+n)/N2**2
                w = r*r; x1, x2 = head**2/N2, 1/N2
                # (polar), outer variable a, inner variable xi
                def inner(a):
                    q = 2*a/(1+a*a); y = r*q
                    def g(xi):
                        if xi == 0: return 2*r
                        s = sqrt(2*w*xi/(1+a*a)); t = a*s; o = []
                        for e in (1, -1):
                            P = 1
                            for z, k in ((sqrt(x1), 1), (sqrt(x2), n)): P *= (cos(s*z)*cos(t*z)+e*sin(s*z)*sin(t*z)/r)**k
                            o.append(P)
                        return exp((w-1)*xi)*(o[0]-o[1])/(q*xi)
                    return quad(lambda t: g(t*t)*2*t, 0, sqrt(30/(1-w)), 400)/(1+a*a)
                Dr = K*K*quad(inner, 1e-6, 1, 40)
                ok(Dr, G(r)+(r*n_(r)/6+R/1e6)*B, "inverse norm")
    for sizes in ([1]*9, [2]+[1]*8, [2, 2]+[1]*7, [3, 2, 1, 1, 1, 1, 1, 1, 1, 1]):
        N2 = sum(t*t for t in sizes); v = [t/sqrt(N2) for t in sizes]
        B, D = sum(t**4 for t in v), sum(t**6 for t in v); M = max(v)**2; F = sum(t**8 for t in v)
        U = [sum(t*s for t, s in zip(v, x)) for x in product((1, -1), repeat=len(v))]
        E = lambda k: sum(abs(y)**k for y in U)/len(U)/k0
        j0 = k0*((2/pi)**5*exp(-pi*pi/(8*M))/sqrt(M)+sqrt(2*pi)/90*(1+28.4*M/pi**2)); W = 4*M/pi**2
        u3, u5, u7 = 3*(3/144+30*M/540+105*M*M/2025), 60*(1/144+6*M/540+15*M*M/2025), 2520*(1/144+2*M/540+3*M*M/2025)
        ok(E(3), 2-B/2-(2/15-6*j0)*D+u3*B*B, "third moment"); ok(8-10*B+(8/3-120*j0*W)*D-u5*B*B, E(5), "fifth moment")
        ok(E(7), 48-140*B+(112+5040*j0*W*W)*D+u7*B*B, "seventh moment")
        if M > .628**2: continue
        # Lemma (seven) for f = sgn(U) where U has no zero
        if min(map(abs, U)) < 1e-9: continue
        xs = list(product((1, -1), repeat=len(v))); lev = {}; fh1 = []
        f = [1 if y > 0 else -1 for y in U]
        for j in (1, 3, 5, 7):
            cs = [sum(z*prod(x[i] for i in S) for z, x in zip(f, xs))/len(xs) for S in combinations(range(len(v)), j)]
            lev[j] = sum(c*c for c in cs)
            if j == 1: fh1 = cs
        x = sqrt(lev[1]); vv = [c/x for c in fh1]
        if max(abs(p-q) for p, q in zip(v, vv)) > 1e-9: continue
        C = B; b, e, c = .3, .1, .03; L3, L5, L7 = b/3+e/2+5*c/8, e/20+c/8, c/168; assert 4*L3*L7 >= L5**2
        A2 = (e+11*M*c/3)**2/b
        X = .8*e-2*c/3+(6*j0-2/15)*L3+(120*j0*W-8/3)*L5+(112+5040*j0*W*W)*L7+b/3-2*e+2*c+A2/2+1.5*e-5*c+25*c*c/(24*e)+25*c/8
        H = 34*c/21+2*e+7.5*c-1.5*e-25*c/4-c/3*(17-12*M)-(2-M)*A2-25*c*c/e*((4-6*M)/24+1/6)
        Z = -5*c/6+u3*L3+u5*L5+u7*L7-e+35*c/12+A2-5*e*c/(4*b)*max(1-C-2*M, 0)+25*c*c/(96*b)+9*e/8+25*c*c/(6*e)+75*c/16
        main = b/6+3*e/40+5*c/112+(b*(1-2*B/3)+.75*e+5*c/8)*(x/k0-1)
        ok(main-X*D-H*F-Z*B*B, (b*lev[3]+e*lev[5]+c*lev[7])/K, "degree seven")
    # pairings and coefficients for flat vectors
    for r, C in ((.501, .005), (.62, .004), (.75, .003), (.9, .0011)):
        n = int(1/C)+1; B = 1/n; D = B*B; p = (1-r)/2; m = 1/p; sC = sqrt(C)
        a = (m-3)/6; b = .03+.15*max(m-8, 0); R0 = 3.75*(C/B)**.25
        for l in (1, m):
            Fl = lambda w: exp(w/2)*(1-(1-cos(sqrt(l*w)))/l); Tl = lambda w: exp(w/2)*sinc(sqrt(l*w))
            for i in range(1, 61):
                xi = R0*i/60; y = xi*xi; w = y/n; A = F0 = 0; pj = 1.
                for j in range(1, 80, 2):
                    c = xi**(j-1)/(j*df(j-1)); F0 += c
                    pj = prod(1-k/n for k in range(j))
                    A += c*pj*(Tl(w)**j*Fl(w)**(n-j)-1)
                N = exp(y/2); R = (A-(l-3)*B*(y*y/24*F0-y/6*N))/(B*N)
                if l == 1:
                    ok(-R, sC*(.035*y**3+y*y/3)+C/6*(y*y+y**3)+.17/3*C*y**3, "-R_1")
                    ok(R, C*(.126*y**3+y**4/288)-D/B*(1-sC)/6*(y*y-(1-sC)*sC/4*y**3), "R_1")
                else:
                    ok(R, (a+b)*sC*y*y+a*C/2*(y*y+y**3)+m*m*C/72*y**3+.0375*sC*y**3+.56*m*m*C/576*y**4, "R_m")
                    if y <= .51: ok(-R, .225*1.002*sC*y*y+.002*a*y+a/4*y*y, "-R_m")
        # norm of the single test in degree one and three to seven against (pure) without its tail, and (omega)
        d = sqrt(p); tau = 2*p
        def err(z, j):
            g = lambda xi: exp(-xi*xi/(2*z*z))/z*xi**(j-1)*(exp(xi*xi/2)*sinc(xi/sqrt(n))**j*cos(xi/sqrt(n))**(n-j)-1)
            return K*quad(g, 0, 9*z*u_(z)+4, 1200)
        w2 = lambda j: comb(n, j)/n**j
        if r >= .635:
            om = tau/(r*r)*sqrt(sum(w2(j)*err(r, j)**2 for j in range(1, 40, 2)))
            ok(om, tau*k0*u_(r)**3/3*sqrt(sC+3*C*r*r*u_(r)**2)*sqrt(B), "omega")
        # cubic norm
        h = C**.25; sg = r*u_(r); e3 = sqrt(w2(3)/B)*abs(err(r, 3))/r**2
        ok(e3, k0/sqrt(6)*(((1-2*r*r*h*h)**-1.5-1)/h+2.55*h*r**4)+K*sg*sg*exp(-pi*pi/(8*h*h*sg*sg))/(r**3*(pi/2)**2)+.002, "cubic norm")
    print("The inverse norm, the moments, the pairings and the norms hold on the examples.")


def formulas():
    """The displayed bounds, typed again from the paper, against the programs at single points."""
    from fractions import Fraction as Fr
    sys.path.insert(0, str(root/"checks")); import polar, shrink, dual
    close = lambda a, b, what, e=1e-6: ok(abs(a-b), e*abs(b)+1e-12, what)
    plus = lambda t: max(t, 0)
    hh = lambda t: quad(lambda a: t(2*a/(1+a*a))/(1+a*a), 1e-9, 1, 200)

    def Rbound(r, C):
        w = r*r; e = .01 if r <= .71 else .02 if r <= .8 else .05
        JJ = [0]+[sum(factorial(j+2*i)/factorial(i)*(C/2)**i for i in range(3))+factorial(j+6)*C**3/(48*.74**(j+7))
                  + exp(-.3848/C)*(1.4/C)**(j+1)/(j+1) for j in (1, 2, 3)]
        def f(q):
            y = r*q; P = (w-y)**2/3+(1-w)*y*y/6; Q = 8*plus(y-w)**3/45+(1-w)*y*y*plus(7*y-6*w)/45; H = 4*w*w/3+.95*y*y
            a = sqrt(C)*((e/(1+y)**3+Q/(1-y*y)**3)*2*r*(3+y*y)*JJ[3]/3+r*H*JJ[2]/(1+y)**3)
            a += 24*C*r*P*P*(1+y*y)/(1-y*y)**4+4*r*w*(JJ[1]-1)/(3*(1+y)**2)
            T = 1.4/(C*(1+y)); a0 = 1-w-(r-w)*q; z = 1-y
            return a+min(2*r, 2/(q*T))*exp(-a0*T)/(a0*C)+P*exp(-z*T)/z*min(2*r*(T*T+2*T/z+2/z**2), (T+1/z)/q)
        return K*K*hh(f)

    def price(r, lam, M, C):
        p = (1-r)/2; tau = 1-r; D = 2*r-1; th = .25+lam*D/2
        U0 = k0*(1-1/(2*(1-15*plus(p-1/6)**2))); d0 = plus(k0/p*((1-3*p)/24-.0021*M/p))
        k = min(M, D/(2*r)); F = 1+(r/tau-1)*k-r/tau*k*k
        f = lambda k: (.25+lam/2)*k0/th*k+r/(4*th*D*F)*plus(U0-(C+tau/r)*k)**2
        lo, hi = d0, d0+3
        for _ in range(200):
            a, b = lo+(hi-lo)/3, hi-(hi-lo)/3
            if f(a) < f(b): hi = b
            else: lo = a
        return f(lo)

    def fee(b, e, c, M, C):
        j0 = k0*((2/pi)**5*exp(-pi*pi/(8*M))/sqrt(M)+sqrt(2*pi)/90*(1+28.4*M/pi**2)); W = 4*M/pi**2
        u3, u5, u7 = 3*(3/144+30*M/540+105*M*M/2025), 60*(1/144+6*M/540+15*M*M/2025), 2520*(1/144+2*M/540+3*M*M/2025)
        L3, L5, L7 = b/3+e/2+5*c/8, e/20+c/8, c/168; A2 = (e+11*M*c/3)**2/b
        X = .8*e-2*c/3+(6*j0-2/15)*L3+(120*j0*W-8/3)*L5+(112+5040*j0*W*W)*L7+b/3-2*e+2*c+A2/2+1.5*e-5*c+25*c*c/(24*e)+25*c/8
        H = 34*c/21+2*e+7.5*c-1.5*e-25*c/4-c/3*(17-12*M)-(2-M)*A2-25*c*c/e*((4-6*M)/24+1/6)
        Z = -5*c/6+u3*L3+u5*L5+u7*L7-e+35*c/12+A2-5*e*c/(4*b)*plus(1-C-2*M)+25*c*c/(96*b)+9*e/8+25*c*c/(6*e)+75*c/16
        n = min(0, H)
        return M*plus(X+M*(H+n))-n*M*M+C*plus(Z)

    def start(r, C, lam, om):
        M = min(.628**2, sqrt(C)); tau = 1-r; D = 2*r-1; th = .25+lam*D/2; d = sqrt((1-r)/2)
        A = (1+th*tau+.75*om*th*tau**3+.625*om**2*th*tau**5)/(2+r*r+.75*om*r**4+.625*om**2*r**6)
        b, e, c = (A*r*r-th*tau)/D, om*(A*r**4-th*tau**3)/D, om**2*(A*r**6-th*tau**5)/D
        left = price(r, lam, M, C)-K*(fee(b, e, c, M, C)+D*b*b*C/(9*A))
        right = (J(r)-2/3)/(2*D)+(2/3-J(d))/D-(.25+lam/2)*(2/3-K)/(2*th)-(.5-A)/D*(J(r)-K)-K*(b/6+3*e/40+5*c/112)
        return right/left if left > 0 else C

    def Xi(r, C):
        s = r*u_(r); R, T, V = sqrt(9.869)/(2*C**.25), 1.4/sqrt(C), 2/sqrt(C)
        F = K**4*(exp(-.33*R*R)/(.66*R)+exp(-.156*T*T)/(.312*T))+exp(-V*V/2)/(4*V**3)+sqrt(2*pi)/24*C*(1+5*sqrt(C)/9.869)
        z = 1.5*s; I = k0*quad(lambda t: t**4*(1-t*t/z**2)*exp(-t*t/2), 0, z)
        return k0*(.035*sqrt(C)*I+5*C/288)+1.8*K*s*s*F

    def cubic(r, C, Om):
        tau = 1-r; D = 2*r-1; th = .25+.025*D; d = sqrt((1-r)/2); h = C**.25; s = r*u_(r)
        a = (r*r+tau**2-.55*tau**3)/r**4; close((1-2*th*tau**3/r**4)/D, a, "a bar"); b = th*tau/r**2; l = sqrt(1-r*r)/2*(a+b)
        e3 = k0/sqrt(6)*(((1-2*r*r*h*h)**-1.5-1)/h+2.55*h*r**4)+K*s*s*exp(-pi*pi/(8*h*h*s*s))/(r**3*(pi/2)**2)+.002
        left = price(r, .05, h*h, C)-b*e3**2/(1-b/(l*r*r))-l/r*Om
        return ((J(r)-2/3)/(2*D)+(2/3-J(d))/D-.55*(2/3-K)/(4*th)-a/2*(J(r)-K)+b*K/6+20.8*b*k0*exp(-12.5))/left

    for r, C0, C1, C2, c in ((.55, .005, .005, .005, 7475), (.63, .01, .0048, .004, 7671), (.7, .011, .0048, .004, 9220), (.78, .021, .0048, .003, 11370), (.86, .026, .0033, .00165, 12086), (.9, .026, .0025, .0011, 11242)):
        q = Fr(str(r))
        for C in {C0, C1, C2}:
            R, up = Rbound(r, C), float(polar.angular(q-Fr(1, 10**6), q, Fr(str(C))))
            ok(R, up, "R"); ok(up, 1.06*R, "R")
            close(Xi(r, C), float(shrink.xi(q, Fr(str(C)))), "Xi")
            if r > .6:
                Om = up+2*k0*r*u_(r)*Xi(r, C)
                close(cubic(r, C, Om), float(shrink.step14(q, q, Fr(str(C)), Fr(Om))), "cubic", 1e-4)
        uv, ek = shrink.const(q, q)
        for C, (lam, om) in ((.628**2, (.5, .1)), (.2, (.1, .5)), (.05, (.075, .75)), (.03, (.075, 1)), (.02, (.05, 1))):
            got = float(shrink.seven_step(q, q, Fr(str(C)), Fr(str(lam)), Fr(str(om)), uv, ek))
            close(min(C, start(r, C, lam, om)), got, "start", 1e-4)

        # Section 11.6, divided by Delta B
        C = C2; c /= 1e6; high = r > .635; sC = sqrt(C); p = (1-r)/2; d = sqrt(p); m = 1/p; tau = 2*p; D = 2*r-1
        eta = r/(2*(1-p)); ud = u_(d); be = ud/(2*u_(.5)); al = d; y0 = 3.75**2; a = (m-3)/6; b = .03+.15*plus(m-8)
        def make(z):
            L = 1. if z == d else ud/u_(z); th = (z*z-p)/D
            Wt = (lambda x: exp(-x*x/(2*p))/d) if z == d else (lambda x: (L/z*exp(-x*x/(2*z*z))-exp(-x*x/(2*p))/d)/D)
            Hb = 0 if z == d else th/(d*z*(1-p)*(z+d*L)); Xb = 0 if z == d else 2*p*z**3*Hb/(L*th)
            for i in range(200):
                x = i/40
                if z != d: ok(-Wt(x), Hb*plus(1-x*x/Xb), "W negative part")
            neg = lambda k: 2*K*Hb*Xb**((k+1)/2)/((k+1)*(k+3)) if Xb else 0.
            I = lambda k, q=0.: K*quad(lambda x: x**k*exp(q*x*x/2)*Wt(x), 0, 12*z/sqrt(1-q*z*z)+2, 1500)
            maj = lambda x: L/z*exp(-x*x/(2*z*z))*(1 if z == d else min(1/D, th*x*x/(2*p*z*z)))
            tail = lambda f: K*quad(lambda x: maj(x)*f(x), 3.75, 3.75+14*z, 1500)
            return I, neg, tail
        def pure(M, q, l, js):
            I, neg, tail = M; ab = lambda k, q=0.: I(k, q)+2*neg(k); Ab = 1+sC*(exp(2*y0*sC/3)-1)
            tot = 0
            for j in js:
                if l == 1: A, E = .17*sC*ab(j+3), ab(j+1, 4*sC/3)**2/9*(j*sC*Ab**(j-1)+j*(j-1)*C*Ab**max(j-2, 0))
                else: A, E = sC*m/24*exp(m*C*y0**2/24)*ab(j+3), (a*ab(j+1)+.1*sC*ab(j+3))**2*(j*sC+j*(j-1)*C)
                tot += q**(j-1)/factorial(j)*(8*A*A+8*E/7)
            return sqrt(tot)+2/(sC*y0)*tail(lambda x: x*exp(q*x*x/2))
        T = make(.5); odd = range(3, 21, 2); q0 = pure(T, 2, m, range(1, 21, 2))*D
        I, neg, tail = T; ab = lambda k, q=0.: I(k, q)+2*neg(k)
        e = C*(m/24+(1+(m-1)/eta)/8); q = 2*sC*plus(.5-m/12)
        mx = .5*sqrt((m-1)/eta*sum(2**(j-1)/factorial(j)*(ab(j+1, q)+e*ab(j+5, q)+1.6*e*e*ab(j+9, q))**2 for j in range(1, 17, 2)))
        mx += 2/(sC*y0)*tail(lambda x: x*exp((1+(1-p)/r)*x*x/2))/sqrt(2)
        mix = mx*mx*D/(4*be)
        far = lambda l: k0*tail(lambda x: exp(x*x/2)*(2.51*x**3/(C*y0*y0)+abs(l-3)/6*(x*x+x**4/4)+(sC/6*x**4 if l == 1 else 0)))
        P = lambda k: I(k, 1.)+neg(k)
        sg = k0*((a+b)*sC*P(4)+a*C/2*(P(4)+P(6))+m*m*C/72*P(6)+.0375*sC*P(6)+.56*m*m*C/576*P(8)
                 + .225*1.002*sC*neg(4)+.002*a*neg(2)+a/4*neg(4))+far(m)
        S = make(d if high else r); I1, neg1, tail = S; P1 = lambda k: I1(k, 1.)+neg1(k); N1 = P1 if high else neg1
        sf = k0*(sC*(.035*N1(6)+N1(4)/3)+C/6*(N1(4)+N1(6))+.17/3*C*N1(6)); disc = 0
        if not high:
            sf += k0*C*(.126*P1(6)+P1(8)/288); disc = k0*(1-sC)/6*(I1(4, 1.)-(1-sC)*sC/4*P1(6))
        sf += far(1)
        ee = lambda z: z*z/(1-z*z); s3 = lambda z: K*u_(z)*ee(z)*(1+3*ee(z))/3; s4 = lambda z: 3*K*u_(z)*ee(z)**2*(3+5*ee(z))/8
        base = K*ud*m/24
        scV = 2.25*K*k0*ud/(3*(1-p))*((max(m*m/720, .0375)*sC+3*m*m*C/(1152*.7**2.5))/k0+.03*m*m*C+.0001)
        scU = K*k0*ud*((.035*sC+3*C/288)/k0+.144*C+.00002)*(3*p/((1-p)*D) if high else 2.25*(1+r)/(2*(1-p)*(1-r*r)))
        if high:
            sf /= D; e1 = pure(S, 1/tau, 1, odd); f1 = pure(S, 1, 1, [1]); k = tau/r
            om = tau*k0*u_(r)**3/3*sqrt(sC+3*C*r*r*u_(r)**2)
            sq = (c*sC*f1+e1*om+(om+q0)**2/(4*be)+k*k*(e1+(q0+om)/(2*be))**2/(4*al-k*k/be)+k0*ud*c)/D
            g3, g4 = be*s3(.5), be*s4(.5)
            for j in (3, 5):
                gj = K*df(j-2)**2/factorial(j)*min(be*2.**(1-j), d**(j-1)); g3 -= gj*2*comb(j, 3)*1.; g4 -= gj*3*comb(j, 4)
            coll = (sC*2*g3/2+C*g4)/D
        else:
            e1 = pure(S, 1/r, 1, odd); f1 = pure(S, 1, 1, [1]); qq = tau/r**2
            circ = min(1, qq)*pure(S, max(1, qq), 1, odd)*D; rho = (tau/r)**2/(4*al*be)
            sq = c*sC*f1+(e1*D)**2/(4*al)/D+(q0+circ/(2*al))**2/(4*be*(1-rho))/D
            dv = lambda s: (al*s(r)+be*s(.5)-s(d))/D
            coll = sC*plus(dv(s3)-disc)+C*dv(s4)
        rr = int(Fr(str(r))*1000)*dual.S//1000; gap, parts = dual.main(dual.I(rr, rr), dual.I(str(C)), dual.I(str(c)), high)
        mid = [float(x.l)/dual.S for x in parts]
        for name, mine, code in zip("base mixed squares sparse ordinary scalar collisions".split(), (base, mix, sq, sg, sf, scU+scV, coll), mid):
            # the programs bound the tails and the last terms of the series from above
            ok(mine, code+1e-6*abs(code), (r, name)); ok(code, mine+.03*abs(mine), (r, name))
    print("The typed formulas for all constants agree with the programs.")


def analysis():
    """Lemma (cos), the integral (chi) and the steps in the proofs of Sections 9 and 11."""
    def daw(x):
        if x > 7: return sum(df(2*i-1)/(2*x*x)**i for i in range(8))/(2*x)
        return sum(exp(-(x-i*.2)**2)/i for i in range(-81, 82, 2))/sqrt(pi)
    g0 = lambda y: 1-sqrt(2)*y*daw(y/sqrt(2))
    for y in (.3, 1.7, 4., 9.): ok(abs(g0(y)-quad(lambda t: t*exp(-t*t/2)*cos(y*t), 0, 10, 1200)), 1e-6, "g0")
    for v in ([1], [1, 1], [2, -1, 0, 1], [5, 3, -2, 2, 1]):
        nn = sqrt(sum(t*t for t in v)); v = [t/nn for t in v]
        for r in (.55, .75, .9):
            p = (1-r)/2; d = sqrt(p)
            for z, l in ((r, 1), (d, 1), (d, 1/p), (.5, 1/p)):
                vals = ((0, 1-p), (1, p/2), (-1, p/2)) if l > 1 else ((1, .5), (-1, .5)); s = sqrt(l) if l > 1 else 1
                direct = sum(prod(q for _, q in y)*chi(z, s*sum(t*e for t, (e, _) in zip(v, y))) for y in product(vals, repeat=len(v)))-chiN(z)
                phi = lambda t: prod(1-(1-cos(sqrt(l)*t*a))/l for a in v)
                f = lambda t: (exp(-t*t/2)-phi(t))*g0(t/(z*u_(z)))/t**2 if t > 1e-3 else 0.
                ok(abs(direct-K*k0*u_(z)*quad(f, 0, 100, 6000)), 2e-5, "integral of chi")
                lead = lambda t: -t*t*exp(-t*t/2)/24*g0(t/(z*u_(z)))
                ok(abs(K*k0*u_(z)*quad(lead, 0, 10, 400)-n_(z)/24), 1e-8, "signed term of chi")
    for head, n in ((0, 3), (1, 8), (0, 40), (2, 60), (3, 500), (5, 2250)):
        nn = sqrt(head**2+n); a, b = head/nn, 1/nn; mu = max(a, b); B = a**4+n*b**4; D = a**6+n*b**6
        Pi = lambda t: cos(t*a)*cos(t*b)**n; c0 = pi/(2*mu); N = lambda t: exp(-t*t/2)
        for i in range(1, 101):
            t = c0*i/100; x = N(t)-Pi(t)
            ok(x, (B*t**4/12+.035*D*t**6)*N(t), "cos"); ok((B*t**4/12-B*B*t**8/288)*N(t), x, "cos"); ok(x, .17*B*t**4*N(t), "cos"); ok(0, x, "cos")
        for i in range(1, 600):
            t = i*c0/40; dist = lambda t, c: abs(t-c*round(t/c)); P = abs(Pi(t))
            ok(P, exp(-t*t*(.5-.086*B*t*t)) if t*t*(.5-.086*B*t*t) > -600 else 1e99, "cos (ii)")
            ok(P, (a*a*exp(-dist(t, pi/a)**2/2) if a else 0)+n*b*b*exp(-dist(t, pi/b)**2/2), "cos (ii)")
        tail = quad(lambda s: abs(Pi(1/s))*s*s, 1/(60*c0), 1/c0, 6000)+(1/(60*c0))**3/3
        M = mu*mu
        if M <= .4: ok(tail, (K**5*exp(-pi*pi/(8*M))/sqrt(M)+sqrt(2*pi)/90*(1+28.4*M/pi**2))*D, "cos (iii)")
        if B <= .026:
            R, T, V = sqrt(9.869)/(2*B**.25), 1.4/sqrt(B), 2/sqrt(B)
            ok(tail/B, K**4*(exp(-.33*R*R)/(.66*R)+exp(-.156*T*T)/(.312*T))+exp(-V*V/2)/(4*V**3)+sqrt(2*pi)/24*B*(1+5*sqrt(B)/9.869), "cos (iv)")
    for u in (.7, 2.):          # the absolute moments of degree three, five and seven
        for j in (3, 5, 7):
            f = lambda t: (cos(t*u)-sum((-1)**i*(t*u)**(2*i)/factorial(2*i) for i in range((j+1)//2)))/t**(j+1)
            g = lambda s: f(1/s)/s**2
            val = quad(f, .08, 1, 2000)+quad(g, 1e-3, 1, 20000)+.08*(-1)**((j+1)//2)*u**(j+1)/factorial(j+1)
            ok(abs((-1)**((j+1)//2)*factorial(j)*K*val-u**j), .02*u**j, "absolute moment")
    rng = random.Random(293)
    for _ in range(4):          # the coefficients of the Hermite polynomials
        v = [rng.uniform(.2, 1) for _ in range(8)]; nn = sqrt(sum(t*t for t in v)); v = [t/nn for t in v]; B = sum(t**4 for t in v)
        xs = list(product((1, -1), repeat=8)); us = [sum(t*s for t, s in zip(v, x)) for x in xs]
        He = {3: lambda u: u**3-3*u, 5: lambda u: u**5-10*u**3+15*u, 7: lambda u: u**7-21*u**5+105*u**3-105*u}
        for S in ((0, 1, 2), (1, 2, 4, 6, 7), (0, 1, 2, 3, 4, 5, 6)):
            aS = sum(v[i]**2 for i in S); wS = 7*sum(v[i]**4 for i in S)/6+5*aS**2/6-5*B/4
            for k in (3, 5, 7):
                if k < len(S): continue
                c = sum(He[k](u)*prod(x[i] for i in S) for u, x in zip(us, xs))/len(xs)/prod(v[i] for i in S)
                ok(abs(c-factorial(k)*(1, -aS/3, wS/15)[(k-len(S))//2]), 1e-8, "Hermite coefficient")
    for i in range(1, 400):     # the inner products for (omega)
        t = i/40; N = exp(-t*t/2); a1 = 1-N*(cos(t)+t*sin(t)); a2 = N*(cos(t)+t*sin(t))-N*N*(1+t*t)
        ok(abs(a2), a1, "inner products"); ok(a1, t**4/4, "inner products"); ok(a1-a2, t**6/9, "distance")
    for k in range(1, 400):     # (neg), for the pairs in their ranges
        r = .5+k/1000; p = (1-r)/2; d = sqrt(p); D = 2*r-1
        for z in ([.5, r] if r <= .635 else [.5]):
            L = u_(d)/u_(z); th = (z*z-p)/D; H = th/(d*z*(1-p)*(z+d*L)); X = 2*p*z**3*H/(L*th); ok(X, .51, "X"); ok(.85, L, "L")
            ok(1-L, .181*D*th/p, "1-L")
            for i in range(60):
                y = X*i/50; W = (L/z*exp(-y/(2*z*z))-exp(-y/(2*p))/d)/D; ok(-W, exp(-y/(2*p))*H*max(1-y/X, 0), "negative part")
    print("The products of cosines, the integral for chi and the intermediate steps hold on examples.")


def halves():
    """Sections 3 to 7: identities and inequalities on random signs and laws."""
    sys.path.insert(0, str(root/"checks"))
    rnd = random.Random(310); gam = lambda j: K*df(j-2)**2/factorial(j)
    k1 = lambda z: 1. if z < 1e-6 else 0. if z >= 2*pi else (z/2)**2/(pi*sin(z/2)**2)*(sin(z/2)+(pi-z/2)*cos(z/2))
    ser = lambda i, o: sum((-1)**h/(2**(i-h)*factorial(i-h)*factorial(2*h+o)) for h in range(i+1))
    ajh = lambda j, h: (-1)**h*df(j-2)/(factorial(2*h+1)*2**(j//2-h)*factorial(j//2-h))
    def mul(p, q): return [sum(p[i]*q[h-i] for i in range(h+1)) for h in range(len(p))]
    for trial in range(8):
        n = 5; a = [rnd.choice([1, 1, 2, 3, rnd.random()])*(1+1e-4*rnd.random()) for _ in range(n)]
        X = list(product((-1, 1), repeat=n)); f = {y: 1 if sum(map(lambda u, w: u*w, a, y)) > 0 else -1 for y in X}
        sets = [S for j in range(1, n+1, 2) for S in combinations(range(n), j)]
        co = {S: sum(f[y]*prod(y[i] for i in S) for y in X)/2**n for S in sets}
        x = sqrt(sum(co[(i,)]**2 for i in range(n))); v = [co[(i,)]/x for i in range(n)]
        s = [w*w for w in v]; B = sum(w*w for w in s); D = sum(w**3 for w in s); b = sqrt(B)
        U = {y: sum(map(lambda u, w: u*w, v, y)) for y in X}
        ex = lambda h: sum(h(y) for y in X)/2**n
        H = {S: k0*(-1)**(len(S)//2)*df(len(S)-2)*prod(v[i] for i in S) for S in sets}
        W = {j: sum(co[S]**2 for S in sets if len(S) == j) for j in (1, 3, 5)}
        exc = lambda z: sum(z**(j-1)*W[j] for j in W)-J(z)
        import tilt
        rate = .057*B if b < .002 else (.074-.14*max(0, b-.13))*B if b <= .28 else .00274
        ok(rate, exc(.5), "Theorem 3.1")
        # Lemma 5.1
        l, w = .91, 2.27*b; mu = lambda t: sum(sin(t*y)**2 for y in v)
        Gam = quad(lambda t: k1(w*t)*exp(-(1-l)*mu(t)/2), 0, 2*pi/w)/pi
        T = 2*pi/w
        M = lambda y: K*(quad(lambda t: (1-k1(w*t)*cos(t*y))/t**2 if t > 1e-4 else w*w/24+y*y/2, 0, T)+1/T)
        V = {S: ex(lambda y: K*quad(lambda t: k1(w*t)*(sin(t*U[y])/t if t else U[y]), 0, T)*prod(y[i] for i in S)) for S in sets}
        em = ex(lambda y: M(U[y])); ok(ex(lambda y: abs(U[y])), em, "majorant")
        ok(sum(l**len(S)*(co[S]-V[S])**2 for S in sets), 4*Gam*(em-x), "Lemma 5.1")
        lam = D/b**3
        Sf = lambda z: sinc(sqrt(z))**2 if z <= pi**2 else 0
        for t in (.3, 1, 2, 4, 9):
            ok(t*t*max(Sf(B*t*t), (1-b)*Sf((1-lam)/(1-b)*B*t*t)), mu(t), "(5.1)")
        # Lemma 5.2
        for j in (3, 5, 7):
            th = lambda y: k0*sum(ajh(j, h)*U[y]**(2*h+1) for h in range(j//2+1))
            for S in sets:
                k = len(S); c = ex(lambda y: th(y)*prod(y[i] for i in S)); p = [1.]+[0.]*4
                for i in range(n): p = mul(p, [ser(h, int(i in S))*s[i]**h for h in range(5)])
                e = df(j-2)/df(k-2)*p[(j-k)//2]*H[S] if k <= j else 0
                assert abs(c-e) < 1e-9, ("Lemma 5.2", j, S)
        # Section 4: masks
        p, m4 = .05, 0.; e = sqrt(p); A3 = m1 = 0.; Q = dict.fromkeys(sets, 0.); lawi = [[] for _ in v]
        for y in product((-1, 0, 1), repeat=n):
            pr = prod(p/2 if q else 1-p for q in y); t = sum(map(lambda u, q: u*q, v, y))/e
            m1 += pr*abs(t); A3 += pr*abs(t)**3; g = (t > 1e-12)-(t < -1e-12)
            for S in sets: Q[S] += pr*g*prod(y[i]/e for i in S)
            for i in range(n):
                if y[i] == 0: lawi[i].append((pr/(1-p), abs(t)))
        rhs = 3*m1-A3
        for i in range(n):
            if abs(v[i]) < 1e-9: continue
            c = abs(v[i])/e; P = sum(q*((t < c-1e-12)+.5*(abs(t-c) <= 1e-12)) for q, t in lawi[i]); A = sum(q*max(0, c-t) for q, t in lawi[i])
            ok(c*P, 3*A, "tent"); rhs += s[i]*(3*(1-p)*A-2*c*P); assert abs(abs(Q[(i,)])-e*P) < 1e-9
        assert abs(6/k0*sum(H[S]*Q[S] for S in sets if len(S) == 3)-rhs) < 1e-8, "(4.2)"
        ok(k0-.126*B/p, m1, "first moment")
        # Section 3: the dual norm, and the pairing with f
        for c in (0, .045):
            aa = [q/(2*b) for q in s]; L = 1+b/2; N = 0.; pair = 0.; T3 = {}
            m = 4; vv = v[:m]
            for y in product((-1, 0, 1), repeat=n):
                t = 2*sum(map(lambda u, q: u*q, v, y)); T3[y] = (t-c*t**3)*prod(1+q*((4*abs(o)-1)/sqrt(3))/sqrt(3) for q, o in zip(aa, y))
            basis = lambda typ, o: 1 if typ == 0 else 2*o if typ == 1 else (4*abs(o)-1)/sqrt(3)
            if trial < 2:
                tab = [T3[y]*prod(1/8 if o else 3/4 for o in y) for y in product((-1, 0, 1), repeat=n)]
                for ax in range(n):  # transform one coordinate at a time
                    st = 3**(n-1-ax); new = tab[:]
                    for idx in range(3**n):
                        if (idx//st) % 3 == 0:
                            q = [tab[idx+o*st] for o in range(3)]
                            for typ in range(3): new[idx+typ*st] = sum(q[o]*basis(typ, o-1) for o in range(3))
                    tab = new
                for typ, val in zip(product(range(3), repeat=n), tab):
                    j, k = typ.count(1), typ.count(2)
                    if j: N += 2**(j-1)*3**k*val**2
                    if j and not k: pair += val*co.get(tuple(i for i in range(n) if typ[i] == 1), 0)
                mean = lambda h: sum(q*q/B*h(q/b) for q in s)
                a_ = lambda z: z/2; w_ = lambda z: (1+z/2)**2/(1+z*z/4); k_ = lambda z: 4-3*(1+z/2)*(1+1.5*z)/(1+z*z/4)
                E_ = lambda z: ((3-z/2)*(1+z/2)/(1+z*z/4))**2; Xm = mean(lambda z: 1+b/(1+z*z/4)); th = mean(lambda z: 1-3*c*(1+b*(2+z/2)/(1+z*z/4)))
                rhs = Xm*th**2-2*c*B*th*mean(lambda z: w_(z)*k_(z))+9*c*c*B*mean(E_)*Xm+c*c*b**3*mean(lambda z: w_(z)*z*(k_(z)**2-9*E_(z)))
                rhs += 24*c*c*(Xm**3-3*B*Xm*mean(lambda z: w_(z)**2)+2*b**3*mean(lambda z: z*w_(z)**3))
                assert abs(N-rhs*prod(1+q*q for q in aa)) < 1e-8*N, ("dual norm", N, rhs*prod(1+q*q for q in aa))
                Mm = sum(q*(1+o)**2 for q, o in zip(s, aa)); W3 = ex(lambda y: f[y]*sum(v[i]*(1+aa[i])*y[i] for i in range(n))**3)
                val = x*(L+c*(3*L*(Mm-L)-sum(q*q*((1+o)*(1-3*o)+2*(1+o)**3) for q, o in zip(s, aa))))-c*W3
                assert abs(pair-val) < 1e-9, ("pairing", pair, val)
    # Lemma 3.2: coefficients of the interpolation; Lemma 7.4 on random laws
    for n in (6, 8, 12, 20):
        for q in (.9, 1.):
            for r in (.05, .3, .49):
                La = (2.**(4-n)-r**(n-4))/(q**(n-4)-r**(n-4)); c = lambda j: 2.**(1-j)-La*(2*q)**-4*q**(j-1)-(1-La)*(2*r)**-4*r**(j-1)
                ok(c(1), c(3), "(L),(C)"); ok(c(3), 0, "(C)")
                for j in range(5, 41, 2):
                    lim = 2.**(1-j)-(2*q)**-n*q**(j-1)
                    if j < n: ok(0, c(j), "sign"); ok(c(j), lim, "size")
                    else: ok(c(j), 0, "sign"); ok(lim, c(j), "size")
    for trial in range(30):
        n = 8; s = [rnd.random()**3+.01 for _ in range(n)]; z = sum(s); s = [q/z for q in s]
        B = sum(q*q for q in s); D = sum(q**3 for q in s); b = sqrt(B); la = D/b**3; C = lambda i: comb(i, 2)
        Om = lambda i: min(1, 1-C(i)*B+2*comb(i, 3)*D+3*comb(i, 4)*B*B)
        for k in (3, 5, 7):
            m = [0.]*6
            for S in combinations(range(n), k):
                pr = factorial(k)*prod(s[i] for i in S); u = sum(s[i] for i in S)/b; w = sum(s[i]**2 for i in S)/B
                for i, q in enumerate((1, u, w, u*u-w, (1-2/k**2)*u**3-(3-4/k)*u*w, (u-k*b)**2)): m[i] += pr*q
            Xi = min(1-la*(1-(1-b)**(k-1)), Om(k-1)-(k-1)*b*la*max(0, (1-b)**(k-2)-C(k-2)*B))
            low = [1-C(k)*B, k*b*(1-(k-1)*b*la-C(k-1)*B), k*b*la*(1-(k-1)*b-C(k-1)*B), k*(k-1)*B*((1-la)*(1-C(k-2)*B)-2*(k-2)*b*la), 0, 0]
            up = [Om(k), k*b*Xi, k*b*la*Xi, k*(k-1)*B*(1-la*la)*Om(k-2), k*(k-1)*(k-2)*b**3*Om(k-3), k*b*(la-b)]
            for i in range(6):
                if i != 4: ok(low[i], m[i], ("Lemma 7.4 low", i))
                ok(m[i], up[i], ("Lemma 7.4", i))
    # Lemma 6.3 for equal weights and for one larger weight, and the two sums in Lemma 6.4
    for n, big in ((2501, 1), (10001, 1), (10001, 12)):
        nrm = sqrt(n-1+big*big); B = (n-1+big**4)/nrm**4; b = sqrt(B); h0 = 0
        assert b <= .02
        pk = [exp(lgamma(n)-lgamma(k+1)-lgamma(n-k)-(n-1)*log(2)) for k in range(n)]
        while 2**h0*b < .01: h0 += 1
        for h in range(1, 10+h0):
            e = sum(q*(abs(n-1-2*k+big)/nrm)**(2*h+1) for k, q in enumerate(pk))
            e = e/(k0*factorial(2*h+1))-1/df(2*h+1)+B/12/df(2*h-3)
            ok(abs(e), .058*b**3/df(2*h-5)+1e-11, ("Lemma 6.3", n, big, h))
    Lm = lambda m: Fraction(comb(2*m, m), 4**m)
    for j in range(7, 60, 2):
        m = j//2; a = [Fraction((-1)**h*df(j-2), 2**(m-h)*factorial(m-h)) for h in range(m+1)]
        assert sum(q/df(2*h+1) for h, q in enumerate(a)) == Lm(m)/j
        assert sum(q/df(2*h-3) for h, q in enumerate(a) if h) == 2*Lm(m-2)-Lm(m-1)
    print("sections 3 to 7: identities and inequalities hold on the examples")


if __name__ == "__main__":
    structure(); names(); programs(); halves(); formulas(); factors(); cubes(); vectors(); analysis()
