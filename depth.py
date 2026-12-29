# stage 1: B(n) definitions side by side, the two ratio exclusions, and exact hull depths for small n.
# Written from the statements only. Integers and Fractions; no floating point.
import sys, itertools
from fractions import Fraction
from functools import lru_cache
from collections import Counter

FORCE = '--force-fail' in sys.argv
BAD = 0
CHECKS = 0


def check(name, ok, info=''):
    global BAD, CHECKS
    CHECKS += 1
    if not ok:
        BAD += 1
    if not ok or info:
        print(('ok   ' if ok else 'BAD  ') + name + (' ' + str(info) if info != '' else ''))


def divisors(n):
    return [d for d in range(1, n + 1) if n % d == 0]


def omega(n):
    c, p = 0, 2
    while n > 1:
        while n % p == 0:
            n //= p
            c += 1
        p += 1
    return c


# --- (a) Shields 23644544, equations (T) and (arithmetic-bound), closed form.
def nu2(D):
    a = 0
    while D % 2 == 0:
        D //= 2
        a += 1
    return a


def T_closed(e, D):
    a2 = nu2(D)
    ao = omega(D) - a2
    eps = 0 if e == 4 else 1
    return min(a2 + ao, (2 * a2 + 4 * ao + eps) // 3)


def B_shields(n):
    if n <= 4:
        return min(n, 2)
    best = 3
    for d in divisors(n):
        if n // d >= 3:
            for e in divisors(d):
                if e >= 4:
                    best = max(best, 4 + T_closed(e, d // e))
    return best


# --- (b) ascending chains: strict chains 4<=p0|p1|...|pL, n/pL>=3, no quotient pair 2,2, no first quotient 2 when p0=4.
@lru_cache(maxsize=None)
def longest(m, prev2):
    """longest admissible list of further quotients r with product r1...rk, 3 <= m/(product)"""
    best = 0
    for r in divisors(m):
        if r >= 2 and m // r >= 3 and not (r == 2 and prev2):
            best = max(best, 1 + longest(m // r, r == 2))
    return best


def B_chain(n):
    best = 3
    for e in divisors(n):
        if e >= 4 and n // e >= 3:
            best = max(best, 4 + longest(n // e, e == 4))
    return best


# --- (c) factorization: n = s p1...pr q, s>=3, q>=4, and formula (14) by prime counts.
@lru_cache(maxsize=None)
def middle(m, q4end):
    """largest r with m = p1...pr, no adjacent 2,2, last one not 2 if q4end; -1 when impossible"""
    if m == 1:
        return 0
    best = -1
    for p in divisors(m):
        if p >= 2 and not (p == 2 and q4end):
            v = middle(m // p, p == 2)
            if v >= 0:
                best = max(best, v + 1)
    return best


def B_product(n):
    best = 3
    for q in divisors(n):
        if q >= 4:
            for s in divisors(n // q):
                if s >= 3:
                    v = middle(n // q // s, q == 4)
                    if v >= 0:
                        best = max(best, v + 4)
    return best


def B_14(n):
    def small_s(s):
        return s == 4 or (s % 2 == 1 and s >= 3 and omega(s) == 1)

    def small_q(q):
        return q in (4, 6, 8, 9) or (q >= 5 and omega(q) == 1)
    best = 3
    for q in divisors(n):
        if small_q(q):
            for s in divisors(n // q):
                if small_s(s):
                    m = n // q // s
                    a = nu2(m)
                    b = omega(m) - a
                    x = max(0, a - b - (1 if q > 4 else 0))
                    best = max(best, 4 + a + b - (x + 2) // 3)
    return best


LIM = 3000
print('== B(n): four definitions, 5 <= n <=', LIM)
diff = []
for n in range(5, LIM + 1):
    v = (B_shields(n), B_chain(n), B_product(n), B_14(n))
    if FORCE and n == 72:
        v = (v[0] + 1,) + v[1:]
    if len(set(v)) != 1 or v[0] > omega(n) + 2 and n > 5 and v[0] > 3:
        diff.append((n, v))
check('Bn_definitions_equal', not diff, 'range 5..%d mismatches=%d %s' % (LIM, len(diff), diff[:3]))
tab = {n: B_chain(n) for n in (12, 15, 24, 30, 36, 45, 48, 64, 72, 108, 180, 216)}
print('   table', tab)
check('Bn_table', tab == {12: 4, 15: 4, 24: 4, 30: 5, 36: 5, 45: 5, 48: 5, 64: 5, 72: 6, 108: 6, 180: 7, 216: 7}, '')
check('Bn_depth3_exactly_primes_2p_8_9',
      [n for n in range(5, 400) if B_chain(n) == 3] ==
      [n for n in range(5, 400) if omega(n) == 1 or (n % 2 == 0 and omega(n // 2) == 1) or n in (8, 9)], 'range 5..399')

# --- the two exclusions as congruences, for the period step (x = new part, y = previous reduced part)
print('== the two exclusions')
bad = 0
cnt = 0
for a in range(1, 200):
    for x in range(a, 4 * a, a):
        if x % (2 * a):                       # x in aZ, not in 2aZ
            for y in range(2 * a, 4 * a, 2 * a):   # 0<y<4a, y in 2aZ
                cnt += 1
                bad += (x + y + x) % (4 * a) != 0
check('exclusion_1_4a_2a_a', bad == 0, 'x+y = -x mod 4a, cases=%d' % cnt)
bad = 0
for x in range(0, 8):
    if x % 4 == 2:
        for y in (4,):
            bad += (x + y + x) % 8 != 0
check('exclusion_2_e4_8', bad == 0, 'x=2 mod 4, y=4 mod 8 gives x+y=-x mod 8')
# complementary: with any other quotient pair the reflection does not force equality
wit = []
for a in range(1, 13):
    for r in range(2, 7):
        for R in range(2, 7):
            if (r, R) == (2, 2):
                continue
            t, L = a * r, a * r * R
            free = any((x + y + x) % L for x in range(a, L, a) if x % t for y in range(t, L, t))
            wit.append(free)
check('exclusion_only_2_2', all(wit), 'other quotient pairs leave a free position, pairs=%d' % len(wit))
bad = [(e, 'e') for e in range(4, 30) for P in range(2 * e, 9 * e, e)
       if (e, P) != (4, 8) and not any((x + y + x) % P for x in range(1, P) if x % e and x % e not in (1, e - 1)
                                       for y in range(e, P, e))]
check('exclusion_only_e4_8', not bad, 'first quotient 2 is blocked only for e=4')
# e = 3: every residue off 3Z is directed, so no further step
check('e3_no_neutral', all(x % 3 in (1, 2) for x in range(1, 300) if x % 3), 'e=3 leaves no neutral residue')


# --- exact hull depths
def inventory(n, X, d):
    c = Counter()
    cuts = sorted(X)
    for k in range(0, min(d, len(cuts) + 1)):
        for Z in itertools.combinations(cuts, k):
            pts = (0,) + Z + (n,)
            c[tuple(sorted(pts[i + 1] - pts[i] for i in range(k + 1)))] += 1
    return c


def partitions(n, m=None):
    m = m or n
    if n == 0:
        yield ()
        return
    for a in range(min(n, m), 0, -1):
        for r in partitions(n - a, a):
            yield (a,) + r


def simplex_hull(points, target):
    """exact phase one, Bland rule. Returns ('in', weights) or ('out', functional f, bound) with f.target > f.points."""
    m = len(target) + 1
    cols = [list(p) + [1] for p in points]
    b = [Fraction(x) for x in list(target) + [1]]
    N = len(cols)
    T = [[Fraction(cols[j][i]) for j in range(N)] + [Fraction(int(i == k)) for k in range(m)] + [b[i]] for i in range(m)]
    basis = [N + i for i in range(m)]
    cost = [Fraction(0)] * N + [Fraction(1)] * m
    z = [cost[j] - sum(T[i][j] for i in range(m)) for j in range(N + m)] + [-sum(b)]
    while True:
        enter = next((j for j in range(N + m) if z[j] < 0), None)
        if enter is None:
            break
        rows = [(T[i][-1] / T[i][enter], basis[i], i) for i in range(m) if T[i][enter] > 0]
        _, _, r = min(rows)
        piv = T[r][enter]
        T[r] = [x / piv for x in T[r]]
        for i in range(m):
            if i != r and T[i][enter] != 0:
                f = T[i][enter]
                T[i] = [x - f * y for x, y in zip(T[i], T[r])]
        f = z[enter]
        z = [x - f * y for x, y in zip(z, T[r])]
        basis[r] = enter
    if z[-1] == 0:
        w = [Fraction(0)] * N
        for i, j in enumerate(basis):
            if j < N:
                w[j] = T[i][-1]
        return 'in', w
    y = [1 - z[N + i] for i in range(m)]
    return 'out', y


def analyse(n, fixed):
    """minimal separating and exposing depths over all classes; every verdict is re-checked by its certificate"""
    subsets = [tuple(c for c in range(1, n) if m >> (c - 1) & 1) for m in range(1 << (n - 1))]
    full = {}
    for X in subsets:
        full.setdefault(tuple(sorted(inventory(n, X, n).items())), []).append(X)
    reps = [min(v, key=lambda x: (len(x), x)) for v in full.values()]
    parts = sorted((tuple(sorted(p)) for p in partitions(n)), key=lambda p: (len(p), p))
    groups = {}
    for X in reps:
        groups.setdefault(len(X) if fixed else 0, []).append(X)
    sep = exp = None
    notes = []
    for d in range(1, n + 1):
        cols = [p for p in parts if len(p) <= d]
        s_ok = e_ok = True
        for G in groups.values():
            vec = {X: tuple(inventory(n, X, d)[p] for p in cols) for X in G}
            if len(set(vec.values())) < len(G):
                s_ok = e_ok = False
                continue
            for X in G:
                others = [Y for Y in G if Y != X]
                if not others:
                    continue
                kind, cert = simplex_hull([vec[Y] for Y in others], vec[X])
                if kind == 'in':
                    ok = sum(cert) == 1 and min(cert) >= 0 and all(
                        sum(w * vec[Y][i] for w, Y in zip(cert, others)) == vec[X][i] for i in range(len(cols)))
                    check('hull_certificate', ok)
                    e_ok = False
                    if len(notes) < 40:
                        notes.append((d, X, [(str(w), Y) for w, Y in zip(cert, others) if w]))
                else:
                    f = cert[:-1]
                    val = sum(a * c for a, c in zip(f, vec[X]))
                    check('separating_certificate',
                          all(sum(a * c for a, c in zip(f, vec[Y])) < val for Y in others))
        if s_ok and sep is None:
            sep = d
        if e_ok and exp is None:
            exp = d
        if sep and exp:
            break
    return sep, exp, notes, len(reps)


print('== exact hull depths (rational simplex, each verdict re-checked by its own certificate)')
res = {}
for n in range(1, 9):
    s, e, notes, k = analyse(n, False)
    fs, fe, _, _ = analyse(n, True)
    res[n] = (s, e, fs, fe)
    B = B_shields(n)
    print('   n=%d classes=%d unrestricted (sep,exp)=(%d,%d) fixed-cut (sep,exp)=(%d,%d) B=%d max(B,min(n,3))=%d'
          % (n, k, s, e, fs, fe, B, max(B, min(n, 3))))
    if n in (3, 4):
        print('      depth-2 non-exposed:', [x for x in notes if x[0] == 2])
    if FORCE and n == 3:
        e = 2
    check('unrestricted_exp_n%d' % n, e == max(B, min(n, 3)))
    check('unrestricted_sep_n%d' % n, s == B)
    check('fixed_cut_B_suffices_n%d' % n, fe <= B and fs <= B)
    if n >= 5:
        check('fixed_cut_exact_n%d' % n, fs == fe == B)
# midpoint: {1} between the empty set and {1,n-1} at depth 2, for every n>=3; broken at depth 3
for n in range(3, 13):
    a, o, z = (inventory(n, x, 2) for x in ((1,), (), (1, n - 1)))
    keys = set(a) | set(o) | set(z)
    check('midpoint_depth2_n%d' % n, all(2 * a[k] == o[k] + z[k] for k in keys))
    a, o, z = (inventory(n, x, 3) for x in ((1,), (), (1, n - 1)))
    keys = set(a) | set(o) | set(z)
    check('midpoint_broken_depth3_n%d' % n, any(2 * a[k] != o[k] + z[k] for k in keys))
CH = {}


def all_chains(n):
    """strict chains (p0,...,pL) of Theorem C"""
    if n in CH:
        return CH[n]
    out = []

    def grow(ch):
        out.append(tuple(ch))
        for r in range(2, n // (3 * ch[-1]) + 1):
            p = ch[-1] * r
            if n % p:
                continue
            if r == 2 and (ch == [4] or len(ch) >= 2 and ch[-1] == 2 * ch[-2]):
                continue
            grow(ch + [p])
    for e in divisors(n):
        if e >= 4 and n // e >= 3:
            grow([e])
    CH[n] = out
    return out


# ---------------------------------------------------------------- 3. section 5
def chain_words(n, ch):
    """the two words of Theorem C as bit lists"""
    L = len(ch) - 1
    p = list(ch) + [n]
    b = [0] * n
    for x in range(1, n):
        if x % p[0] == 1 or x % p[1] in (2, p[1] - 2):
            b[x] = 1
        for j in range(1, L + 1):
            if x % p[j + 1] in (p[j - 1], p[j + 1] - p[j - 1]):
                b[x] = 1
    X, Y = b[:], b[:]
    X[p[L]] = 1
    Y[n - p[L]] = 1
    return X, Y


def labelled(b, parts, start=0):
    """number of orders of the labelled parts whose proper partial sums (shifted by start) are cuts"""
    k = len(parts)
    sums = [0] * (1 << k)
    for m in range(1, 1 << k):
        lo = m & -m
        sums[m] = sums[m ^ lo] + parts[lo.bit_length() - 1]
    full = (1 << k) - 1
    f = [0] * (1 << k)
    f[0] = 1
    for m in range(1, full + 1):
        t = 0
        for i in range(k):
            if m >> i & 1:
                t += f[m ^ (1 << i)]
        f[m] = t if m == full or b[start + sums[m]] else 0
    return f[full]


def fact(k):
    r = 1
    for i in range(2, k + 1):
        r *= i
    return r


def ordinary(b, lam):
    v = labelled(b, lam)
    q = 1
    for c in Counter(lam).values():
        q *= fact(c)
    assert v % q == 0
    return v // q



results=[]
for n in range(5,201):
    for ch in all_chains(n):
        X,Y=chain_words(n,ch)
        lam=(1,1,n-sum(ch)-2,*ch)
        x,y=ordinary(X,lam),ordinary(Y,lam)
        check('unit',x-y==(-1)**len(ch))
        results.append((n,ch,x,y))
deep=[r for r in results if len(r[1])>=4]
print('deep',deep)
check('unique',deep==[(180,(5,10,30,60),89,88)])
check('chain total',len(results)==880 and sum(x-y for n,ch,x,y in results)==-162,'880 chains, signed sum -162')
check('sum B, 5..400',sum(B_chain(n) for n in range(5,401))==1695,'1695')
print('CHECKS=%d BAD=%d FloatOps=0' % (CHECKS, BAD))
sys.exit(1 if BAD else 0)
