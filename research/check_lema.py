"""Exact finite checks for the fourth review. Python 3.11+ standard library."""
from collections import defaultdict
from bisect import bisect_left, bisect_right
from fractions import Fraction
from math import gcd, isqrt, lcm

def primes(N):
    sieve = bytearray(b'\1') * (N+1)
    sieve[:2] = b'\0\0'
    for i in range(2, isqrt(N)+1):
        if sieve[i]:
            sieve[i*i::i] = bytes((N-i*i)//i+1)
    return [i for i in range(N+1) if sieve[i]]

def intervals(B):
    D = lcm(*range(1,B+1))
    seen = defaultdict(list)
    pairs = []
    for a in range(1,B+1):
        s = 0
        for b in range(a,B+1):
            s += D//b
            for c,d in seen[(-s)%D]:
                pairs.append((c,d,a,b))
            if 2*s % D == 0:
                pairs.append((a,b,a,b))
            seen[s%D].append((a,b))
    for a,b,c,d in pairs:
        assert sum((Fraction(1,i) for u,v in [(a,b),(c,d)] for i in range(u,v+1))).denominator == 1
    print('288 unordered with repetition, endpoints <=',B, 'count',len(pairs),pairs)

def harmonic(B):
    # For p^e <= n < p^(e+1), the leading digit controls cancellation.
    ok = bytearray(b'\1')*(B+1)
    for p in primes(B):
        power = p
        while power<=B:
            h = 0
            for d in range(1,min(p-1,B//power)+1):
                h = (h + pow(d,-1,p))%p
                if not h:
                    start,stop = d*power,min((d+1)*power,B+1)
                    ok[start:stop] = bytes(stop-start)
            power *= p
    D,H = 1, Fraction(0)
    for i in range(1,min(B,5000)+1):
        D,H = lcm(i,D),H+Fraction(1,i)
        assert bool(ok[i]) == (H.denominator==D)
    for n in (100,1000,10000,100000,B):
        print('291 through',n, 'count',sum(ok[1:n+1]), 'last',ok.rfind(1,1,n+1))

def signed_obstruction(N):
    # A prime p in (n/2,n] occurs in exactly one denominator.
    ps = primes(N)
    left = []
    D = 1
    for n in range(1,N+1):
        D = lcm(D,n)
        for j in range(bisect_right(ps,n)-1,-1,-1):
            p = ps[j]
            if 2*p<=n:
                left.append(n)
                break
            residue = (D%(p*p))//p
            if residue != 1 and residue != p-1:
                break
        else:
            left.append(n)
    print('317 through',N,'not excluded by a single large prime',left)

def subset_sums(weights):
    acc = [0]
    for w in weights:
        acc += [x+w for x in acc]
    return sorted(set(acc))

def distance(N):
    D = lcm(*range(1,N+1))
    X = subset_sums([D//i for i in range(1,N//2+1)])
    Y = subset_sums([D//i for i in range(N//2+1,N+1)])
    best = D
    for a in X:
        t = D-a
        j,k = bisect_left(Y,t),bisect_right(Y,t)
        if j: best = min(best,t-Y[j-1])
        if k<len(Y): best = min(best,Y[k]-t)
    assert best>0
    print('311 N',N,'delta',Fraction(best,D),'scaled numerator',best)

def signed(weights):
    vals = [(0,0,0)]
    for bit,w in weights:
        vals += [(x+w,a|bit,b) for x,a,b in vals] + [(x-w,a,b|bit) for x,a,b in vals]
    return vals

def relations(N):
    D = lcm(*range(1,N+1))
    pairs = [(1<<(i-1),D//i) for i in range(1,N+1)]
    table = defaultdict(list)
    for x,a,b in signed(pairs[:N//2]):
        table[x].append((a,b))
    zero = []
    for x,a,b in signed(pairs[N//2:]):
        for c,d in table.get(-x,()):
            if (a|c) > (b|d):
                zero.append((a|c,b|d))
    # A proper zero subsum must respect the signs, up to simultaneous reversal.
    minimal = []
    def subset(x,y): return x & y == x
    for a,b in sorted(zero,key=lambda z:(z[0]|z[1]).bit_count()):
        if any((subset(c,a) and subset(d,b)) or (subset(c,b) and subset(d,a))
               for c,d in minimal): continue
        minimal.append((a,b))
    supports = []
    for s in sorted({a|b for a,b in minimal},key=lambda x:(x.bit_count(),x)):
        if not any(subset(t,s) for t in supports): supports.append(s)
    def largest(mask):
        # To avoid the first contained support delete at least one of its bits.
        if mask in memo: return memo[mask]
        s = next((t for t in supports if subset(t,mask)),0)
        if not s: return mask
        best = 0
        while s:
            bit = s & -s
            s ^= bit
            z = largest(mask ^ bit)
            if z.bit_count()>best.bit_count(): best=z
        memo[mask]=best
        return best
    memo = {}
    def elems(m): return [i+1 for i in range(N) if m>>i&1]
    sol = largest((1<<N)-1)
    assert len(subset_sums([D//i for i in elems(sol)])) == 1<<sol.bit_count()
    a,b = max(minimal,key=lambda z:(z[0]|z[1]).bit_count())
    assert sum(D//i for i in elems(a)) == sum(D//i for i in elems(b))
    print('319 N',N,'max',(a|b).bit_count(),'signs',elems(a),elems(b))
    print('321 N',N,'R',sol.bit_count(),'witness',elems(sol),'forbidden minimal supports',len(supports))

def strict_cover():
    ps = primes(10_000)
    table = set(ps)
    mass, rest, product = Fraction(0), Fraction(0), Fraction(1)
    first = None
    for p in ps[2:]:
        mass += Fraction(1,p-1)
        if mass >= 1 and not first:
            first = p
        q = (p-1)//2
        if q in table:
            product *= Fraction(q-1,q)
        else:
            rest += Fraction(1,p-1)
        if rest**2 >= product:
            assert first
            print('273 first admissible largest p, union bound',first,'parity and CRT',p)
            return
    raise AssertionError('increase search range')

def prime_pairs(B):
    ps = primes(2*B)
    table = set(ps)
    hits = [p for p in ps if (p+1)//2 in table]
    last = []
    for n in range(1,B+1):
        i = bisect_left(hits,n)
        if i==len(hits) or hits[i]>2*n:
            last.append(n)
    print('287 prime variant through',B,'exceptions',last)

def short_gaps(K):
    # First denominator < k. Fix the last d and remove each unique carrier
    # of a prime power, iterating the argument on the available denominators.
    examined = 0
    for d in range(2,3*K-2):
        cand = set(range(2,d+1))
        old = None
        while old != cand:
            old = cand.copy()
            for p in primes(d):
                q = p
                while q <= d:
                    multiples = [i for i in range(q,d+1,q) if i in cand]
                    if len(multiples)==1:
                        cand.remove(multiples[0])
                    q *= p
        D = lcm(*cand)
        def search(i,depth,rem):
            nonlocal examined
            if i not in cand or rem<=0 or depth>=K:
                return
            examined += 1
            r = rem-D//i
            assert r!=0, (i,depth,d)
            if r>0 and 2*r <= (K-depth-1)*D:
                search(i-1,depth+1,r)
                search(i-2,depth+1,r)
        search(d,0,D)
    print('287 no gaps <= 2 throughout a representation with at most',K,'terms, search nodes',examined)

def fifth(B):
    powers=[i**5 for i in range(B+1)]
    seen=set()
    for b in range(1,B+1):
        for a in range(b):
            s=powers[a]+powers[b]
            assert s not in seen, (a,b)
            seen.add(s)
    print('324 fifth powers, 0 <= a < b <=',B,'distinct sums',len(seen))

if __name__ == '__main__':
    strict_cover()
    prime_pairs(1_000_000)
    short_gaps(28)
    fifth(1000)
    intervals(512)
    harmonic(1_000_000)
    signed_obstruction(100_000)
    for n in [12,16,20,24,28,32,36,40]:
        distance(n)
    for n in [10,12,14,16,18,20,22]:
        relations(n)
