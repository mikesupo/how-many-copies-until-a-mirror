"""Waiting times, v1.0. Python 3.10+ standard library.
Run python -I Threshold.py with assertions enabled.
"""
from math import lcm
from collections import Counter
from functools import lru_cache
from itertools import product

def valid(B,z,t,W):
    target=Counter(B+(z,)*t)
    assert Counter(W[::2])==Counter(W[1::2])==target
    r=0
    for j,x in enumerate(W,1):
        r=x-r
        assert (r>0 if j<len(W) else r==0)

def decide(L,row):
    # Full inventory recursion. The second row moves first after each
    # interlacing step. With row=False only the doubled inventory is used.
    @lru_cache(None)
    def dfs(A,B,r):
        if not A: return not B and not r
        for j,x in enumerate(A):
            if j and x==A[j-1]: continue
            if x<=r:
                if x==r and len(A)==1 and not B: return True
                continue
            C=A[:j]+A[j+1:]
            if (dfs(B,C,x-r) if row else dfs(C,(),x-r)): return True
        return False
    S=tuple(sorted(L))
    result=dfs(S,S,0) if row else dfs(tuple(sorted(S+S)),(),0)
    dfs.cache_clear()
    return result

def one(L):
    # Finite one-copy test, including the last positive state.
    @lru_cache(None)
    def visit(A,r):
        if not A: return True
        return any(visit(A[:i]+A[i+1:],x-r)
                   for i,x in enumerate(A) if x>r and (not i or A[i-1]!=x))
    v=visit(tuple(sorted(L)),0)
    visit.cache_clear()
    return v

def event(L,kind):
    return one(L) if kind=='M' else decide(L,kind=='I')

def first(B,z,kind):
    # The old slot bound for F and I, and n-1 for M.
    top=(len(B)-1 if kind=='M' else max(0,len(B)-2*B.count(z)))
    if not event(B+(z,)*top,kind): return None
    lo=0
    while lo<top:
        mid=(lo+top)//2
        if event(B+(z,)*mid,kind): top=mid
        else: lo=mid+1
    return lo

def seed_sweep(L,row):
    # Independent layer sweep. Record unused counts and current state.
    v=sorted(set(L))
    counts=tuple(L.count(x) for x in v)
    active={(counts,counts,0)} if row else {(tuple(2*c for c in counts),(),0)}
    for j in range(2*len(L)):
        nxt=set()
        for A,B,r in active:
            for i,x in enumerate(v):
                if not A[i]: continue
                y=x-r
                if not (y==0 if j==2*len(L)-1 else y>0): continue
                C=A[:i]+(A[i]-1,)+A[i+1:]
                nxt.add((B,C,y) if row else (C,(),y))
        active=nxt
    return bool(active)


def independent_one(L):
    # Reachability by length in one copy, without using the sorted tail.
    layer={(tuple(sorted(L)),0)}
    for _ in L:
        layer={(A[:i]+A[i+1:],x-r) for A,r in layer
               for i,x in enumerate(A) if x>r and (not i or x!=A[i-1])}
    return bool(layer)

def triple(B,z):
    return tuple(first(B,z,q) for q in 'FIM')

def checkseed(B,z,T,w,expected):
    for t in range(T+2):
        L=B+(z,)*t
        got=(seed_sweep(L,False),seed_sweep(L,True),independent_one(L))
        assert got==tuple(event(L,q) for q in 'FIM')
        assert got==tuple(v is not None and v<=t for v in expected)
    assert triple(B,z)==expected
    assert Counter(w)==Counter((B+(z,)*T)*2)
    if expected[1]==T: valid(B,z,T,w)
    r=0
    rs=[]
    for i,x in enumerate(w):
        r=x-r
        rs.append(r)
        assert (r==0 if i+1==len(w) else r>0)
    print("Seed",B,z,expected,"PASS",rs,flush=True)

def lift(B,z,costs):
    D=lcm(*(v-1 for v in costs))
    H=z+2*max(B)+1
    Z=z+D*H
    Y=tuple(z+(D+D//(v-1))*H for v in costs)
    A=B+tuple(y for y,v in zip(Y,costs) for _ in range(v-1))
    return A,Z,Y

def expand(B,z,w,costs,row):
    A,Z,Y=lift(B,z,costs)
    out=[]
    used=[0,0]
    for j,x in enumerate(w):
        if x!=z:
            out.append(x)
            continue
        side=j%2 if row else 0
        l=used[side]%len(costs)
        used[side]+=1
        out.extend((Z,Y[l])*(costs[l]-1)+(Z,))
    r=0
    for i,x in enumerate(out):
        r=x-r
        assert (r==0 if i+1==len(out) else r>0)
    assert Counter(out)==Counter((A+(Z,)*sum(costs))*2)
    if row: valid(A,Z,sum(costs),tuple(out))
    return A,Z

def check_lifts(B,z,w,T,row):
    tests=0
    for t in range(2*T,51):
        k,r=divmod(t,T)
        costs=(k,)*(T-r)+(k+1,)*r
        A,Z=expand(B,z,w,costs,row)
        assert len(A)==(t+3 if row else t+4)
        if t<=2*T+2:
            assert not decide(A+(Z,)*(t-1),False)
            if row:
                assert not one(A+(Z,)*(len(A)-1))
            else:
                assert not decide(A+(Z,)*len(A),True)
        tests+=1
    print("Lifts",T,tests,"words. First three with direct exclusions PASS",flush=True)

def check_mixed():
    # The formula Kv below cutoff cannot simply be replaced by a lowest cost.
    B=(2,2)
    A,Z,Y=lift(B,3,(3,3,7))
    assert (A,Z,Y)==(B+(75,)*4+(59,)*6,51,(75,75,59))
    w=(2,59,75,59,75,59,75,51,2,59,59,59,75)
    assert Counter(w)==Counter(A+(Z,))
    r=0
    for x in w:
        r=x-r
        assert r>0
    assert triple(B,3)==(1,1,1)
    assert triple(A,Z)==(1,1,1)
    print("Below cutoff, mixed costs PASS",flush=True)

def mirror(L,w):
    assert Counter(w)==Counter(L)
    states=[]
    r=0
    for x in w:
        r=x-r
        assert r>0
        states.append(r)
    valid(L,max(L),0,w+w[::-1])
    return states

def check_revisions():
    w=(20,27,20,17,20,34,20,3,3,41)
    s=mirror((3,3,17,27,34,41)+(20,)*4,w)
    assert s==[20,7,13,4,16,18,2,1,2,39]
    B=(2,2)
    A,Z,Y=lift(B,3,(2,2,4))
    assert (Z,Y)==(27,(51,51,35))
    assert mirror(A,(2,35,51,35,51,35,2))==[2,33,18,17,34,1,1]
    assert triple(A,Z)==(0,0,0)
    print("Additional mirror witnesses PASS",flush=True)

def below_tests():
    from itertools import combinations_with_replacement
    total=checks=0
    # Small mixed lifts tested by direct free exclusion and mirror success
    # where the three old times are equal.
    for v in range(4):
        z=2*v+1 if v else 3
        B=(2,2)+(z+2,)*max(v-1,0)+((3,) if v==0 else ())
        assert triple(B,z)==(v,v,v)
        for costs in combinations_with_replacement((2,3,4),v+1):
            A,Z,Y=lift(B,z,costs)
            t=sum(costs)-max(costs)
            if t: assert not decide(A+(Z,)*(t-1),False)
            assert one(A+(Z,)*t)
            total+=1
    # A mixed example with an original copy of z and a duplicated type.
    B,z=(2,2,7,9,9),7
    assert triple(B,z)==(2,2,2)
    for costs in ((2,3,2),(3,2,4),(2,4,4)):
        A,Z,Y=lift(B,z,costs)
        t=sum(costs)-max(costs)
        assert not decide(A+(Z,)*(t-1),False) and one(A+(Z,)*t)
        total+=1
    print("One below cutoff",total,"lifts PASS",flush=True)
    # Unequal old times from Claude's example. The first slot uses
    # the one-below result, other slots use it or Theorem 5.
    for B,z,old,new in (
        ((2,2,14,16,18,35,47),28,(1,2,2),(2,5,5)),
        ((2,2,9,9,14,14,19,24),7,(1,1,2),(2,2,5))):
        A,Z,_=lift(B,z,(2,3))
        for L,x,times in ((B,z,old),(A,Z,new)):
            for kind,t in zip("FIM",times):
                assert not event(L+(x,)*(t-1),kind)
                assert event(L+(x,)*t,kind)
        print("Unequal first times",old,new,"PASS",flush=True)
    for v in range(1,41):
        B=(2,2)+(2*v+3,)*(v-1)
        z=2*v+1
        for spare in (0,1,3):
            costs=(v+1,)*(v+1)+((v+1)**2,)+(2,)*spare
            base,Z,Y=lift(B,z,costs)
            C,A=Y[0],Y[v+1]
            block=(A,C)*(v+1)+(A,)
            w=(2,)+(block+(z+2,))*(v-1)+block+(2,)+tuple(sorted(Y[v+2:]))
            assert Z not in w
            mirror(base,w)
            checks+=1
    print("Zero-addition construction",checks,"mirrors and doubled words PASS",flush=True)

def grid():
    # Reuse Claude's 204 test inputs with the recursive decider.
    from itertools import combinations_with_replacement as comb
    cases=[((d,)*m+xs,z)
           for d,m in product((2,3),repeat=2)
           for n in range(5-m) for xs in comb(range(d+1,d+5),n)
           for z in range(d+1,d+6)]
    cases.extend([((2,2,7),5),((2,2,5,5),5),((3,3,7,7,7),7),((2,3),4)])
    assert len(cases)==204
    counts=Counter()
    for B,z in cases:
        old=triple(B,z)
        for K in [(2,3),(2,4),(3,4),(2,2,3),(2,2,4)]:
            T=len(K)
            if T==3 and len(B)>3: continue
            A,Z,_=lift(B,z,K)
            for v,t in zip(old,triple(A,Z)):
                counts['total']+=1
                if v is None or v>T:
                    assert t is None
                    counts['above']+=1
                    continue
                if len(set(K))==2:
                    assert predicted(min(K),max(K),K.count(min(K)),K.count(max(K)),v)==t
                low=max(0,sum(K)-(T-v)*max(K))
                high=sum(sorted(K)[:v])
                assert low<=t<=high, (B,z,v,t,K)
                if v==T: counts['at']+=1
                if v==T-1:
                    assert low==t==high
                    counts['one_below']+=1
                if v==1 and t==0: counts['one_to_zero']+=1
    assert (counts['total'],counts['at'],counts['above'],counts['one_to_zero'])==(2208,9,525,66)
    print("Bounds on Claude grid PASS",dict(counts),flush=True)

# Extra checks of the new two-cost claim (outside the paper).
from math import gcd

def allocation(K,L,R,S,v):
    # Return one j per marked z. Negative j=-g uses the usual L block.
    g=gcd(K-1,L-1)
    h=(L-K)//g
    if v>=R: return [0]*R+[-g]*(v-R)
    if not v: return []
    nearest=(2*K+h-1)//(2*h) # nearest integer to K/h, ties down
    J=min(v*nearest,g*min(S,R-v))
    q,r=divmod(J,v)
    return [q]*(v-r)+[q+1]*r

def predicted(K,L,R,S,v):
    h=(L-K)//gcd(K-1,L-1)
    return sum(abs(K-h*j) for j in allocation(K,L,R,S,v))

def relax(K,L,R,S,v,c):
    # Independent lower check. Enumerate all allowed signed j, including
    # negative values, paying absolute inventory counts. For exactly cv
    # odd runs, store the least Z cost per pair of remaining inventories.
    g=gcd(K-1,L-1)
    h=(L-K)//g
    table={(R*g*c,S*g*c):0}
    for _ in range(v*c):
        stage={}
        for (x,y),cost in table.items():
            for j in range(max(-y,-g-x),min(y,x-g)+1):
                key=x-abs(g+j),y-abs(j)
                value=cost+abs(K-h*j)
                stage[key]=min(value,stage.get(key,value))
        table=stage
    return min(table.values())

def build_block(K,L,j,z,H,D):
    g=gcd(K-1,L-1)
    a,b=(K-1)//g,(L-1)//g
    h=b-a
    assert D%(g*a*b)==0
    delta=H*(D//(g*a*b))
    Z=z+D*H
    C=Z+b*delta
    A=Z+a*delta
    u=K-h*j
    if j==-g:
        w=(Z,A)*(L-1)+(Z,)
    elif j==0:
        w=(Z,C)*(K-1)+(Z,)
    elif u>=0:
        w=(Z,C)*u+(A,C)*(b*j-1)+(A,)
    else:
        # Take a downward step whenever it leaves positive height.
        pos,neg=a*(g+j),-u
        W=g*a*b+a
        y=0
        cells=[]
        while pos+neg:
            if neg and y>a:
                neg-=1
                cells.extend([A,Z])
                y-=a
            else:
                assert pos>0
                pos-=1
                cells.extend([A,C])
                y+=h
            assert 0<y<=W
            if pos+neg: assert y<W
        assert y==W
        w=tuple(cells)+(A,)
    assert len(w)%2==1
    assert w.count(A)==b*abs(j) and w.count(C)==a*abs(g+j)
    assert w.count(Z)==abs(u)
    for start in (0,1,z-1,z):
        r=start
        for i,x in enumerate(w):
            r=x-r
            if i+1<len(w): assert r>0
        assert r==z-start
    return w

def check_two():
    # First decide actual words and exclusions, separately from the formula.
    values=[]
    n=0
    for v in (1,2,3):
        z=2*v+1
        B=(2,2)+(z+2,)*(v-1)
        assert triple(B,z)==(v,v,v)
        tests=[(2,L,v+1,1) for L in range(3,13 if v==1 else 8)]
        if v<=2:
            tests.extend([(3,5,v+1,1),(3,7,v+1,1),(2,4,v+1,2),
                          (3,4,v+1,1),(2,3,1,2),(3,5,1,2)])
        for K,L,R,S in tests:
            A,Z,_=lift(B,z,(K,)*R+(L,)*S)
            t=predicted(K,L,R,S,v)
            assert one(A+(Z,)*t)
            if t: assert not decide(A+(Z,)*(t-1),False)
            if v==1 and K==2 and R==2 and S==1: values.append(t)
            n+=1
    print("Direct tests",n,"lifts. (2,2,L), L=3..12, v=1:",values,flush=True)
    assert values==[1,0,1]+[2]*7
    A,Z,Y=lift((2,2),3,(2,2,6))
    assert (Z,Y)==(43,(83,83,51))
    w=(2,43,83,43,2,51,51,51,51,51,83)
    assert mirror(A+(Z,Z),w)==[2,41,42,1,1,50,1,50,1,50,33]
    # A base where f=1 and i=q=2. Decide the three new coordinates
    # at the predicted threshold and one earlier (when positive).
    B,z=(2,2,14,16,18,35,47),28
    for L in (3,4,5,6):
        A,Z,_=lift(B,z,(2,2,L))
        new=tuple(predicted(2,L,2,1,v) for v in (1,2,2))
        for kind,t in zip("FIM",new):
            if t: assert not event(A+(Z,)*(t-1),kind)
            assert event(A+(Z,)*t,kind)
        print("Unequal test (2,2,L)",L,new,flush=True)
    # Signed allocations on a finite grid. No positivity shortcuts in
    # the block calculation. Every block is run at both endpoint inputs.
    checked=0
    seen=set()
    for K in range(2,9):
        for L in range(K+1,16):
            g=gcd(K-1,L-1)
            for R,S in product(range(1,5),range(1,4)):
                for v in range(1,R+S+1):
                    t=predicted(K,L,R,S,v)
                    for c in (1,2):
                        assert relax(K,L,R,S,v,c)==c*t,(K,L,R,S,v,c)
                        checked+=1
                    js=allocation(K,L,R,S,v)
                    assert sum(abs(j) for j in js)<=S*g
                    assert sum(abs(g+j) for j in js)<=R*g
                    for j in set(js):
                        if (K,L,j) in seen: continue
                        seen.add((K,L,j))
                        D=lcm(K-1,L-1)
                        for scale in (1,3): build_block(K,L,j,7,31,D*scale)
    print("Signed optima",checked,"distinct block types",len(seen),"PASS",flush=True)

def check_endpoints():
    # K, L, R, S in this code denote k1, k2, r1, r2 in Theorem 7.
    full=zero=cases=0
    for K in range(2,12):
        for L in range(K+1,40):
            g=gcd(K-1,L-1)
            h=(L-K)//g
            for R,S in product(range(2,6),range(1,4)):
                for v in range(1,R):
                    N=g*min(S,R-v)
                    t=predicted(K,L,R,S,v)
                    # Independently minimize over all nonnegative j with
                    # sum at most N by a budget-indexed recurrence.
                    layer=[0]*(N+1)
                    for _ in range(v):
                        layer=[min(abs(K-h*j)+layer[b-j] for j in range(b+1))
                               for b in range(N+1)]
                    assert layer[N]==t,(K,L,R,S,v,t,layer[N])
                    assert (t==K*v)==(h>=2*K)
                    assert (t==0)==(K%h==0 and v*(K//h)<=N)
                    zero+=int(t==0)
                    full+=int(t==K*v)
                    cases+=1
    print("Endpoint tests PASS",cases,"zero",zero,"full",full,flush=True)

def main():
    if not __debug__: raise RuntimeError("Assertions required")
    X=(3,3,17,27,34,41)
    Xw=(27,41,20,17,20,27,20,3,3,3,3,34,41,20,17,20,34,20)
    U=(2,2,9,13,18,25)
    Uw=(11,18,11,9,11,9,11,25,18,2,2,2,2,13,25,13)
    checkseed(X,20,3,Xw,(3,3,4))
    checkseed(U,11,2,Uw,(2,None,None))
    check_mixed()
    check_revisions()
    below_tests()
    check_two()
    check_endpoints()
    grid()
    check_lifts(X,20,Xw,3,True)
    check_lifts(U,11,Uw,2,False)

if __name__=="__main__":
    main()
