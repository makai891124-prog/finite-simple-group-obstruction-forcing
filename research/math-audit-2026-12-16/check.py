"""Icosahedral Gram certificate in Z[phi], rotation group and Abel tests."""
from collections import Counter
from fractions import Fraction as F
from itertools import combinations,permutations,product

# Each pair (a,b) represents a+b*phi, phi^2=phi+1.
def add(*xs):
    return sum(a for a,b in xs),sum(b for a,b in xs)
def mul(x,y):
    a,b=x
    c,d=y
    return a*c+b*d,a*d+b*c+b*d
def dot(x,y):
    return add(*(mul(a,b) for a,b in zip(x,y)))
def det(tri):
    u,v,w=[vertices[i] for i in tri]
    return add(*(mul(u[i],add(mul(v[(i+1)%3],w[(i+2)%3]),
               mul((-1,0),mul(v[(i+2)%3],w[(i+1)%3])))) for i in range(3)))
vertices=[]
for a,b in product((-1,1),repeat=2):
    v=[(0,0),(a,0),(0,b)]
    vertices.extend(v[i:]+v[:i] for i in range(3))
I=tuple(range(12))
G=[[dot(x,y) for y in vertices] for x in vertices]
for row in G:
    assert Counter(row)=={(2,1):1,(-2,-1):1,(0,1):5,(0,-1):5}

def profile(tri,i):
    return tuple(G[i][j] for j in tri)
base=(0,1,2)
assert det(base)!=(0,0)
rots=set()
for tri in permutations(I,3):
    if det(tri)!=det(base):
        continue
    idx={profile(tri,i):i for i in I}
    if not all(profile(base,i) in idx for i in I):
        continue
    g=tuple(idx[profile(base,i)] for i in I)
    assert tuple(g[i] for i in base)==tri
    assert all(G[g[i]][g[j]]==G[i][j] for i in I for j in I)
    rots.add(g)
def comp(g,h):
    return tuple(g[i] for i in h)
assert len(rots)==60 and {g[0] for g in rots}==set(I)
assert all(comp(g,h) in rots for g in rots for h in rots)
invol=[g for g in rots if g!=I and comp(g,g)==I]
K=list({frozenset((g,h,comp(g,h))) for g,h in combinations(invol,2) if comp(g,h)==comp(h,g)})
assert len(K)==5
image=set()
for g in rots:
    inv=tuple(g.index(i) for i in I)
    p=tuple(K.index(frozenset(comp(comp(g,h),inv) for h in k)) for k in K)
    assert sum(p[i]>p[j] for i,j in combinations(range(5),2))%2==0
    image.add(p)
assert len(image)==60
# 10 times squared overlap, 5 +/- sqrt(5)=4+2*phi or 6-2*phi.
overlap={(2,1):(10,0),(-2,-1):(0,0),(0,1):(4,2),(0,-1):(6,-2)}
def power(x,t):
    z=(1,0)
    for _ in range(t):
        z=mul(x,z)
    return z
def moment(t):
    a,b=add(*(power(overlap[x],t) for row in G for x in row))
    assert b==0
    return F(a,144*10**t)
assert all(moment(t)==F(1,t+1) for t in range(1,6))
assert moment(6)-F(1,7)==F(1,2100)
print("rotations, even permutations, F6, gap",len(rots),len(image),moment(6),moment(6)-F(1,7))

# Example lists have equal second moments. Check the exact Abel identity.
T,U=[3],[2,2,1]
def diff(f):
    return sum(map(f,T))-sum(map(f,U))
mu=[(1 if t==0 else 2)*diff(lambda d:max(d-t,0)) for t in range(3)]
assert mu==[-2,0,2]
for p in range(2,25):
    W=[2]+[(t+1)**p-2*t**p+(t-1)**p for t in (1,2)]
    assert 2*diff(lambda d:d**p)==sum(a*b for a,b in zip(W,mu))
    assert (diff(lambda d:d**p)>0)==(p>2)
print("mu",mu,"integer Abel checks 2..24")
