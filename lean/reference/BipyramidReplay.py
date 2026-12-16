"""Independent direct determinant-derivative ranks with rational point coordinates."""
from fractions import Fraction as F
from itertools import combinations,product
import sys
if not __debug__:raise SystemExit("keep assertions")
# Coordinates in d+1 variables, with constraint sum of first d velocity
# coordinates = 0. Last-coordinate metric is rational.
P=1009
def row_factory(d,metric_top,h1,h2):
    p=[tuple(F(int(j==i))-F(1,d) for j in range(d))+(F(0),) for i in range(d)]
    p.extend([(F(0),)*d+(F(h1),),(F(0),)*d+(F(-h2),)])
    metric=(F(1),)*d+(F(metric_top),)
    def dot(a,b):return sum(x*y*w for x,y,w in zip(a,b,metric))
    def rational_mod(z):return z.numerator*pow(z.denominator,-1,P)%P
    def row(face):
        o,*xs=face
        T=[tuple(x-y for x,y in zip(p[i],p[o])) for i in xs]
        k=len(T)
        Q=[[rational_mod(dot(x,y)) for y in T]+[int(i==j) for j in range(k)] for i,x in enumerate(T)]
        for i in range(k):
            j=next(j for j in range(i,k) if Q[j][i]!=0)
            Q[i],Q[j]=Q[j],Q[i]
            m=pow(Q[i][i],-1,P);Q[i]=[m*u%P for u in Q[i]]
            for j in range(k):
                if j!=i:
                    m=Q[j][i]; Q[j]=[(a-m*b)%P for a,b in zip(Q[j],Q[i])]
        D=[[rational_mod(t[j]-t[d-1]) for j in range(d-1)]+[rational_mod(t[d]*metric[-1])] for t in T]
        A=[0]*(d*(d+2))
        for i,x in enumerate(xs):
            for j in range(d):
                A[x*d+j]=sum(Q[i][k+r]*D[r][j] for r in range(k))%P
        for j in range(d):
            A[o*d+j]=-sum(A[x*d+j] for x in xs)%P
        return A
    return row
def rank(rows):
    U={}
    for line in rows:
        for j,x in enumerate(line):
            if not x:continue
            if j not in U:
                w=pow(x,-1,P);U[j]=[v*w%P for v in line[j:]];break
            for i,v in enumerate(U[j],j):line[i]=(line[i]-x*v)%P
    return len(U)
for d in range(4,11):
    faces=[t for t in combinations(range(d+2),d-1) if not (d in t and d+1 in t)]
    goal=d*(d+2)-d*(d+1)//2
    ranks=[]
    for m,n in [(1,1),(1,2),(2,2)]:
        jac=row_factory(d,F(1,d),m,n)
        value=rank(jac(t) for t in faces)
        assert value==goal-(d*(d-3)//2 if m==n==1 else 0)
        ranks.append(value)
    print('dim',d,'ridge count',len(faces),'ranks',ranks)
# Explicit tuning variations on a 4-cycle are a nonzero legal strain.
X=[[0]*4 for _ in range(4)]
for a,b,c in ((0,1,1),(1,2,-1),(2,3,1),(3,0,-1)):X[a][b]=X[b][a]=c
assert all(sum(row)==0 for row in X)
v=[tuple(F(-x,4) for x in row) for row in X]
assert all(2*((v[i][i]-v[j][i])-(v[i][j]-v[j][j]))==X[i][j]
           for i,j in combinations(range(4),2))
print("Explicit four-cycle flex verified.")
