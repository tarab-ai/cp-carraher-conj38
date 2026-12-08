# Own index-model encoding for Conjecture 38, class k = 5 (mod 7): is every first return
# within N elements at C/P = (3k+13)/(7k+42)?  INFEASIBLE at N => mu({1,k,k+5}) <= C/P (first-return lemma).
import sys, time
from fractions import Fraction as Fr
from ortools.sat.python import cp_model
def run(k,N):
    c=Fr(3*k+13,7*k+42); C,P=c.numerator,c.denominator; D=[1,k,k+5]
    m=cp_model.CpModel()
    ub=[0]+[(P*n-1)//C for n in range(1,N+1)]
    x=[m.NewIntVar(0,0,'x0')]+[m.NewIntVar(2*n,ub[n],f'x{n}') for n in range(1,N+1)]
    for n in range(1,N+1): m.Add(x[n]>=x[n-1]+2)
    for i in range(N+1):
        for j in range(i+1,N+1):
            for d in D:
                if 2*(j-i)<=d<=ub[j]: m.Add(x[j]-x[i]!=d)
    s=cp_model.CpSolver(); s.parameters.num_workers=4; s.parameters.max_time_in_seconds=600
    r=s.Solve(m); return s.StatusName(r)
for k in map(int,sys.argv[1:]):
    t=time.time(); res=None
    for N in (20,40,60,80,120,160,240,320):
        st=run(k,N)
        if st=='INFEASIBLE': res=('CERT',N); break
        if st not in ('OPTIMAL','FEASIBLE'): res=(st,N); break
    print(k,res,round(time.time()-t,1),'s',flush=True)
