# Independent exact computation of f(L) = max size of a {1,k,k+5}-free subset of
# L consecutive integers, for L = 2w = 2k+12 and L = 2k+5, by a column transfer
# whose bulk matrix does not depend on k.  n = k+5; cell (r,i) = integer r*n+i.
import numpy as np, itertools, sys
NEG=-10**9
COLS=[0,1,2]            # column value: bit0 = row 0 cell, bit1 = row 1 cell (3 forbidden: vertical diff n)
pc=[0,1,1]
S5=list(itertools.product(COLS,repeat=5))   # state = last five columns, oldest first
idx={s:i for i,s in enumerate(S5)}
NS=len(S5)
def step_ok(s,c):
    # new column c after state s=(c_{i-5},...,c_{i-1})
    if s[-1]&c: return False            # horizontal, both rows
    if (c&1) and (s[0]&2): return False # diagonal (0,i)-(1,i-5), difference n-5=k
    return True
T=np.full((NS,NS),NEG,dtype=np.int64)
for s in S5:
    for c in COLS:
        if step_ok(s,c):
            T[idx[s],idx[s[1:]+(c,)]]=pc[c]
def mp(A,B):
    # max-plus product
    out=np.full((A.shape[0],B.shape[1]),NEG,dtype=np.int64)
    for j in range(A.shape[1]):
        col=A[:,j][:,None]+B[j][None,:]
        np.maximum(out,col,out=out)
    out[out<NEG//2]=NEG
    return out
# powers
P=[np.full((NS,NS),NEG,dtype=np.int64)]
np.fill_diagonal(P[0],0)
MAXM=int(sys.argv[1]) if len(sys.argv)>1 else 80
for m in range(MAXM):
    P.append(mp(P[-1],T))
m0=None
for m in range(MAXM-7+1):
    A=P[m]; B=P[m+7]
    if np.array_equal(A<=NEG//2, B<=NEG//2) and np.all((B-A)[A>NEG//2]==6):
        m0=m;break
print("T is",NS,"x",NS,"; T^(m+7) = T^m + 6 first holds at m0 =",m0)
# start configurations: columns 0..6 (+ row-2 cells for the 2w window)
def start_ok(cs,r2,with_row2):
    for i in range(6):
        if cs[i]&cs[i+1]: return False
    for i in (5,6):
        if (cs[i]&1) and (cs[i-5]&2): return False
    if with_row2:
        a,b=r2&1,(r2>>1)&1
        if a and b: return False                 # (2,0)-(2,1)
        if a and (cs[0]&2): return False         # vertical (1,0)-(2,0)
        if b and (cs[1]&2): return False         # vertical (1,1)-(2,1)
        if a and (cs[5]&2): return False         # diagonal (1,5)-(2,0)
        if b and (cs[6]&2): return False         # diagonal (1,6)-(2,1)
    return True
def f_2w(n):
    # window [0,2n+2): two full rows of n columns + cells (2,0),(2,1). needs n>=12
    M=P[n-7]
    best=NEG
    for cs in itertools.product(COLS,repeat=7):
        for r2 in range(4):
            if not start_ok(cs,r2,True): continue
            g=sum(pc[c] for c in cs)+bin(r2).count('1')
            row=M[idx[cs[2:]]]
            for e in S5:
                v=row[idx[e]]
                if v<=NEG//2: continue
                # chords (r,i)-(r,i+n-5), i<5, both rows; e[i] is column n-5+i
                if any(cs[i]&e[i] for i in range(5)): continue
                if (e[4]&1) and (cs[0]&2): continue      # wrap (0,n-1)-(1,0)
                if (e[4]&2) and (r2&1): continue         # wrap (1,n-1)-(2,0)
                best=max(best,g+v)
    return best
def f_2k5(n):
    # window [0,2n-5): row 0 has n columns, row 1 has columns 0..n-6. needs n>=12
    M=P[n-12]
    best=NEG
    tails=[t for t in itertools.product((0,1),repeat=5) if not any(t[i]&t[i+1] for i in range(4))]
    for cs in itertools.product(COLS,repeat=7):
        if not start_ok(cs,0,False): continue
        g=sum(pc[c] for c in cs)
        row=M[idx[cs[2:]]]
        for e in S5:            # columns n-10..n-6 (two rows)
            v=row[idx[e]]
            if v<=NEG//2: continue
            for t in tails:     # row-0 cells at columns n-5..n-1
                if t[0] and (e[4]&1): continue                 # horizontal (0,n-6)-(0,n-5)
                if any(t[j] and (e[j]&2) for j in range(5)): continue   # diagonal (0,n-5+j)-(1,n-10+j)
                if any(t[i] and (cs[i]&1) for i in range(5)): continue  # chord (0,i)-(0,n-5+i)
                if t[4] and (cs[0]&2): continue                # wrap (0,n-1)-(1,0)
                best=max(best,g+v+sum(t))
    return best
if __name__=="__main__":
    hi=7+m0+7+7
    out=[]
    for k in range(7,hi+1):
        n=k+5;w=k+6
        a=f_2w(n); b=f_2k5(n)
        out.append((k,a,b))
        print(k,k%7,"f(2w)=",a,"2*floor(3w/7)=",2*(3*w//7)," f(2k+5)=",b,"floor(3(2k+5)/7)=",(3*(2*k+5))//7,flush=True)
