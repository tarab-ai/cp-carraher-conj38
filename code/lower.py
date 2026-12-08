# Independent check of the Conjecture 38 lower bound (rotations).
from fractions import Fraction as Fr
def conj(k):
    r=k%7
    return {0:Fr(3*k+14,7*k+42),1:Fr(3,7),2:Fr(3*k+15,7*k+42),3:Fr(6*k+10,14*k+35),
            4:Fr(3*k+16,7*k+42),5:Fr(3*k+13,7*k+42),6:Fr(3*k+17,7*k+42)}[r]
def rot_ok(a,M,C,D):
    return all(C <= (a*d)%M <= M-C for d in D)
def table(k):
    r=k%7
    if r==1: return (3,7,3)
    if r==3: return (6*k+17,14*k+35,6*k+10)
    s={0:14,2:15,4:16,5:13,6:17}[r]; C=3*k+s; return (C,7*k+42,C)
bad_table=[];bad_short=[];bad_density=[]
for k in range(6,20001):
    D=(1,k,k+5); a,M,C=table(k)
    if Fr(C,M)!=conj(k): bad_density.append(k)
    if not rot_ok(a,M,C,D): bad_table.append(k)
    # short form: k!=3 mod 7: modulus w=k+6, multiplier=threshold p=floor(3w/7); k==3: w'=2k+5, mult (6j+5), thr 6j+4
    if k%7==3:
        j=(k-3)//7; w=14*j+11; b=6*j+5; p=6*j+4
    else:
        w=k+6; p=3*w//7; b=p
    if Fr(p,w)!=conj(k) or not rot_ok(b,w,p,D): bad_short.append(k)
    # lemma condition w>=5t for k!=3
    if k%7!=3:
        t=3*w-7*p
        assert (w>=5*t)==rot_ok(b,w,p,D),(k,t,w)
print("density mismatch",bad_density[:10])
print("table rotation fails at",bad_table)
print("short-form rotation fails at",bad_short)
# direct D-freeness and density of the set for some k
def check_set(k):
    a,M,C=table(k); D=(1,k,k+5)
    S=[n for n in range(3*M) if (a*n)%M<C]
    Ss=set(S)
    assert all(not(n+d in Ss) for n in S for d in D if n+d<3*M)
    return Fr(len([n for n in S if n<M]),M)==conj(k)
print("direct checks", all(check_set(k) for k in list(range(13,200))+[999,1000,1001,1002,1003,1004,1005] if k not in (7,12)))
# gcd for class 3
from math import gcd
print("class3 coprime", all(gcd(6*j+5,14*j+11)==1 for j in range(0,100000)))
