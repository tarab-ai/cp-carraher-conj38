# Brute-force f(L) for D={1,k,k+5}: exact DP over positions, state = chosen positions among last k+5.
import sys
def f(L,k):
    W=k+5; mask=(1<<W)-1
    dp={0:0}
    for x in range(L):
        nd={}
        for s,v in dp.items():
            # s bit j  <-> position x-1-j chosen
            t=(s<<1)&mask
            if nd.get(t,-1)<v: nd[t]=v
            if not (s&1) and not (s>>(k-1))&1 and not (s>>(k+4))&1:
                t2=t|1
                if nd.get(t2,-1)<v+1: nd[t2]=v+1
        dp=nd
    return max(dp.values())
hi=int(sys.argv[1])
for k in range(6,hi+1):
    w=k+6
    print(k,k%7,"f(2w)=",f(2*w,k),"f(2k+5)=",f(2*k+5,k),flush=True)
