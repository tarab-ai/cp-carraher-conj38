# shortest odd closed walk in Cay(Z,{±1,±k,±(k+5)}): min odd |a|+|b|+|c| with a+b*k+c*(k+5)=0
def girth_odd(k):
    best=None
    for L in range(1,8,2):
        for b in range(-L,L+1):
            for c in range(-L+abs(b),L-abs(b)+1):
                a=-(b*k+c*(k+5))
                if abs(a)+abs(b)+abs(c)==L: return L,(a,b,c)
    return None
res={k:girth_odd(k) for k in range(6,2001)}
print({k:v for k,v in res.items() if v[0]!=7})
