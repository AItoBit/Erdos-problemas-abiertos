from fractions import Fraction as F
from sympy import primerange
from decimal import Decimal as D,getcontext,ROUND_CEILING
getcontext().prec=60
getcontext().rounding=ROUND_CEILING
p=(3,5,7,11,13,17,19)
k=(1,1,2,4,6,8,10)
# Independent stop-loss by conditioning one variable, summing t >= ceil(k/y)-1
# using the truncated geometric first moment. No state-array truncation.
def stop(y,i):
    if i<0: return max(F(0), F(y-k[current]))
    if y>=k[current]:
        m=F(y)
        for j in range(begin,i+1):m *= 1+F(1,p[j]-1-k[j])
        return m-k[current]
    if i<begin:return F(0)
    T=(k[current]-1)//y
    a=1
    C=F(p[i]-1,p[i]-1-k[i])
    r=0
    for t in range(T):
        b=C/p[i]**(t+1)
        r += (a-b)*stop(y*(1+t),i-1)
        a=b
    m=y*(1+T+F(1,p[i]-1))
    for j in range(begin,i):m *= 1+F(1,p[j]-1-k[j])
    r += a*(m-k[current])
    return r
slope=F(1)
v=F(1,3)
for current in range(2,7):
    begin=0
    b=stop(1,current-1)/(p[current]-1-k[current])
    begin=2
    h1=stop(1,current-1)/(p[current]-1-k[current])
    h2=stop(2,current-1)/(p[current]-1-k[current])
    v+=b-(2*h1+h2)/9
    slope-=h2
print(v,float(v),float(slope))
assert v < F(993895,10**6) and slope>F(93,100)
# Compute V forward with directed decimal rounding throughout.
M=D(1)
for pi,ki in zip(p,k):
    t=D(pi-1)
    M*=1+(7+12/t+6/(t*t))/(t-ki)
print('M',M)
assert M<4900
loss=D(0)
for pi in primerange(601,1000001):
    t=D(int(pi)-1)
    loss+=2*M/(t**3)
    M*=1+(D(7)+12/t+6/(t*t))*3/(2*t)
loss+=M*18/10**12
print('Tail bound',loss,'total',loss+D(v.numerator)/v.denominator)
assert loss<D('0.005997')
