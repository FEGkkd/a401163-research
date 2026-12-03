"""Outward rational bounds for limiting integrals. Does not enumerate any endpoint."""
from math import factorial

M = 12800
scale = 10**14
eta = 19*M//200
y = 9*M//25
assert 200*eta == 19*M and 25*y == 9*M

def ceildiv(n, d):
    return -((-n)//d)

# F_j(s)=s D_j(s) on the exponent scale, where D_j is the unordered
# j-prime simplex density. F_1=1 above eta. All F_j are increasing.
fl = [0]*eta+[scale]*(M-eta+1)
fu = fl.copy()
g_lo = g_hi = j_lo = j_hi = 0
for j in range(1, M//eta+1):
    if j == 1:
        mark_lo = mark_hi = 0
    else:
        end = min(y, M-(j-1)*eta)
        mark_lo = mark_hi = 0
        for a in range(eta, end):
            # Integrand (y-t) F_{j-1}(1-t)/(t(1-t)) decreases for t<=.36.
            b = a+1
            mark_lo += ((y-b)*fl[M-b])//(b*(M-b))
            mark_hi += ceildiv((y-a)*fu[M-a], a*(M-a))
        nl, nu = [0]*(M+1), [0]*(M+1)
        for a in range((j-1)*eta, M-eta):
            k = a+1+eta
            nl[k] = nl[k-1] + fl[a]//(a+1)
            nu[k] = nu[k-1] + ceildiv(fu[a+1], a)
        fl, fu = nl, nu
    # 5 is the sum of the two local arithmetic densities, 4y-1=11/25.
    lo = 5*(fl[M] - ceildiv(25*mark_hi,11))
    hi = 5*(fu[M] - (25*mark_lo)//11)
    g_lo += lo
    g_hi += hi
    if j%3 == 1:
        j_lo += lo
        j_hi += hi
    else:
        j_lo += (-hi)//2
        j_hi += ceildiv(-lo,2)
    print(j, lo, hi)
print("G / scale:",g_lo,g_hi)
print("J / scale:",j_lo,j_hi)
print("scale:",scale)
assert 15*scale < g_lo <= g_hi < 16*scale
assert -12*scale//10 < j_lo <= j_hi < -scale
# For the original marked five-prime loss use the ordered four-factor simplex.
# Sum x_i <= .79, each x_i>.17. AM-GM upper bound .1975 for their mean.
from fractions import Fraction as F
surplus=F(11,100)
low=F(5,factorial(4)**2)*(surplus/F(79,400))**4
high=F(5,factorial(4)**2)*(surplus/F(17,100))**4
assert F(83,100000)<low<high<F(153,100000)
print("flat marked five rational bounds:", low, high)
