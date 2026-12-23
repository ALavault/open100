"""Exact rational-function verification of the extremum multiplier."""
from sympy import symbols, cancel

p,d,y,t = symbols('p d y t')
lam = p*(p+d+1)
# At F'=0, U[j] = F^(j)/F.
U = [1,0]
for j in range(5):
    U.append(cancel((((d+2+2*j)*y-(d+1+j))*U[j+1]
                     -(p-j)*(p+d+1+j)*U[j])/(y*(1-y))))
C = p*(p-1)*(p+d+1)*(p+d+2)*(p+d+3)*(p+d+4)
value = C+(1-y)*y**3*((1-y)**2*U[6]-8*(1-y)*U[5]+12*U[4])
Q = cancel(y**2*value/lam)
A = (d+2)*(d+3)*(d+4)*(d+5)
B = 3*(d+3)*(d+4)*(lam-d-2)
E = (p-1)*(d+p+2)*(d**2+d*p+7*d+6*p+12)
if cancel((1+t)**2*Q.subs(y,t/(1+t)) - (-A+B*t+E*t**2)) != 0:
    raise ArithmeticError("critical point identity")
print("PASS critical point identity in Q(p,d,t)")
