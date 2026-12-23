from math import sqrt,pi,acos,asin,atan,sin,cos
from scipy.integrate import quad
def fraction(a,b,natural):
    # a=p/M, b=overlap/M, M=(p+q)/2
    A=(1-a)**2; B=(1-b)**2
    c=b/(2-b) if natural else 1.
    def loss(theta):
        x=cos(theta/2)**2
        k=sqrt(1-A/x); w=sqrt(max(0,(x-B)/(x-A)))
        if not natural: return k*(1-2/pi*(1+w)*atan(sqrt(w)))
        if w==0:return k
        if w>=c*c:return 0
        R=c/sqrt(w); z=sqrt(max(0,(1-c*c*w)/(1-w*w)))
        return k*(1-2/pi*(w*acos(z)+asin(min(1,z/R))))
    t0=2*acos(min(1,sqrt((B-c**4*A)/(1-c**4)))) if natural else 0
    return quad(loss,t0,2*acos(1-b),epsabs=1e-12)[0]/(pi*a)
if __name__=='__main__':
    for b in [.1,.2,.25,.5,.75,.8,.875,.95]:
        print(b,*[round(fraction(1,b,n),9) for n in (False,True)])
