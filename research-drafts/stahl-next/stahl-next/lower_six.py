from math import comb as C
def prices(m):
    K=3*C(m+3,3)+C(m+3,2)
    def D(a,b):return C(m-a,4)+b*C(m-a,3)
    M=max(D(0,5)-D(a,a)-D(b,b)+D(a+b-x,a+b+y-5)+m+2
          for a in range(6) for b in range(6) for x in range(min(a,b)+1)
          for y in range(6-max(a,b)) if 1<=x+y<=4 and a+b+y>=5)
    M=max(M,K,5*C(m,3))
    H=max(sum(C(6,i)*C(m-1,4-i)-C(1+a,i)*C(m-1-a,4-i) for i in range(3))+1 for a in range(6))
    U=C(m+5,4)-2*C(m,4)+C(m-1,4)+m+2
    O=max(H,U,M)
    T=C(m,5)+12*C(m,4)+45*C(m,3)
    return O,M,U,T
if __name__=='__main__':
    for m in range(10,21):
        O,M,U,T=prices(m)
        gap=T-(m-11)*O-9*M
        assert m==10 or gap>0
        assert (m-10)*(m+2)<600
        print(m,O,M,U,gap)
