"""Integer prices for the last one- and two-mark tests at 17 and 18."""
from math import comb
from verify_pair_prices import leaves, profiles


def floor(m, p):
    return min(p*k+100*i for k,i in profiles(m))


def costs(n):
    return [13*n-69, 9*n-52, 4*(n-3)-9, n-4, 1]


def single(n, p, f, c):
    b = n-6
    bills = [[100*(leaves(n,t)+extra-leaves(n-1,a))+p*a-f*(t-a)
              for a in range(max(0,t-1),t+1)] for t,extra in enumerate(costs(n))]
    caps = list(map(max,bills))
    rebate = [f*d-100*comb(d,3) for d in range(b+1)]
    gap = (floor(n-1,p)+200*comb(n-1,3)-c*max(caps[:4])-(b-c)*max(caps)
           -max(rebate))
    return bills, rebate, gap


def double(n, p, w):
    m, b = n-2, n-5
    bills = [max(100*extra+w*(leaves(n,t)-leaves(m,a))+p*a
                 for a in range(max(0,t-2),t+1)) for t,extra in enumerate(costs(n))]
    bills[3] = max(bills[3], w*(leaves(n,3)+n-4))
    return (floor(m,p)+w*(comb(n,4)+2*comb(n-1,3)-comb(m,4))
            -5*max(bills[:4])-(b-5)*max(bills))


def check():
    for n,p,f,margin,r,w,second in [(17,3395,2105,3100,2800,56,468),
                                     (18,4495,2105,11200,3206,53,5398)]:
        assert single(n,p,f,4)[2] == margin > 100*(n-3)
        assert double(n,r,w) == second > 0
        print(n, margin, second)
    bills, rebate, gap = single(16,3550,996,5)
    assert gap == -250
    assert bills == [[13900], [17304,14050], [15954,13900],
                     [16404,15450], [18854,18900]]
    assert [d for d,x in enumerate(rebate) if max(rebate)-x <= 250] == [5,6]
    assert floor(15,3550) == 93750
    for k,rest,edges in [(20,10,20),(19,9,16)]:
        count = 5+10*rest+10*(comb(rest,2)-edges)
        assert 100*count+3550*k > 93750+250
    print('16: concentration and isolation inequalities checked')


if __name__ == '__main__':
    check()
