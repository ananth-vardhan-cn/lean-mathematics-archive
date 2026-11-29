"""Enumerate primitive edge directions and their two positive scale factors."""
from math import gcd

def minima(limit):
    geometric = [limit*limit]*(limit+1)
    conjectured = geometric.copy()
    for u in range(1, limit):
        for v in range(1, u+1):
            if gcd(u,v) != 1:
                continue
            for t in range(1, (limit-v)//u + 1):
                for s in range(1, (limit-u*t)//v + 1):
                    w, h = u*t + v*s, v*t + u*s
                    geometric[w] = min(geometric[w], h)
                    if h <= limit:
                        geometric[h] = min(geometric[h], w)
    for n in range(2,limit+1):
        for y in range(1,n):
            # For fixed y the objective is y*n+(1-y*y)*x, minimized
            # at the largest feasible x.  For y=1 it is constant.
            x = (n-1)//y
            conjectured[n] = min(conjectured[n], x + y*(n-x*y))
    return geometric, conjectured

if __name__ == '__main__':
    actual, predicted = minima(1000)
    failures = [(n,actual[n],predicted[n]) for n in range(2,1001) if actual[n]!=predicted[n]]
    assert failures == [(655,104,115),(845,116,130),(909,149,153)], failures
    print(failures)
