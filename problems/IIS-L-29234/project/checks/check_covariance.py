"""Compare the trace square-root Jensen gap with the sharp Euclidean modulus."""
from math import sqrt
import numpy as np

def trace_root(p):
    values = np.linalg.eigvalsh(np.diag(p) - np.outer(p, p))
    assert min(values) >= -2e-14
    # Remove the exact null direction along the vector of all ones.
    return np.sqrt(np.clip(values[1:], 0, None)).sum()

def ratio(p, q, t):
    z = t*p+(1-t)*q
    return 2*(trace_root(z)-t*trace_root(p)-(1-t)*trace_root(q))/(t*(1-t)*np.dot(p-q,p-q))

rng = np.random.default_rng(179651)
for n in range(2,11):
    for _ in range(75):
        p,q = rng.dirichlet(np.ones(n),2)
        assert ratio(p,q,rng.uniform(.15,.85)) > sqrt(2)-.00001

for h in (0.125, 0.0625, 0.015625):
    p = np.array([0.5+h,0.5-h])
    val = ratio(p,p[::-1],.5)
    exact = 2/(sqrt(.5)+sqrt(.5-2*h*h))
    assert abs(val-exact)<1e-10 and sqrt(2)<val<2
    print(h,val)
