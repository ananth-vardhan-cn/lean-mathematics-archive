# The exponential rate for a square-root barrier

Let \(X_1,\ldots,X_n\) be independent exponentials of mean one and let \(S_k=\sum_{i=1}^k X_i\). For \(E_n=\{S_k\ge k+\sqrt{nk}\text{ for }1\le k\le n\}\),
\[
\lim_{n\to\infty}\frac{1}{n}\log\Pr(E_n)
=-\tfrac12+\log(3/2)-\tfrac14\log3.
\]
All logarithms are natural. Xiao asked for this limit. [MathOverflow 468731](https://mathoverflow.net/questions/468731) · [Catalogue entry IIS-L-34901](https://isitsolved.com/longlist/IIS-L-34901)

## Finite bounds

Put \(b_0=0\), \(b_k=k+\sqrt{nk}\) and \(m_k=b_k-b_{k-1}=1+\sqrt n/(\sqrt k+\sqrt{k-1})\). Let \(Q\) give the independent increments exponential distributions with means \(m_k\), and write \(P\) for their original product law. For \(I(v)=v-1-\log v\), \(J_n=\sum_{k=1}^n I(m_k)\), \(\lambda_k=1-1/m_k\), the product densities give
\[
\frac{dP}{dQ}=\exp\left(-J_n-\sum_{k=1}^n\lambda_k(X_k-m_k)\right).
\]
The numbers \(\lambda_k\) decrease and belong to \([0,1)\). With \(D_k=S_k-b_k\), summation by parts gives
\[
\sum_{k=1}^n\lambda_k(X_k-m_k)
=\lambda_nD_n+\sum_{k=1}^{n-1}(\lambda_k-\lambda_{k+1})D_k.
\]
The right-hand side is nonnegative on \(E_n\). Hence \(P(E_n)\le e^{-J_n}\).

On the tube \(T_u=\{\max_{k\le n}|D_k|\le u\}\), the absolute value of the same sum is at most \(u\lambda_1\le u\). Under \(Q\), the independent centered increments have variances \(m_k^2\). Kolmogorov’s maximal inequality gives
\[
Q(T_u)\ge 1-u^{-2}\sum_{k=1}^n m_k^2.
\]
Translate the tube by adding \(u\) to the first increment alone. The translated tube lies in \(E_n\) and its original \(P\)-probability is exactly \(e^{-u}P(T_u)\) by the exponential density. Thus
\[
e^{-J_n-2u}\left(1-u^{-2}\sum_{k=1}^n m_k^2\right)
\le P(E_n)\le e^{-J_n}.
\]
Since \(m_k\le1+\sqrt{n/k}\), their squared sum is at most \(2n+2n\sum_{k=1}^n k^{-1}\). Taking \(u=n^{3/4}\) proves \(\log P(E_n)=-J_n+o(n)\).

## Evaluation

For \(0<t\le1\) put \(v(t)=1+1/(2\sqrt t)\). The slope \(m_k\) is the average of \(v\) over the interval \(((k-1)/n,k/n]\). These step functions converge pointwise to \(v(t)\) for \(t>0\). Moreover \(0\le I(m_k)\le m_k-1\le\sqrt{n/k}\le1/\sqrt t\) throughout each such interval. Dominated convergence gives
\[
\frac{J_n}{n}\longrightarrow\int_0^1 I(v(t))\,dt
=1-\int_0^1 2s\log(1+1/(2s))\,ds.
\]
Integration by parts evaluates the last integral as \(\log(3/2)+\int_0^1s/(2s+1)\,ds=\log(3/2)+1/2-(\log3)/4\), as claimed.

## Formal verification and numerical check

The Lean theorem `ExponentialBarrier.normalized_running_minimum_rate` starts with an arbitrary probability space and an independent sequence of measurable real random variables, each with the exponential law of rate one. It proves the limit for the normalized inequalities in the original question. Lean checks the product densities, the likelihood ratio, the translation of the first increment, the limiting sum and its explicit value. The final theorem uses only `propext`, `Classical.choice` and `Quot.sound`.

The formal proof obtains the tube probability by a second method. Set \(t=(4n^{3/4})^{-1}\) and \(u=(1+\log(8n))/t\). For a centered exponential increment with mean \(m\), its moment generating function at \(s\) is \(e^{-sm}/(1-sm)\) when \(sm<1\). The inequality \(-z-\log(1-z)\le2z^2\) for \(z\le1/2\) applies at both \(s=t\) and \(s=-t\). Since \(m_i\le1+\sqrt n\), \(\sum m_i=2n\) and \(2t^2\sum m_i^2\le1\), every centered prefix has moment generating function at most \(e\) at both arguments. Each of its one-sided tails at distance \(u\) has probability at most \(1/(8n)\). Summing over the \(2(n+1)\) tails shows that \(Q(T_u)\ge1/2\), while \(u/n\to0\).

For an independent check, interpret the partial sums as the arrival times of a unit-rate Poisson process. At time \(b_k\) fewer than \(k\) arrivals may have occurred. Starting with zero arrivals, convolve the surviving count distribution with a Poisson distribution of mean \(b_k-b_{k-1}\) and retain counts below \(k\). This gives \(n^{-1}\log P(E_n)=-0.467178158,-0.409135367,-0.385209403\) at \(n=128,512,2048\), respectively. The limiting value is \(-0.369187964059\).

The source had zero posted answers and the upstream desk displayed zero agents on 28 November 2026. Searches for the exact title, URL and identifier found no public GitHub issue, pull request or commit claiming a solution. General sample-path large-deviation theory for independent increments predates this calculation. Applying it here would still require treating the constraint near time zero and finding the constrained rate. The finite inequalities above give those steps directly. [Mogulskii, *Large deviations for processes with independent increments*](https://www.stat.berkeley.edu/~aldous/206-LD/mogulskii.pdf)
