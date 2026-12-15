# Erdős 409 | Counting the costly prime squares

**Written argument, 15 December 2026.** This refinement of the [elementary estimate](409.md) gives
$$
 F(n)\le \sqrt n+O\!\left(\frac{\sqrt n}{(\log n)^2}\right)
 \qquad(n\to\infty).
$$
It concerns the upper bound only. In particular it leaves open whether $F(n)=o(\sqrt n)$.

## Grouping two steps

Keep $T(m)=\varphi(m)+1$ and let $D(x)=x+\log x$. For every composite $m\ge64$ other than a prime square, the elementary estimate shows
$D(\sqrt m)-D(\sqrt{T(m)})\ge1$. At $m=p^2$ it shows a drop of at least $1/2$. Write $t=T(p^2)=p^2-p+1$. If $t$ has a prime divisor $\ell\le p/4$, then $p\ge11$, $t$ is composite and
$$
 T(t)\le t-t/\ell+1\le p^2-5p+6-4/p < (p-2)^2.
$$
Hence $D(p)-D(\sqrt{T(t)})>2$, enough to cover both steps.

Group the descent from its beginning, using such a pair whenever it is available and a single step otherwise. No two groups overlap. A prime square can occur at most once by strict descent. The base cases in [the elementary proof](409.md) satisfy $F(m)\le D(\sqrt m)$ for $1\le m<64$. Thus
$$
 F(n)\le D(\sqrt n)+\tfrac12 E(\sqrt n),
$$
where $E(X)$ counts primes $p\le X$ for which $p^2-p+1$ has no prime divisor at most $p/4$.

## An upper-bound sieve

We prove $E(X)\ll X/(\log X)^2$. Take $z=X^{1/12}$ and write $P(u)=u(u^2-u+1)$. The primes $p\le 4z$ contribute at most $4z$. Every other counted $p$ satisfies $\ell\nmid P(p)$ at every prime $\ell\le z$. We upper-bound the number of positive integers $u\le X$ with this property.

For a prime $\ell$, let $\rho(\ell)$ count the roots of $P$ modulo $\ell$. It is $1$ at $2$, $2$ at $3$, and for $\ell>3$ equals $3$ when $\ell\equiv1\pmod3$ and $1$ otherwise. Indeed the two possible extra roots have order six in the multiplicative group, by $(u+1)(u^2-u+1)=u^3+1$ and the exclusion of $-1$ for $\ell>3$. Extend $\rho$ multiplicatively to squarefree integers by the Chinese remainder theorem. Write
$$
 g(d)=\rho(d)/d,\qquad
 h(d)=\prod_{\ell\mid d}\frac{g(\ell)}{1-g(\ell)},\qquad
 M=\sum_{d\le z}^{*} h(d),
$$
where a star restricts to positive squarefree integers. All factors are positive and $g(1)=h(1)=1$.

Use Selberg's squared weights, in the following explicit form. For squarefree $r,d\le z$ set
$$
 y_r=\frac{\mu(r)h(r)}{M},\qquad
 \lambda_d=\frac{1}{g(d)}\sum_{\substack{r\le z\\ d\mid r}}^{*}\mu(r/d)y_r.
$$
Here $\mu$ is the Möbius function. Then $\lambda_1=1$, $|\lambda_d|\le 1/g(d)\le d$, and Möbius inversion gives $\sum_{d\le z,\,r\mid d}^{*}g(d)\lambda_d=y_r$. Each surviving integer contributes exactly one to
$$
 \sum_{u\le X}\left(\sum_{\substack{d\le z\\d\mid P(u)}}^{*}\lambda_d\right)^2
 =X\sum_{d,e\le z}^{*}\lambda_d\lambda_e g([d,e])+O(z^6),
$$
where $[d,e]$ is the least common multiple. The error follows by counting each root class with error at most one, since $\sum_{d,e\le z} de\,\rho([d,e])\le\sum_{d,e\le z}(de)^2\ll z^6$ when the sum is restricted to squarefree $d,e$. The local identity
$$
 g([d,e])=g(d)g(e)\sum_{r\mid\gcd(d,e)}\frac1{h(r)}
$$
reduces the main coefficient to $\sum_{r\le z}^{*}y_r^2/h(r)=1/M$.

Finally take $w=z^{1/12}$ and $Q=\prod_{\ell\le w}\ell$ over primes. The full mass is
$$
 H=\sum_{d\mid Q}h(d)=\prod_{\ell\le w}(1-g(\ell))^{-1}.
$$
The Mertens product estimate in progressions modulo $3$ gives $H\asymp(\log w)^2$. Indeed for $\ell>3$ the factor equals $(1-1/\ell)^{-\rho(\ell)}(1+O(\ell^{-2}))$, so the classes $1,2$ give exponents $3/2$ and $1/2$. The terms with $d>z$ contribute at most
$$
 \frac1{\log z}\sum_{d\mid Q}h(d)\log d
 =\frac{H}{\log z}\sum_{\ell\le w}g(\ell)\log\ell
 \le\frac{H}{\log z}(3\log w+O(1))
$$
by Mertens' first theorem. This is at most $H/2$ for large $X$, proving $M\ge H/2\gg(\log X)^2$. Consequently $E(X)\ll z+X/M+z^6\ll X/(\log X)^2$, as claimed.

## Literature used in the sieve

* K. S. Williams, [Mertens’ Theorem for Arithmetic Progressions](https://people.math.carleton.ca/~williams/papers/pdf/057.pdf), *Journal of Number Theory* **6** (1974), Theorem 1, applied to the two reduced classes modulo $3$.
* [Mertens’ first theorem, Eq. (6.3.2)](https://zteitler.github.io/analytic-number-theory-notes/sec-mertens.html) gives $\sum_{\ell\le w}(\log\ell)/\ell=\log w+O(1)$ over primes. The sieve weights and truncation estimate are derived above.

No assertion of novelty or machine verification is made.
