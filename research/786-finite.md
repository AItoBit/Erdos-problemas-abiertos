# Erdős 786(ii) — a finite density gap using semiprimes

**Negative answer, written proof.** There is an absolute $\delta>0$ such that, for all sufficiently large $N$, every $A\subseteq[1,N]\cap\mathbb N$ with $|A|>(1-\delta)N$ contains two disjoint finite subsets of equal product and different sizes.

This is the finite density-gap result of [Shisheng Li](https://arxiv.org/abs/2609.37471), also discussed in [Formal Conjectures PR 8607](https://github.com/google-deepmind/formal-conjectures/pull/8607). Here is a derivation using the prime number theorem and Mertens' estimate $\sum_{p\le x}1/p=\log\log x+B+o(1)$. No claim of novelty or Lean verification is made.

Suppose otherwise. Along a sequence $N\to\infty$ we have sets $A$ without such a pair and complements $D=[1,N]\setminus A$ of size $o(N)$. Set

$$
L=\lceil\log_2 N\rceil,\qquad M=\left\lfloor\frac{N}{100L}\right\rfloor.
$$

## 1. Representing primes by ratios

Process the primes $p\le M$ in increasing order. Call $p$ good if there is an integer $1\le q\le p/2$ whose prime factors are all good and such that at least $6L$ distinct positive integers $x$ satisfy $px,qx\in A$. The integer $1$ is allowed for $q$. Call the other processed primes bad.

Every fixed prime is eventually good. Taking $q=1$ leaves at least $\lfloor N/p\rfloor-2|D|$ choices. In particular any bad primes tend uniformly to infinity along the sequence.

Any $a\in A$ with all its prime factors good leads to a contradiction. Indeed, expand each of its prime factors recursively by

$$
p=\frac{px}{qx}\,q.
$$

This expansion needs at most $\log_2 p$ ratios for $p$, since one ratio suffices at the current step and the inductive cost for the prime factors of $q$, counted with multiplicity, is at most $\log_2 q\le\log_2 p-1$. Thus $a$ needs at most $L$ ratios. At each step forbid $a$ and all previously chosen entries. Each forbidden entry excludes at most two values of $x$, so fewer than $6L$ values are excluded. The two new entries are distinct because $q<p$. This yields $a=\prod_{i=1}^h u_i/v_i$ with $a,u_1,v_1,\ldots,u_h,v_h$ pairwise distinct in $A$. Hence $\prod u_i=a\prod v_i$, a forbidden identity. The same reasoning works for $a=1$ using the empty product.

## 2. A prefix of bad primes would have many alternative denominators

We show that eventually the bad primes have reciprocal sum less than $\eta=10^{-3}$. Otherwise pass to a subsequence and let $F$ consist of the first bad primes up to the first time their reciprocal sum reaches $\eta$. Since the smallest bad prime tends to infinity,

$$
\eta\le H=\sum_{p\in F}\frac1p\le2\eta.
$$

For each $p\in F$ let $Q_p$ consist of all products $q=rs$ of primes satisfying

$$
p^{1/3}\le r\le p^{2/5},\quad
\frac p{4r}\le s\le\frac p{2r},\qquad r,s\notin F.
$$

For large $p$ both factors lie between $p^{1/3}$ and $p^{2/3}$, with $r<s$. Both are good, since they are smaller than $p$ and $F$ is an initial segment of the bad primes. Also $p/4\le q\le p/2$.

Uniformly for these $p$ we have

$$
|Q_p|\ge\frac{p}{200\log p}.
$$

Indeed, before excluding $F$, the prime number theorem supplies at least $p/(8r\log p)$ choices of $s$ for each $r$, since $p/(4r)\to\infty$ uniformly. Mertens' estimate gives $\sum_r1/r=\log(6/5)+o(1)>0.15$ on the indicated range of primes. There is no double counting since $r<s$. For a forbidden factor $t\in F$ with $t\le p^{2/3}$ there are at most $\pi(p/(2t))\le4p/(t\log p)$ possible partner primes by the prime number theorem. The loss is at most $4Hp/\log p$, and $0.15/8-8\eta>1/200$.

## 3. Averaging the losses over the denominators

For each $q$ occurring in the union of the $Q_p$ define

$$
w_q=\sum_{\substack{p\in F\\q\in Q_p}}\frac1{|Q_p|},
\qquad
W=\sum_q\frac{w_q}q.
$$

We have $W\le4H$ by $q\ge p/4$. Moreover $w_q=O(1)$ uniformly, since the candidate primes $p$ lie in $[2q,4q]$, each contributes $O((\log q)/q)$, and there are $O(q/\log q)$ of them by the prime number theorem.

Take $n$ uniformly distributed on $[1,N]\cap\mathbb N$, and put

$$
Z(n)=\sum_{p\in F}\mathbf1_{p\mid n},
\qquad
Y(n)=\sum_q w_q\mathbf1_{q\mid n}.
$$

Then $\mathbb E[Z^2]\le H+H^2$. We also have $\mathbb E[Y^2]=O(1)$. To see this, expand the square, bounding joint divisibility probabilities by $1/\operatorname{lcm}(q,q')$. The diagonal contributes at most $(\max w_q)W$, and coprime pairs contribute at most $W^2$. Distinct remaining pairs share a single prime $t$. Given $q$ and $t\mid q$, the other product has the form $q'=tu$, and the least common multiple is $qu$. The other prime $u$ lies in $[t^{1/2},t^2]$ because both factors of $q'$ lie between the one-third and two-thirds powers of the associated prime. Thus

$$
\sum_{q'=tu}\frac{w_{q'}}u
\ll \sum_{\substack{t^{1/2}\le u\le t^2\\u\text{ prime}}}\frac1u=O(1)
$$

by Mertens' estimate. There are only two choices for $t\mid q$ prime, so the total remaining contribution is $O(W)$.

Cauchy–Schwarz and $|D|=o(N)$ now give

$$
\sum_{n\in D} Z(n)+\sum_{n\in D}Y(n)=o(N).
$$

For each $p\in F$ and $q\in Q_p$, among the integers $1\le x\le N/p$ fewer than $6L$ have both $px,qx\in A$ by badness of $p$. Each other $x$ has $px\in D$ or $qx\in D$. Average this count uniformly over $q\in Q_p$, then sum over $p\in F$. Extending the $qx$ loss to all multiples of $q$ up to $N$ only increases it. This yields

$$
NH-|F|\le\sum_{p\in F}\left\lfloor\frac Np\right\rfloor
\le6L|F|+\sum_{n\in D} Z(n)+\sum_{n\in D} Y(n).
$$

But $|F|\le MH$, hence $(6L+1)|F|\le0.07NH$. This contradicts $H\ge\eta$ and proves the reciprocal-sum bound.

## 4. Finding a member with good prime factors

At most $\eta N$ integers up to $N$ have a bad prime factor at most $M$, by the union bound. The proportion with a prime factor exceeding $M$ is at most $\sum_{M<p\le N}1/p=o(1)$ by Mertens' estimate and $\log M\sim\log N$. Since $|A|=(1-o(1))N$, some $a>1$ in $A$ has only good prime factors, contrary to Section 1.

The [archived part (ii)](https://github.com/google-deepmind/formal-conjectures/blob/14eb1c54bf0c1aa233582e763917bfcf506e9803/FormalConjectures/ErdosProblems/786.lean) uses $[1,N+1]$ with size at least $(1-f(N))N$, where $f(N)\to0$. Its proposed sets would have density tending to one relative to $N+1$, contradicting the theorem. A fixed infinite set of natural density arbitrarily close to one would also contradict the theorem by restriction to long initial intervals, giving a second route to the negative answer to part (i).
