# Existing results for six catalogue entries

**Source comparison on 15 December 2026.** The listed declarations and linked pull requests were inspected at source level. These are other authors’ results. No independent rebuild of those projects is claimed. A pull request can remain open even when a mathematical result is known.

| Catalogue entry | Reported answer and evidence | Existing Formal Conjectures review |
|---|---|---|
| `Erdos12.erdos_12.parts.iii` | Yes. [Howe, Huffman, Kohlmeyer and Kruer, Lean endpoint](https://github.com/JENW1N/erdos12-proof/blob/f959d3865c3a604cfdc2a925a29a1b66f2ad6477/Erdos12AllParts.lean#L20971-L21001). | [8654](https://github.com/google-deepmind/formal-conjectures/pull/8654) |
| `Erdos20.erdos_20` | Yes. [OpenAI fixed-base theorem](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Combinatorics/Sunflower/FixedBase.lean#L39-L48) and [transfer to the catalogue statement](https://github.com/synsis/CanonLeanBridge/blob/affe99b1a63317c82ee51d388142d1a00949022c/proofs/Erdos20_Sunflower/Bridge_Erdos20_Sunflower.lean#L134). | [8482](https://github.com/google-deepmind/formal-conjectures/pull/8482), [9519](https://github.com/google-deepmind/formal-conjectures/pull/9519) |
| `Erdos143.erdos_143.parts.ii` | No. [Mattia Apicella’s counterexample](https://github.com/mapice/erdos-143-candidate-disproof/blob/0f4b96940c97c7e0c36d17b584ec2bf1d842c02a/Erdos143/RealConclusion.lean#L54-L67). The author [describes its review status](https://github.com/mapice/erdos-143-candidate-disproof/blob/0f4b96940c97c7e0c36d17b584ec2bf1d842c02a/README.md). | [10545](https://github.com/google-deepmind/formal-conjectures/pull/10545) |
| `Erdos535.erdos_535` | Yes. [K. Kitamura’s reduction to the fixed-base theorem](https://github.com/KitaKen1/erdos535-equal-pairwise-gcds/blob/e98df24dbb6033eaf4ba4e90153ed12931607a04/lean/Erdos535.lean#L19-L24). | [8707](https://github.com/google-deepmind/formal-conjectures/pull/8707) |
| `Erdos535.erdos_535.variants.first_open_case` | Yes. [Specialization to three integers](https://github.com/KitaKen1/erdos535-equal-pairwise-gcds/blob/e98df24dbb6033eaf4ba4e90153ed12931607a04/lean/Erdos535.lean#L26-L30). | [8707](https://github.com/google-deepmind/formal-conjectures/pull/8707) |
| `Erdos535.erdos_535.variants.sunflower_strong` | Yes. [The coprime-quotient version](https://github.com/KitaKen1/erdos535-equal-pairwise-gcds/blob/e98df24dbb6033eaf4ba4e90153ed12931607a04/lean/Erdos535.lean#L32-L39). | [8707](https://github.com/google-deepmind/formal-conjectures/pull/8707), [9513](https://github.com/google-deepmind/formal-conjectures/pull/9513) |

## 12 and 143 | The reciprocal sums

For 12, the external endpoint asserts summability for the real-valued family indexed by the set itself. The condition excludes divisibility by a smaller element of the sum of **two distinct** larger ones. The formal convention $1/0=0$ causes no discrepancy. Removing zero preserves the condition, and reinserting it contributes nothing.

For 143, the external real-domain theorem gives a countable $A\subset[2,\infty)$ satisfying all ordered-pair inequalities $|kx-y|\ge1$ for distinct elements and positive integral $k$. The theorem explicitly gives failure of real summability of $1/(x\log x)$. Thus $A$ is infinite, since every finite family is summable. As $A\subset(1,\infty)$, all clauses of the catalogue's `WellSeparatedSet` follow. This refutes the universal assertion in part (ii), leaving the affirmative conclusion in part (i) intact.

## 20 | The threshold

The cited fixed-base theorem supplies $C_k\ge1$ for $k\ge3$ before choosing the uniform size $n$ and ground set. A family of more than $C_k^n$ distinct $n$-sets contains a $k$-sunflower. Thus the least threshold is at most $C_k^n+1<(C_k+2)^n$ for $n>0$. In the catalogue, a positive natural cardinality forces the family to be finite, and $n>0$ forces each member to be finite. For $k=0,1,2$ any $k$ distinct members already satisfy the common-intersection condition, so $c_k=3$ suffices.

## 535 | Transferring the sunflower theorem to integers

Here is a short derivation using the cited fixed-base theorem and the prime-exponent method credited in [PR 8707](https://github.com/google-deepmind/formal-conjectures/pull/8707) to H. Sunder, S. Kumrawat and K. Cheri. Fix $r\ge3$ and take $C\ge1$ from the $r$-petal theorem. Write $\Omega(a)$ for the number of prime factors counted with multiplicity.

For each positive integer $a$ with $\Omega(a)=k$, encode every positive valuation $e=v_p(a)$ by the tokens $(p,1),\ldots,(p,e)$ and one additional marker $(p,e,*)$. Pad the encoding to size $2k$ using tokens private to $a$. The representation determines $a$. In a sunflower of $r$ such encodings, any token shared by two petals belongs to all. Thus each prime occurs in at most one integer, or occurs in all. In the latter case the second-smallest exponent equals the smallest, since otherwise the next layer after the smallest would occur in at least two but not all. The marker of the smallest exponent now occurs at least twice and therefore everywhere, so all exponents agree. Consequently the selected integers have the same pairwise gcd $d$ and each quotient is coprime to $d$. A family avoiding this has size at most $C^{2k}$. The case $k=0$ contains at most the integer 1.

For the general bound write $L=\log N$ and $y=\sqrt L$. Group the integers by their exact valuations at all primes $p\le y$. There are at most $(1+L/\log 2)^y$ such choices. Within a group divide out the common small-prime part. The remaining factors have $\Omega\le K=\lfloor 2L/\log L\rfloor$, since each prime is larger than $y$. For each of the $K+1$ possible values of $\Omega$, the preceding argument bounds the group size by $C^{2K}$. Equal pairwise gcds after division would give equal pairwise gcds beforehand by multiplying by the common factor. Thus
$$
 f_r(N)\le(1+L/\log 2)^y (K+1)C^{2K}.
$$
The logarithm is $O_r(L/\log L)$ because $\sqrt L\log L=o(L/\log L)$. Exponentiation gives the stated $N^{c_r/\log\log N}$ bound, including $r=3$.
