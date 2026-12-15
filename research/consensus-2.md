# Literature review with Consensus, second pass

Six searches returned 60 records before deduplication. Eleven records were retrieved individually. The annotations below use the original rank within each query. Abstracts and repository records are discovery evidence. The linked Lean source files and separate runs in the project provide the formal checks. We did not perform a full reading of all papers.

## Erdős 66

Query — Erdos Turan additive bases representation function logarithm asymptotic constant.

The returned records primarily concerned weaker or different representation questions. The evidence used for 66 comes from the [specific project and upstream checks](66-80.md).

## Erdős 101–102

Query — Erdos points plane lines four collinear no five collinear orchard.

[1] Yi Yu (2026). [Erdos Problem 102: Near-Quadratically Many Four-Point Lines with No Five Collinear](https://consensus.app/papers/yu-erdos-problem-102-nearquadratically-many-fourpoint/w:da6e8e58-3a3a-4c13-b06c-f74e5e40527f/). Yu reports a four-layer construction with almost quadratically many lines. The loss is subpolynomial, which still permits little-oh of the square.

[2] Anubhab Ghosal, Ritesh Goenka, Alexandr Grebennikov, Peter Keevash, Matthew Kwan, Huy Tuan Pham (2026). [No-$(k+1)$-in-line problem for $k \geqslant 3$](https://consensus.app/papers/ghosal-goenka-nok1inline-problem-for-k-geqslant-3/w:c73dba68-9566-4d38-81ca-cecf4ab78529/). The grid version imposes a lattice restriction absent from the plane question. The result cannot be applied directly to the maximum over all finite subsets of the plane.

## Erdős 107

Query — Erdos Szekeres convex polygons exact conjecture points plane.

[1] Jineon Baek, Martin Balko (2026). [The Erdős–Szekeres conjecture revisited](https://consensus.app/papers/baek-balko-the-erdős–szekeres-conjecture-revisited/w:6071fc99-0f8f-48ce-a376-8979875481ce/). This record has no abstract. No bound used here depends on it.

[2] Andrew Suk (2016). [On the Erdős-Szekeres convex polygon problem](https://consensus.app/papers/suk-on-the-erdősszekeres-convex-polygon-problem/w:e8c425f7-5132-4d77-9b5d-529b669fef5e/). Suk establishes the asymptotic exponential rate. The exact additive term in the exponent remains a separate question.

## Erdős 114

Query — Erdos lemniscate length maximum asymptotic monic polynomials.

[1] Terence Tao (2025). [The maximal length of the Erdős--Herzog--Piranian lemniscate in high degree](https://consensus.app/papers/tao-the-maximal-length-of-the-erdősherzogpiranian/w:43088b61-fcea-41c6-bb43-f2aefbe77831/). Tao establishes the comparison in all sufficiently large degrees.

[2] Ali Uyar (2026). [Rigidity of Lemniscate-Length Maximizers for Large Degree (Erdős Problem 114) in Lean 4](https://consensus.app/papers/uyar-rigidity-of-lemniscatelength-maximizers-for-large/w:cb333cbe-2705-4317-b189-58257203727d/). The rigidity result uses normalization and structural hypotheses on a candidate extremizer. We did not use this as a proof in every degree.

[4] Teng Zhang (2026). [A proof of the Erdős-Herzog-Piranian lemniscate conjecture](https://consensus.app/papers/zhang-a-proof-of-the-erdősherzogpiranian-lemniscate/w:06278af7-c6e8-4d73-9c1b-0e57c9544c5c/). Zhang gives the inequality and characterizes equality in every positive degree. The public Lean development and the exact theorem are linked in the geometry note.

## Erdős 120

Query — Erdos similarity problem positive measure nonuniversal sequences.

[1] N. Mora Cuellar, A. Iosevich, N. Kulkarni, I. Rojas Aravena, A. Yavicoli (2026). [The Erdős Similarity Conjecture for Two-Fold Sumsets with a Geometric Summand](https://consensus.app/papers/cuellar-iosevich-the-erdős-similarity-conjecture-for-twofold/w:c7eac752-e7bf-4785-832a-6effea0e173f/). The sum or difference of a geometric sequence and an arbitrary infinite set is shown to be avoidable by a positive-measure set. A general sequence need not contain such a sumset.

[4] Ya Zhang (2026). [Erdos similarity: growing logarithmic gaps](https://consensus.app/papers/zhang-erdos-similarity-growing-logarithmic-gaps/w:db6c62cc-2b40-4874-8e15-d55e0435634d/). The archive treats a class of sequences under a growth restriction on logarithmic gaps. It leaves unrestricted null sequences outside its scope.

## Erdős 128

Query — Erdos sparse halves triangle free graphs 1/50.

[1] Alexander Alexandrovich Razborov (2021). [More about sparse halves in triangle-free graphs](https://consensus.app/papers/razborov-more-about-sparse-halves-in-trianglefree-graphs/w:1afb3ddb-800c-4eb7-996d-86bc7cb27a28/). Razborov identifies classes for which the desired sparse half exists. The abstract omits some mathematical symbols. We do not infer numerical thresholds from that record.

[2] Peter Keevash, Benny Sudakov (2006). [Sparse halves in triangle-free graphs](https://consensus.app/papers/keevash-sudakov-sparse-halves-in-trianglefree-graphs/w:7a898946-8c51-4548-badd-d4db4481286d/). No abstract was available for this record. No quantitative statement is inferred.

A separate query on the powers problem returned no usable records. For that number we used the [original statement and the elementary certificate](124.md).
