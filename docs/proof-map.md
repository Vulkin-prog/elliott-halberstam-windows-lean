# Statement map

The numbering follows the [published first edition](https://doi.org/10.5281/zenodo.25484619).
A reduction counts as partial until every input has been proved in Lean.

| Source | Statement | Status |
|---|---|---|
| 1.1 | Pair criterion, including the sequence of levels | [Proved](../Windows/PairCriterion.lean) · `theorem_1_1`, `pairs_sequence`, `pair_sufficient` |
| 2.1 | Criterion with conductor exclusions and even moments | [Proved](../Windows/ManyCriterion.lean) · `theorem_2_1`, `many_sequence`, `many_sufficient` |
| 2.2 | Covariance, large values and absolute mass | [Proved](../Windows/TupleMass.lean) · `Mix.theorem_2_2`, including [covariance](../Windows/Covariance.lean) and [large values](../Windows/ZeroCount.lean) |
| 3.1 | Three Mellin profiles and normal approximation | [Proved](../Windows/Profiles.lean) · `lemma_3_1` |
| 4.1 | Weighted progression estimates | [Proved](../Windows/Forward.lean) · `proposition_4_1`, including the unconditional range |
| 5.1 | Passage back to sharp intervals | [Proved](../Windows/Reverse.lean) · `proposition_5_1` with arbitrary endpoints per modulus |
| 6.1 | Explicit formula in the common window | [Proved](../Windows/Explicit.lean) · `lemma_6_1` with an explicit exponent |
| 7.1 | Equivalence of the moments on any subset | [Proved](../Windows/Trivial.lean) · `lemma_7_1` and `pair_iff_primitive` |
| 7.2 | Dyadic second moment | [Proved](../Windows/Diagonal.lean) · `dyadic_second_moment` |
| 8.1 | Fourier estimate for a union of cosets | [Proved](../Windows/CosetUnion.lean) · `lemma_8_1` and `one_coset` |
| 10.1 | Asymptotic large sieve on primes | [Proved](../Windows/AsymptoticSieve.lean) · `Sieve.theorem_10_1`, with `Sieve.bilinear_als` for distinct inputs |
| 11.1 | Compression onto blocks | [Proved](../Windows/Compression.lean) · `Sieve.lemma_11_1` |
| 11.2 | Projection of prime-supported vectors | [Proved](../Windows/SieveLevel.lean) · `Sieve.lemma_11_2` |
| 13.1 | Necessary half-width under boundary bounds | [Proved](../Windows/Width.lean) · `necessary_half_width` · [converse for the strip class](../Windows/Extremal.lean) · `optimal_width` |

[Scales.lean](../Windows/Scales.lean) contains (1.1), (1.2) for the transform, the finite grid, the two normalisations and the limit of the level.
