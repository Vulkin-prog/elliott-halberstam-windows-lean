# Statement map

The numbering follows the [published first edition](https://doi.org/10.5281/zenodo.25484619).
All rows refer to proved statements. Some proofs use a different argument from the first edition. See [the changes by section](changes.md).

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

## The comparison

All names below belong to `CommonWindow`. The first link opens the exact statement. The two links on the right give the matching solution and the module containing a principal proof. Sections 9 and 12 enter through Theorems 2.1 and 2.2 respectively.

| Statement | Paper | Conclusion | Proof |
|---|---|---|---|
| [finiteWindow](../WindowChallenge.lean#L152) | §1 | Closed windows contain finitely many zeros of positive multiplicity, at most a constant times L with multiplicities. | [Solution](../WindowSolution.lean#L153) · [finite_test](../Windows/CriticalFormula.lean) |
| [onLine](../WindowChallenge.lean#L159) | (1.4) | Evaluate each summand on the critical line, retaining both phases. | [Solution](../WindowSolution.lean#L167) · [kernel_on_line](../Windows/CriticalFormula.lean) |
| [pairs](../WindowChallenge.lean#L179) | 1.1 | Equivalence of Elliott–Halberstam and the common-height test for pairs. | [Solution](../WindowSolution.lean#L187) · [pair_criterion](../Windows/Printed.lean) |
| [pairsAlong](../WindowChallenge.lean#L182) | 1.1 | Require the pair test along any fixed admissible sequence tending to zero. | [Solution](../WindowSolution.lean#L190) · [pair_sequence](../Windows/Printed.lean) |
| [illustration](../WindowChallenge.lean#L186) | §1 | At b = 0.01 the half-width is below 2.35. The signed pair estimate then gives level 0.98434. | [Solution](../WindowSolution.lean#L194) · [example_fixed](../Windows/Example.lean) |
| [halfWidth](../WindowChallenge.lean#L190) | §1 | The half-width minus log(1/b)/π tends to log(16)/π. | [Solution](../WindowSolution.lean#L198) · [length_limit](../Windows/Lengths.lean) |
| [tuples](../WindowChallenge.lean#L245) | 2.1 | For every fixed positive r, the restricted test with 2r entries is equivalent to Elliott–Halberstam. | [Solution](../WindowSolution.lean#L253) · [tuple_criterion](../Windows/Printed.lean) |
| [tuplesAlong](../WindowChallenge.lean#L249) | 2.1 | The same criterion on any fixed admissible sequence tending to zero. | [Solution](../WindowSolution.lean#L257) · [tuple_sequence](../Windows/Printed.lean) |
| [fixedLevel](../WindowChallenge.lean#L254) | (2.4) | At each b both tests are equivalent and imply the maximal estimate below the stated level. | [Solution](../WindowSolution.lean#L262) · [fixed_tests](../Windows/Printed.lean) |
| [distinct](../WindowChallenge.lean#L259) | §2 | Below θ = 1, all entries of a surviving tuple are distinct and have order greater than exp(L^α). | [Solution](../WindowSolution.lean#L267) · [tuples_distinct](../Windows/Distinct.lean) |
| [primeExample](../WindowChallenge.lean#L265) | §13 | Count the tuples at each retained prime conductor, for all positive r. | [Solution](../WindowSolution.lean#L273) · [retained_prime_count](../Windows/Fibres.lean) |
| [covariance](../WindowChallenge.lean#L297) | 2.2, (2.5) | Gaussian main term for the mean product at two real heights. The error stays bounded. | [Solution](../WindowSolution.lean#L305) · [covariance](../Windows/Covariance.lean) |
| [largeValues](../WindowChallenge.lean#L308) | 2.2 | At each allowed height, at least c Q² zero sums have magnitude at least c L^(1/4) for a fixed c > 0. | [Solution](../WindowSolution.lean#L316) · [positive_proportion](../Windows/ZeroCount.lean) |
| [absoluteLower](../WindowChallenge.lean#L318) | 2.2, (2.6) | The sum of absolute values over the surviving tuples on the band is at least a constant times Q^(2r) L^(r/2). | [Solution](../WindowSolution.lean#L326) · [mass_lower](../Windows/TupleMass.lean) |
| [absoluteUpper](../WindowChallenge.lean#L324) | 2.2 | For r = 1 the absolute mass is at most a constant times Q² √L. | [Solution](../WindowSolution.lean#L332) · [mass_upper](../Windows/TupleMass.lean) |
| [profiles](../WindowChallenge.lean#L366) | 3.1 | Decay of every derivative and uniform Gaussian limits on three lines, with the sharper error on the middle line. | [Solution](../WindowSolution.lean#L374) · [lemma_3_1](../Windows/Profiles.lean) |
| [convergence](../WindowChallenge.lean#L384) | (3.3), §§4, 6 | Mellin inversion, transform of the twist on the closed interval of lines, convergence of both prime sums. | [Solution](../WindowSolution.lean#L399) · [Wt_mellin](../Windows/MellinIdentity.lean) |
| [forward](../WindowChallenge.lean#L403) | 4.1 | Elliott–Halberstam yields the weighted bound up to Q. A smaller cutoff works unconditionally. | [Solution](../WindowSolution.lean#L424) · [weighted_forward](../Windows/Printed.lean) |
| [reverse](../WindowChallenge.lean#L407) | 5.1 | Recover the sharp estimate with a supremum over endpoints inside the sum. | [Solution](../WindowSolution.lean#L428) · [weighted_reverse](../Windows/Printed.lean) |
| [explicitFormula](../WindowChallenge.lean#L411) | 6.1 | Explicit formula for primitive characters, including the pole at conductor one. | [Solution](../WindowSolution.lean#L432) · [lemma_6_1](../Windows/Explicit.lean) |
| [moments](../WindowChallenge.lean#L424) | 7.1 | First and even moments yield equivalent conditions on any chosen subsets of moduli. | [Solution](../WindowSolution.lean#L445) · [even_moment](../Windows/Printed.lean) |
| [dyadicMoment](../WindowChallenge.lean#L430) | 7.2 | Dyadic mean square, with logarithmic exponent two. | [Solution](../WindowSolution.lean#L451) · [dyadic_second_moment](../Windows/Diagonal.lean) |
| [cosets](../WindowChallenge.lean#L452) | 8.1 | Signed Fourier bounds for one translated coset and for a union, with a different thin coordinate allowed for each coset. | [Solution](../WindowSolution.lean#L473) · [lemma_8_1](../Windows/CosetUnion.lean) |
| [primeSieve](../WindowChallenge.lean#L474) | 10.1 | Asymptotic large sieve with arbitrary prime coefficients up to Q^1.001. | [Solution](../WindowSolution.lean#L500) · [theorem_10_1](../Windows/AsymptoticSieve.lean) |
| [diagonal](../WindowChallenge.lean#L483) | (10.2) | Primitive density with explicit error after deleting multiples of p. | [Solution](../WindowSolution.lean#L509) · [diagonal_asymptotic](../Windows/BandCount.lean) |
| [compression](../WindowChallenge.lean#L540) | 11.1 | Approximate the off-diagonal form by projecting both inputs on short rational spectra. | [Solution](../WindowSolution.lean#L566) · [lemma_11_1](../Windows/Compression.lean) |
| [projection](../WindowChallenge.lean#L545) | 11.2 | Bound the projected mass of any vector supported on primes larger than Q^(2/3). | [Solution](../WindowSolution.lean#L574) · [lemma_11_2](../Windows/SieveLevel.lean) |
| [necessaryWidth](../WindowChallenge.lean#L557) | 13.1 | Lower limits on strip half-width with a tail bound on the right or on both sides. | [Solution](../WindowSolution.lean#L589) · [necessary_half_width](../Windows/Width.lean) |
| [optimalWidth](../WindowChallenge.lean#L572) | §13 supplement | Necessary and sufficient lower limit for every prescribed left tail gain, including the two cases in 13.1. | [Solution](../WindowSolution.lean#L604) · [optimal_width](../Windows/Extremal.lean) |

The names in the proof column are relative to `EHWindow` or to its namespaces `Mix` and `Sieve`. For the convergence statement see also [DirSeries](../Windows/DirSeries.lean). [Printed](../Windows/Printed.lean) translates the internal estimates to explicit implied constants and the endpoint supremum. The [compiled dependency audit](../scripts/routes.py) identifies each use of the external nonvanishing proof.
