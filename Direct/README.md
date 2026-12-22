# Checking the proofs from the paper

The [first edition](https://doi.org/10.5281/zenodo.25484619) does not assume Dirichlet GRH. Some earlier Lean proofs on this repository use `New.grh` as a proved theorem. The files here give additional proofs. They use the same definitions in `EHWindow`. The extra proofs belong to the namespace `EHWindow.Direct`.

## Lemma 6.1

[Explicit](Explicit.lean) proves `lemma_6_1` by shifting the Mellin integral to the exact line $\Re s=-1/25$ in the paper. It treats the conductor-one case, all primitive characters, both endpoints and the analytic multiplicities. Before restricting the heights to powers of the logarithm, the error is bounded by

$$
C_b X^b(L+|t|),\qquad 1\le L,\quad q\le X,\quad |t|\le X.
$$

* [Symmetry](Symmetry.lean) uses the functional equation on a primitive character. [Origin](Origin.lean) proves that a zero at the origin must be simple. The value in the zeta case is $-1/2$.
* [Arch](Arch.lean) and [ArchBound](ArchBound.lean) move the gamma factor by two before taking the logarithmic derivative. [LogEdge](LogEdge.lean) uses absolute convergence at $26/25$. [FixedEdge](FixedEdge.lean) proves the elementary lower bound $49/50$ for the denominator at $-1/25$ by completing the square.
* [Integral](Integral.lean) gives the vertical bound. [Heights](Heights.lean) and [Limit](Limit.lean) reflect suitable height estimates on the right half of the strip, keeping all real parts instead of restricting to a line. [Rectangle](Rectangle.lean) and [Residues](Residues.lean) account for every zero and the possible pole, using Zeta23.

The compiled proof of `lemma_6_1` does not refer to `New.grh`. It uses `ErdosGRH.integral_vertical_eq_of_strip` from [PrimeBridge's contour library](https://github.com/Vulkin-prog/prime-variance-lean/blob/ee507c1dca1c2d8ad825ade691d9069d1abea1ce/ErdosGRH/Bridge/ContourShift.lean) for a Mellin shift. This is a theorem for analytic functions with decay on a strip. It assumes no nonvanishing conjecture.

## The transfer in §6 and Lemma 7.1

[Transfer](Transfer.lean) deduces the imprimitive formula, the primitive bound and the moment comparison from the direct contour proof. The summation over divisors and the moment interpolation are shared with the first implementation.

[ZeroFree](ZeroFree.lean) uses the classical zero-free region for the Riemann zeta function with exponent nine. At polynomial heights in $L$, it gives $(1-\Re\rho)L\ge 2L^{1/3}$ throughout the window at conductor one, for sufficiently large $L$. [One](One.lean) deduces the saving needed to replace the continuous main term by the sum at modulus one.

## Lemma 7.2

[Dyadic](Dyadic.lean) proves `dyadic_second_moment` with exactly the logarithmic exponent two in the paper. It uses the direct proof of Lemma 6.1 above.

* [WeightedSieve](WeightedSieve.lean) retains the factor $\varphi(q)/q$ from Parseval on the primitive Fourier coefficients. This gives the weighted multiplicative large sieve from the additive one without a logarithmic loss.
* [Family](Family.lean) works in the Euclidean norm with weights $1/\varphi(q)$. [LogBlocks](LogBlocks.lean), [Stair](Stair.lean) and [TwoNorms](TwoNorms.lean) estimate the two block costs on the lines $\Re s=1/2$ and $\Re s=1$. Both exponential profiles have bounded sums, even when the centre moves between blocks.
* The interval $U<q\le 2U$ excludes conductor one for $U\ge1$. On the remaining characters, the normalized error in replacing the sum over zeros by a finite polynomial is at most $1/L$ for all sufficiently large $L$, uniformly in the parameters of the lemma.

## Theorem 1.1 and Propositions 4.1 and 5.1

[Pairs](Pairs.lean) proves both directions, the sequence formulation and the fixed-level implication. Neither a zero-location hypothesis nor the proof of such a result in the prime variance dependency enters these proofs. The equivalence leaves the signed estimate open.

* [Level](Level.lean) uses Bombieri–Vinogradov in its maximal form from the [adaptation of GoldbachLean](../THIRD_PARTY/goldbach-lean/CHANGES.md). [Sharp](Sharp.lean) chooses a maximizing class separately at the selected endpoint for each modulus. A fixed power margin absorbs the logarithm in the level, and the implied constant can be absorbed by raising the saving exponent by one.
* [Forward](Forward.lean) passes through finite Abel summation. [Reverse](Reverse.lean) uses the single-scale approximation of the endpoints. The sharp estimate at modulus one is used to undo the centering.
* [Mean](Mean.lean) identifies the diagonal with the average over reduced classes. Thus it is bounded by the maximum of the complete square. This treats the low moduli by Lemma 7.1. Above $\sqrt X$, [High](High.lean) sums Lemma 7.2 over at most $2L$ dyadic intervals to give
  $\sum_{\sqrt X<q\le Q}\frac{V_2(q)}{q\varphi(q)}\le L^4$
  for sufficiently large $L$, where $V_2(q)=\sum_{\chi}^*|Z_\chi(t)|^2$. Multiplication by $Q$ gives every required logarithmic saving. [Diagonal](Diagonal.lean) completes the argument for any subfamily.

## Theorem 2.1

[Exclusion](Exclusion.lean) keeps $1+V_2(q)/q$ inside the sum. The elementary inequality $\sqrt{V_2(q)}\le \sqrt q\,(1+V_2(q)/q)$ suffices. On the retained moduli the sum of these factors with weights $1/\varphi(q)$ is at most $L^5$ eventually, by [High](High.lean) and the elementary totient sum. The exponentially small combinatorial cost absorbs this loss. The argument avoids a second use of Cauchy–Schwarz. [Tuples](Tuples.lean) combines the result with the estimate for exceptional moduli and the low range. It proves all the signed equivalences and the fixed-level implication.

## Theorem 2.2

[PNT](PNT.lean) deduces the prime number theorem with every fixed logarithmic saving from the conductor-one estimate used in [Level](Level.lean). It gives a uniform bound of $3$ in the prime sum approximation for the two intervals in §12. In the Abel integral it is important to keep the factors of the variable $u$ in the estimate of the prime number theorem and $1/u^2$ in the estimate of the derivative. This leaves an integral of $1/u$ and avoids losing the ratio of the two endpoints.

[Average](Average.lean) propagates the estimate through the diagonal term, the sieve weights and the fourth moment of the short sum. [Mass](Mass.lean) uses the explicit formula above to compare the zero sum with the prime polynomial. It yields the uniform covariance estimate, the positive proportion of large values and both bounds for the absolute tuple sum. The estimates for the asymptotic large sieve and those for the count of zeros with multiplicity are shared by the two proofs.

## Running the checks

From the repository root with Lean and Mathlib 4.37.1 run

~~~sh
lake exe cache get
lake build Direct
python3 scripts/direct.py
~~~

The [audit](../scripts/direct.py) checks axioms and traverses references in the compiled proofs and definitions from the project, the adapted Bombieri–Vinogradov proof and the prime variance dependency. Importing a module for definitions can bring unrelated facts into the environment. The check follows the actual proof terms, including transitive references. The only permitted axioms are `propext`, `Classical.choice` and `Quot.sound`.

[WindowSolution](../WindowSolution.lean) uses these proofs for the original criteria, the example and all the analytic estimates that previously relied on the proof of nonvanishing. The credits and Apache 2.0 licence from the main project apply. The [additional credits](../THIRD_PARTY/goldbach-lean/NOTICE) cover the work of Steve Hubbard and the PrimeNumberTheoremAnd contributors. OpenAI Codex (GPT-6) developed and checked the supplemental proofs under the direction of Brice Pouly.
