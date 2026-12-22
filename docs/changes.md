# Changes of proof and scope

The reference is [version 1](https://doi.org/10.5281/zenodo.25484619). This file records differences from the printed arguments and refinements obtained in Lean.

The 29 proofs in [WindowSolution](../WindowSolution.lean) do not use Dirichlet GRH. We retained earlier proofs under `Windows` to allow a comparison of the two arguments. The [account of the direct proofs](../Direct/README.md) lists the separate steps and the imported results, with instructions for checking the proof terms.

## Scales

The finite grid is a finset of real numbers obtained from an integer interval. The lemma `mem_grid` recovers the definition in §1. The proof of positivity of the shift uses the elementary lower bound h ≥ b/2. The exact budget Q Xᵇ = X exp(−L^(1/3)) separates the savings in the modulus sum from the transform estimates.

## Scope of the main assertions

The same height must be used for every modulus. Moving a supremum in the residue class sum past this height is not assumed. The estimate for the sum with signs in Theorem 2.1 remains a conjecture.

## Proposition 13.1

The proof in [Strip](../Windows/Strip.lean) obtains a finite majorization for independent logarithmic bounds on the two edges. In the half-plane, a displacement η > 0 of two logarithms makes the analytic majorant regular on the closed strip. Phragmén–Lindelöf applies for each η. We take η to zero before shrinking the enlarged boundary interval to its original length. The argument works when the transform vanishes.

[Width](../Windows/Width.lean) gives an interpolation between the two conclusions. A left tail bound with exponent b − a + ε, a ≥ 0, and the original right tail imply

    (1 + a) · (2/π) arctan(exp(−πT)) ≤ b/2 + 2ε.

Thus the lower limit is at least log cot(πb/(4(1+a)))/π. Taking a = 0 and a = b+1 gives exactly the two published bounds. The lower limit is written using eventual lower bounds and includes widths tending to infinity. The interpolation is a consequence of the same harmonic measure calculation.

## Lemma 7.2 and the diagonal

[LocalCount](../Windows/LocalCount.lean) combines the uniform zero count for Dirichlet characters with the Riemann zeta count at conductor one. It enlarges the half-open intervals on the left so that any zero at either endpoint of the **closed** window is included. Each distinct zero is counted with its analytic order of vanishing.

[Dyadic](../Direct/Dyadic.lean) proves Lemma 7.2 with logarithmic exponent two by a weighted large sieve. It preserves the primitive weight through Parseval, and sums the block norms from the two vertical lines before squaring. [High](../Direct/High.lean) sums this bound over dyadic shells. [Diagonal](../Direct/Diagonal.lean) uses it above the smaller cutoff. Below that cutoff Parseval reduces the diagonal loss to a bound for the maximum over residue classes and Proposition 4.1 applies.

An earlier proof in [Line](../Windows/Line.lean) uses `New.zeros_on_line New.grh` from the pinned library. On the critical line the transform has absolute value at most one. For q ≤ X and |t| ≤ X/2 one therefore has |Z| ≤ C_b L. For any subset S in that range the weighted diagonal is at most C'_b |S| L². This gives another proof of Lemma 7.2.

[The earlier diagonal argument](../Windows/Diagonal.lean) proves both directions of the equivalence between the distinct-character test and the complete square. The same t is used for every modulus. The two maxima over classes can occur at different classes. This step does not establish equivalence with the prime-counting conjecture by itself.

## Divisor estimate of §7

[Divisors](../Windows/Divisors.lean) uses submultiplicativity of the divisor count τ, which follows from factoring each divisor of jk as a product of divisors of j and k. Summing over the τ(n) factorizations of n gives the next harmonic moment from the square of the preceding one. This yields the published exponent 2^(k+1) for the weighted moment of order k. It avoids keeping track of labels on repeated prime factors.

### Transfer of the moments

[Moments](../Windows/Moments.lean) normalizes by √X and proves M(k+1)² ≤ M(k) M(k+2) on every subset at a common height. Once all fixed moments are polynomially bounded, a saving at one positive integer order propagates in either direction by this single inequality. This also handles odd orders. The pointwise bound is proved below.

## Lemma 3.1

* [Denominator](../Windows/Denominator.lean) gives a lower bound 1/2 for the denominator on −1/16 ≤ Re s ≤ 17/16. This contains both lines used in the shift of §6 in the first edition. [Tails](../Windows/Tails.lean) proves the stated tail bound by using sinh(x+y) ≥ sinh(x) exp(y) for y ≥ 0, with h sinh(πT) = 4.
* [Weight](../Windows/Weight.lean) moves the inverse Mellin integral and differentiates it under the integral sign. The estimates are uniform for every logarithmic coordinate v.
* For any fixed derivative order, [Scaled](../Windows/Scaled.lean) actually proves exponential decay in |w| = |v − Ldσ| / √L. Move the contour by ±1/√L, choosing the sign of w. The factor exp(−|w|) comes out of the inverse integral. The linear part of the logarithm has already been removed, so this displacement costs only a bounded factor. [PowerDecay](../Windows/PowerDecay.lean) groups the remaining factors into a fixed number of blocks and applies Bernoulli's inequality.
* [Taylor](../Windows/Taylor.lean) computes the order of vanishing of the difference from a Gaussian after clearing the denominator. This avoids choosing a logarithm branch. [Central](../Windows/Central.lean) telescopes the difference of the L-th powers with an integrable majorant on the full real line. The error is uniform and saves one full power of L at 1/2.

Here `width L` denotes √L and `T b` the half-width of the spectral window. The explicit variant with exponential tails is `profile_exp`.

## Lemma 6.1

* [DirSeries](../Windows/DirSeries.lean) evaluates the right-hand integral by absolute convergence. [Residues](../Windows/Residues.lean) applies a weighted argument principle to the uncompleted L-function, keeping the pole at one with its sign.
* [Direct.Explicit](../Direct/Explicit.lean) uses the printed contour at Re s = −1/25. Moving the gamma factor by two gives a bound for the logarithmic derivative on that line by reflection to 26/25. The denominator of the transform has norm at least 49/50. The contour includes a simple zero at zero for primitive even characters of conductor greater than one. There is a pole at one for conductor one.
* In an alternative proof the chosen left side is Re s = 1/(L+4). This avoids a residue at zero. There the reciprocal denominator has norm at most one, and X^(1/(L+4)) ≤ e. This simplification uses the imported nonvanishing theorem. [Reflection](../Windows/Reflection.lean) reflects to the right of the critical line. A single application of the recurrence for the logarithmic derivative of Γ costs O(L). [LeftLog](../Windows/LeftLog.lean) uses the imported nonvanishing proof and keeps track of the difference between the logarithmic derivatives with and without a pole removed.
* In the alternative proof, [Heights](../Windows/Heights.lean) chooses a sequence avoiding zeros on both horizontal sides, at fixed conductor. The polynomial bound there is sufficient because of exponential decay. [BoxLimit](../Windows/BoxLimit.lean) passes to the limit. [ResidueTail](../Windows/ResidueTail.lean) bounds the sum outside the closed common window by O_b(L), uniformly over all finite subsets.
* Both [the direct proof](../Direct/Explicit.lean) and [the alternative proof](../Windows/Explicit.lean) give an error O_b(Xᵇ(L + |t|)) for all positive integers L and q ≤ X, |t| ≤ X. In particular the power of L in the stated range can be taken to be max(1,B)+1 with leading constant one for sufficiently large L.

## §§4, 6 and 7. Pointwise bounds and induction

[Cut](../Windows/Cut.lean) truncates the n-sum at X^1000, with total error at most one for sufficiently large L, uniformly after multiplication by any coefficients of norm at most one. Half of the excess of the right contour over 1 pays for this truncation. The exponent is chosen for convenience.

* For [ProgressionSum](../Windows/ProgressionSum.lean), n ↦ ⌊n/q⌋ is injective on each residue class. The zero index costs the bound at σ = 0. The positive indices cost the bound at σ = 1 times one harmonic sum. [Trivial](../Windows/Trivial.lean) also uses q/φ(q) ≤ ∑_{r|q} 1/φ(r) from ∑_{r|q} φ(r) = q and supermultiplicativity. This gives q times the maximum weighted discrepancy at most X L^5 for q ≤ Q, uniformly for **all** real heights.
* [Induction](../Windows/Induction.lean) keeps a fixed reduced class while inverting the divisor sum, then takes the maximum. The formula includes all lifts from conductor one. [Lift](../Windows/Lift.lean) uses the bound on excluded prime powers proved for the previous variance paper. Up to x every relevant power divides q^⌊log x/log 2⌋, whose full divisor sum of Λ is at most (log x/log 2) log q.
* [Transfer](../Direct/Transfer.lean) proves both implications between weighted errors and primitive first moments on every initial interval up to Q. The harmonic cost in this proof is bounded by (1 + log X)², sufficient here. The bound required by [Moments](../Windows/Moments.lean) is now discharged. The pair test and the weighted test are equivalent at each fixed b.

## Proposition 4.1

[Centred](../Windows/Centred.lean) uses cₐ(n) = Λ(n)(1_{n ≡ a} − 1/φ(q)). In a sharp interval the change of main term costs the error at conductor one divided by φ(q). For the weighted sums [CentreTest](../Windows/CentreTest.lean) proves that the original estimate is equivalent to its centred, finitely truncated version. The conductor-one estimate here comes from §6 and the uniform zero count. In the formal argument §6 therefore precedes §4.

[Abel](../Windows/Abel.lean) applies a finite summation identity. The endpoint and the first differences are bounded together by [Sample](../Windows/Sample.lean). A saving comes from the fixed level of distribution above X^(1+2d/3). Below this point, [Budget](../Windows/Budget.lean) separates the first integer in a progression from the part proportional to the length of the interval. Use the profile at 0 for the former and the tail of the profile at 1 for the latter.

[Forward](../Direct/Forward.lean) takes the sharp level 1 − b under Elliott–Halberstam, and (1/2 + d/4)/(1 + 2d/3) in the unconditional range. The latter is strictly less than 1/2. [Level](../Direct/Level.lean) proves the maximum over the sharp cutoff at all levels strictly below 1/2 by the classical Bombieri–Vinogradov theorem. It relies on an [adaptation of the proof by Steve Hubbard and contributors](../THIRD_PARTY/goldbach-lean/CHANGES.md). [SharpBridge](../Windows/SharpBridge.lean) gives a separate proof via a stronger nonvanishing input.

## Proposition 5.1 and Theorem 1.1

The converse admits a finite argument at **one scale**. Take L = ⌊log x/(1+d)⌋, so Y ≤ x ≤ e² Y. The following steps replace dyadic subdivision, smooth periodization and the infinite Fourier series.

1. In w = log(n/Y) apply a lower ramp of width one starting at −√L. Use a linear upper ramp of width Y/L^D in n, ending at the chosen endpoint. [Edges](../Windows/Edges.lean) charges at most two short intervals to each class. Their combined error is small even when the endpoint depends on q.
2. On the whole support, −√L ≤ w ≤ 2. The normal approximation at σ = 1 gives a lower bound 1/L for the modulus of the profile at Ld + w. [Divide](../Windows/Divide.lean) uses it to form a bounded Lipschitz multiplier. Its norm and Lipschitz constant cost fixed powers of L. The two ramps require no higher derivatives.
3. [Kernels](../Windows/Kernels.lean) and [Interpolate](../Windows/Interpolate.lean) use M roots of unity. Squared normalized geometric sums give nonnegative weights of total one with weighted mean squared chord length at most 4/M. This is a finite Fejér approximation. [Angles](../Windows/Angles.lean) transfers it to |w| ≤ L. For any required power saving one can choose M polynomial in L.
4. The frequencies are (i−j)/L with 0 ≤ i,j < M. [TrigTest](../Windows/TrigTest.lean) bounds the coefficients independently of the endpoint before invoking the weighted estimate. The height is common to the entire sum over q. For |w| > L use the profile at 1 for the tail and the profile at 0 for the first term in a class.
5. [ScaleSharp](../Windows/ScaleSharp.lean) restores the prime number theorem error at conductor one. [Reverse](../Windows/Reverse.lean) proves the stated estimate for every θ < (1−b)/(1+d). The function y(q) may be chosen separately for every modulus. This is the formulation by arbitrary choices of the endpoints, which also handles a supremum that is not attained.

[Pairs](../Direct/Pairs.lean) proves both implications, the version along any admissible sequence tending to zero, and the equivalent formulation that the estimate hold for arbitrarily small positive b. None of these implications proves the conjectural cancellation of the signed sum.

## §8. One or several cosets

The finite Fourier argument applies to the character group of a finite commutative monoid, with the size of its group of units in the depth bound. This includes the abelian group in the statement and directly handles `ZMod q`. For a single coset, `one_coset` uses no combinatorial factor. For unions, `coset_union_induct` proves bounds for the covered and uncovered parts simultaneously, by Pascal's identity and divisibility of the orders at proper intersections. The covered part never needs a bound on the ambient group. This also covers the empty family and duplicate cosets may be discarded by monotonicity of the binomial sum.

## §9. Character relations

`PowerKernel` bounds the fibres of all nonzero signed powers through the structure theorem for finite abelian groups. `Relations.free_iff` (declaration `EHWindow.free_iff`) identifies the complement of the union with the strict conductor tests. `Slots r` uses two ordered copies of `Fin r`. Primitivity is imposed by zeroing the coefficients, which accounts for tuples with any imprimitive entry even when the forbidden family is empty. `excluded_max` controls the difference of the two maxima with the exact finite cost before any asymptotic simplification.

## §9. Exceptional moduli

The proof of `exceptional_sum` uses no prime Euler product. If $n=d^2m$ with $m$ squarefree and $c=(\log 2)/4$, then $e^{c\Omega(n)}\le\sqrt d\,\tau(m)$. Hence the harmonic sum of this exponential weight up to $X$ is at most $\zeta(3/2)(1+\log X)^2$. The weight and its logarithmic exponent differ from the Mertens estimate in §9.1. Both give the required saving for every fixed power of $L$. The shift $p-1$ is handled by a witness for each bad modulus and the exact identity
$\Omega(\varphi(q))+\omega(q)=\Omega(q)+\sum_{p\mid q}\Omega(p-1)$.
A second application of Cauchy's inequality gives the negligible primitive moment.

## Theorem 2.1. Range of exponents

`cost_exponential` gives any fixed exponential coefficient strictly below $1/2$ in place of $1/3$, absorbing any fixed power of the divisor count in the estimate. [Exclusion](../Direct/Exclusion.lean) uses $V_q \le \sqrt{q}(1+V_q^2/q)$ and the bound in [High](../Direct/High.lean) to sum the cost of the exclusions. This saves an application of Cauchy's inequality. The earlier pointwise estimate on the critical line also suffices.

The equivalence itself holds for **all** $0<\alpha<\theta$ and each fixed positive integer $r$. The restriction $\theta<1$ in the paper guarantees that the conductor cutoff grows and removes repetitions and characters of small order. When $\theta\ge1$ the cutoff on the retained range is below one and the test keeps all primitive tuples. Theorems `many_sufficient` and `many_sequence` also cover the maximum over sharp endpoints and the sequence version. `many_often` only requires such tests arbitrarily close to zero.

## §11. Projection and complete periods

`Projection.project` (declaration `EHWindow.Sieve.project`) uses the Hilbert space orthogonal projection on each block. Orthogonality to each rational phase implies cancellation on every residue class with a permitted modulus. The nested argument uses the orthogonality of the finer residual on coarser blocks. A complete period of a nonconstant rational phase sums to zero. This bounds the Gram error by the product of the number of frequencies and the square of the maximum denominator, including on translated blocks.

## Lemma 11.2. An alternate local sieve

On the rough squarefree denominators we use $\mu(r)/r$ instead of $\mu(r)/\varphi(r)$. At primes above $Z$ the resulting multiplier is $W=\sum 1/r$ over these denominators. Its squared coefficient mass is at most $W$. The lower bound for $W$ follows from the squarefree decomposition, splitting off the small prime factors, and a first logarithmic moment estimate for the smooth part. In particular no asymptotic formula for a prime product is needed.

After shifting, the frequencies remain distinct modulo one. A complete-period Gram bound suffices since $2(DZ)^4\le H$ in the parameter range. The proof makes the constant $2400\,\zeta(2)$ explicit and works for any integral scale $P$ and compatible block lengths, without a dyadic restriction.

## §10. Additive expansion

`Sieve.relative_exact` gives the coefficient at conductor $c\ell$ by Möbius inversion. If the two parameters share a prime, removing one factor of that prime leaves the totient ratio unchanged and removes no coprime divisor. Summation over the sharp band gives a uniform bound of two. After the additive sieve from the pinned library, `Sieve.bigK_op` bounds the off-diagonal form by $66Q^2$ times the two Euclidean norms when $1\le M\le Q^2$. The operator estimates are expressed as inequalities on all pairs of complex input vectors.

## Lemma 11.1. Quantitative compression

Partial summation over the exact additive denominators gives the factor $28M/D+8Q/K$ for the weighted sample products. This avoids organizing the denominators in dyadic intervals. In units of $Q^2/P$, the high-index part costs at most 109, truncating the totient costs 6, and the block approximation costs 150. The frozen matrix annihilates each residual vector by residue-class orthogonality. Thus `residual_bound` has constant 265 with one input in the orthogonal complement. `compression_diff` gives constant 1060 for arbitrary inputs and includes the difference of two nested compressions.

## Theorem 10.1. From compression to the asymptotic formula

The admissible starting point $P=\lceil 2+2N/Q\rceil$ allows a direct recursion. Double this integer until the next level would violate $P^{100}\le Q$. [Telescope](../Windows/Telescope.lean) pays for all subsequent differences and the terminal error from the single bound $(106000+2120\,C_0)\log(8P)/P$, where $C_0=2400\,\zeta(2)$. This gives the logarithm in the theorem uniformly up to $Q^{1.001}$.

[PrimitiveKernel](../Windows/PrimitiveKernel.lean) expands the exact character sum, including the zero at a nonunit. For distinct primes $m,n$ the divisor $d$ of $|m-n|$ is prime to both. Counting the excluded multiples of $m$ or $n$ in $k$ at fixed $d$ bounds the error per entry by $(Q/m+Q/n)\tau(|m-n|)$. This alternative estimate combines with the treatment of small primes in one sum of squares. A mean bound for $\tau^2$ suffices. [ErrorNorm](../Windows/ErrorNorm.lean) gives $Q^{1.9}$ for their combined operator norm, for sufficiently large $Q$.

[PrimeForms](../Windows/PrimeForms.lean) proves the estimate directly for pairs of complex vectors, on any subset of the primes up to the stated real length. [AsymptoticSieve](../Windows/AsymptoticSieve.lean) specializes it to (10.1), with the exact diagonal and an absolute constant.

## Diagonal average (10.2)

[QuadCount](../Windows/QuadCount.lean) starts with the exact sum of the integers and applies the same estimate twice, first to the totient and then to the number of primitive characters. Each application of Möbius inversion divides the main term by $\zeta(2)$ and costs at most one logarithm. The inverse zeta factor follows from Mathlib's L-series identity with a separate elementary bound on the tail. For every $Q\ge2$, [BandCount](../Windows/BandCount.lean) gives an explicit error $1/p+10(1+\log Q)^2/Q$ after division by $Q^2$.

## §12. Summation over primes

The proof of [PNT](../Direct/PNT.lean) treats every pair of real endpoints in $[R X^{-1/10000},R X^{1/10000}]$. The interval is open on the left and closed on the right. After one logarithm is removed, Abel summation and continuous integration by parts compare the remaining oscillating Gaussian weight with its integral. The estimate for $\psi(x)-x$ comes from the conductor-one case of the Bombieri–Vinogradov estimate in §4. The estimate for $\psi-\vartheta$ is in Mathlib.

After the exact change of variable, the first absolute moment of a Gaussian bounds both the linear term in $z$ and the cost of extending the integral to the real line. [NormalAverage](../Windows/NormalAverage.lean) gives a uniform bounded error for all polynomially bounded frequencies and also evaluates the short integral on $(-2,-1]$. The endpoint convention on this auxiliary test differs from the open interval in the paper. It has no effect on the limiting integral.

## §12. Gaussian covariance on the coefficient side

The Fourier integral on the real line gives the Gaussian with frequency $\sqrt{L}(t-s)$ and coefficient $(1-b)/(2\sqrt{\pi\nu})$. [NormalCovariance](../Windows/NormalCovariance.lean) proves this calculation and the positive short-test main term before averaging over characters. [Envelope](../Windows/Envelope.lean) uses one broader Gaussian to control all the tails. Its total squared-coefficient budget is $O_b(\sqrt{L})$. Restriction to $|z|\ge j$ gains a factor $e^{-2j}$.

## §12. Summing only one sequence of errors

For $j=0,\ldots,L$, take the primes in the central interval satisfying $z_p\le j$. The initial segment ends at $R$. At the next step the change of a bilinear form is the sum of two bilinear forms, each involving one input supported on the newly added segment. The envelope gains $e^{-j}$ on that input. The large sieve costs $O_b((j+4)/\sqrt{L})$ and the two norms together cost $O_b(\sqrt{L})$ before that gain. [HeightTelescope](../Windows/HeightTelescope.lean) sums the increments by $2(j+5)e^{-j}$. This replaces the double sum over pairs of bands in §12.

[AverageDiagonal](../Windows/AverageDiagonal.lean) then replaces the diagonal by its density. [PrimeProfiles](../Windows/PrimeProfiles.lean) proves both averaged correlations for the Gaussian sums, uniformly for the full range of heights and with no grid restriction.

## §12. Replacing the varying profile before the bilinear estimate

[ExactCoeff](../Windows/ExactCoeff.lean) checks the sign and the phase of the coefficients in (12.1). On $n\le X^{1.3}$, we first replace the normalized profile by its Gaussian. The uniform error $O_b(1/L)$ suffices because the elementary divisor identity $\log n=\sum_{d\mid n}\Lambda(d)$ gives $\sum_{n\le Y}\Lambda(n)/n\le 2\log Y$. The resulting squared error on coefficients is $O_b(1/L)$. The Gaussian tail outside the fixed power interval is exponentially small. Mathlib's estimate for $\psi-\vartheta$ controls all proper prime powers together. The ordinary multiplicative large sieve gives [BufferEnergy](../Windows/BufferEnergy.lean) for arbitrary real heights.

## §12. Transfer to the zero sums

For $X^{1.3}<n\le X^{1000}$ we split at the integer values of $\log n$. The profile on the line one and the ordinary large sieve give exponential savings even after summing the norms trivially over $O(L)$ sets. Together with [the zero energy estimate](../Direct/Mass.lean) this gives a mean square error $O_b(1/L)$ between the finite Gaussian sum and $-e^{-ibLt}Z_\chi(t)$, after division by $Q^2$. The full covariance follows by Cauchy's inequality. [Mass](../Direct/Mass.lean) checks the constant $3(1-b)/(16\zeta(2)^2\sqrt{\pi\nu})$, the exponent $-\nu L(t-s)^2/4$ and the short-test correlation. The constants in the final errors can be fixed before the height exponent $B$. The threshold for $L$ can still depend on $B$.

## §12. Counting the large values directly

The square of the short test has length at most $Q^2$. [ShortFourth](../Windows/ShortFourth.lean) uses the product expansion from the pinned library with the sharper multiplicity of at most two ordered prime pairs. This gives a fourth-moment constant of 64 times the square of the coefficient budget.

[LargeValues](../Windows/LargeValues.lean) splits the mixed moment at $aL^{1/4}$. The small values contribute at most $a\sqrt C Q^2\sqrt L$ by Cauchy's inequality. On the remaining set, two applications of the same inequality bound the fourth power of the contribution in terms of its cardinality. This gives the positive proportion directly, with no interpolation step. [ZeroCount](../Windows/ZeroCount.lean) takes the same positive constant in both inequalities before fixing $B$.

## Theorem 2.2. Products that survive

[RichModuli](../Windows/RichModuli.lean) removes the exceptional moduli and keeps at least $aQ/2$ moduli with at least $aQ/4$ large values each. In [TupleCount](../Windows/TupleCount.lean) the constant coefficient 1 in Lemma 8.1 counts the entire forbidden union. The bound $q^{2r-1}\sqrt X$ for large $L$ suffices, since $\sqrt X=o(Q)$. This uses the same cost estimate as the signed sum and gives a weaker intermediate bound than the direct fibre count in the paper. At least $(a/4)^{2r}Q^{2r}/2$ ordered tuples of large values survive at each of these moduli.

[Mass](../Direct/Mass.lean) proves the stated lower bound with constant $(a/2)(a/4)^{2r}a^{2r}/2$. For $r=1$ the unrestricted pair sum is bounded by the energy after division by the totient. This also handles the upper bound without assumptions on the exclusion parameters.

## Implied constants and the endpoint supremum

[ImpliedConstants](../Windows/ImpliedConstants.lean) and [Printed](../Windows/Printed.lean) restore explicit existential constants for each positive pair of exponents, with the height chosen after the constant. The change to a coefficient of one in the proofs is justified by asking for one more power.

[Supremum](../Windows/Supremum.lean) proves that a bound uniform in independently chosen upper endpoints is equivalent to the same bound on the sum of the actual suprema. Section 1 uses the supremum. The word “maximum” in §5 should be read in this sense. For example, at conductor one and $x=2$, the magnitudes for $u<2$ approach 2 while at 2 the value is $2-\log 2$. The distinction does not change the estimate.

## Sharpness of the strip estimate in §13

The lower bounds in the paper have converses for the analytic class of Proposition 13.1. This supplement does not assert that a family at the limiting width has the Mellin estimates needed for Theorems 1.1 and 2.1.

At a fixed half-width $T>0$, put a logarithmic ceiling $c_j+p_j$ on edge $j$, with ceiling $c_j$ when $|u|\ge T$ and $p_j\ge0$. [Extremal](../Windows/Extremal.lean) proves that the least upper bound of $|G(1/2)|$ for bounded holomorphic functions continuous up to the edges is

$$
\exp\left(\frac{c_0+c_1+p_0+p_1}{2}-(p_0+p_1)\frac{2}{\pi}\arctan(e^{-\pi T})\right).
$$

For the lower approximation, [InnerArc](../Windows/InnerArc.lean) shrinks the two intervals to $[-U,U]$, $0<U<T$, before moving the logarithms. A constant subtraction makes the leakage nonpositive on the other edge and on the two tails. Sending the displacement to zero, then $U$ up to $T$, gives the value above as a supremum. Attainment is unnecessary.

In particular, for left tail $X^{b-a}$, $a\ge0$, and right tail $X^{-1}$, the necessary and sufficient condition on a prescribed family of half-widths is

$$
\liminf_{X\to\infty} T_X \ge \pi^{-1}\log\cot\!\left(\frac{\pi b}{4(1+a)}\right).
$$

The sufficiency proof enforces the exact ceilings $X^b,1$ on the edges, including the stated gains on both tails. At the centre, a factor $e^{-1}$ below the supremum suffices. For fixed width at the threshold the central value may have modulus as close to one as desired. The choices $a=0$ and $a=b+1$ settle both lower bounds in §13. No priority claim is made.

## Phases, lengths and the numerical illustration

[CriticalFormula](../Windows/CriticalFormula.lean) checks (1.4) for a point on the critical line. It proves finiteness of the closed window with positive multiplicities and a linear bound on the number of terms, valid on the full polynomial height interval. The tests themselves still sum over the open critical strip.

[Lengths](../Windows/Lengths.lean) evaluates the constant terms after subtracting $\log(1/b)/\pi$ from the half-widths. The limit for $T$ in (1.1) is $\log(16)/\pi$. For the two lower bounds of §13 the limits are $\log(4/\pi)/\pi$ and $\log(8/\pi)/\pi$.

[Example](../Windows/Example.lean) checks the decimal claims in §1 by rational bounds for $\pi$ and Taylor estimates. At $b=1/100$ the half-width is below $2.35$, the exponent $d$ lies between $0.005747$ and $0.005748$, and the limiting level is strictly between $0.984342$ and $0.984343$. The conclusion at level $0.98434$ requires the signed pair estimate at this $b$.

## The exclusions at each conductor

[Distinct](../Windows/Distinct.lean) checks that for $\theta<1$ and all sufficiently large $L$, no character can occur twice or have order at most $\exp(L^\alpha)$. For $\theta\ge1$ the cutoff can fall below one, so this conclusion should not be inferred from the wider range of the formal equivalence.

[Fibres](../Windows/Fibres.lean) gives an additional proof of the direct count in §12, using the number of choices in a fibre. If $0<\alpha<\theta$, $c<1$ and $r\ge1$, then at every regular $q\ge3$ the number of tuples removed by relations is at most $q^{2r-2} X\exp(-c L^\theta)$ for sufficiently large $L$. At a retained prime conductor there are initially $(q-2)^{2r}$ primitive tuples. Between $q^{2r}/2^{2r+1}$ and $q^{2r}$ survive, covering the pair example at the end of §13.

## §3. Recovering the Mellin transform

[MellinIdentity](../Windows/MellinIdentity.lean) checks both directions of (3.3) and the display immediately following it. The inverse transform is independent of the vertical line. For the forward direction, one can move $1/50$ in either direction at every $\sigma \in [-1/25,1+1/100]$. This gives an integrable exponential majorant for the logarithmic profile on that line. Fourier inversion then gives the stated Mellin transform of $W_t$, including the two endpoints. Nonvanishing of the right side rules out a divergent integral under Lean's integral convention.

## The projection in §11 and the first comparison

The first [preflight](https://github.com/Vulkin-prog/elliott-halberstam-windows-lean/actions/runs/51142375985) compiled both files. Comparator found a difference in `CommonWindow.space._proof_4`. Lean used different paths to the normed ring structure on the complex numbers in the two import environments. The type and value of the subspace definition agreed. The values of three generated closure proofs differed.

The public definition now uses the complex span of the restricted phases. [Span](../Windows/Span.lean) proves equality with the submodule presented by coefficients and equality of the resulting projections. The frequency set, blocks, operator and estimates are unchanged. [Constants](../scripts/Constants.lean) checks both the exported declarations and their full local versions. It compares all types and the values of definitions and generated auxiliary theorems, excluding the bodies of the selected statements.
