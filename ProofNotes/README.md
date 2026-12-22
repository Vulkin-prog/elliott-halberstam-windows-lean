# Supplementary proofs for the common window criterion

These proofs accompany and extend the [first edition](https://doi.org/10.5281/zenodo.25484619) on the `proof-notes` branch. They are separate from the [29 statements at 4efb3b7](https://github.com/Vulkin-prog/elliott-halberstam-windows-lean/blob/4efb3b705af54850a096b06076dcd656c5898155/WindowChallenge.lean). This branch changes neither the statement file nor its solutions.

## Which conclusions change?

Keep the Mellin transform $F$, level, conductor cutoff, grid, weights, signed products and order of all maxima. Change only the half-width in the definition of $Z_\chi(t)$. Set $h=e^{b/2}-1$ as before and write

$$
T_{\rm strip}=\frac1\pi\operatorname{arsinh}\frac{\sqrt{e^{2(1-b)}-1}}{h},
\qquad
T_{\rm line}=\frac1\pi\operatorname{arcosh}\frac{e^{(1-b)/2}-1}{h}.
$$

For every $0<b<1/4$ we have $0<T_{\rm line}<T_{\rm strip}<T$. The equivalences of Theorems 1.1 and 2.1 hold throughout $[T_{\rm line},T]$, with the width fixed at each $b$ and common to all characters. The same is true along sequences of parameters tending to zero. A test at one fixed $b$ still implies every level strictly below $(1-b)/(1+d)$, with the endpoint supremum taken separately at each modulus.

Theorem 2.2 also holds throughout this interval of radii. Its covariance retains the same coefficient and Gaussian exponent. The large-values conclusion and both estimates for the absolute tuple mass hold with the same order of quantifiers.

At $b=0.01$ the half-widths satisfy $2.197<T_{\rm strip}<2.198$ and $1.764<T_{\rm line}<1.765$. The strip argument gives a full interval shorter than $4.396$, and the result using the location of zeros gives length below $3.53$, at the same example level $0.98434$. In each case **the signed estimate is open**.

The limits after subtracting $\log(1/b)/\pi$ from the half-width are

| Half-width | Constant term |
|---|---|
| Original | $\log(16)/\pi$ |
| Strip | $\log(4\sqrt{e^2-1})/\pi$ |
| Line | $\log(4(\sqrt e-1))/\pi$ |

## Why the shorter windows suffice

Write $s=\rho-it$ and $\beta=\Re\rho$. The modulus of the contribution of a single zero, per unit of multiplicity, is exactly

$$
\frac{X^b}{\sqrt X}
\left(\frac{e^{(1-b)\beta}}{|1+h\sin(\pi s)|}\right)^L.
$$

On the entire closed strip the denominator squared is at least $1+h^2\sinh^2(\pi\Im s)$. For $|\Im s|\ge T_{\rm strip}$ the denominator is therefore at least $e^{1-b}$. On the central line the denominator is $1+h\cosh(\pi\Im s)$, so $|\Im s|\ge T_{\rm line}$ suffices there. The latter use for all nontrivial zeros relies on the imported proof of Dirichlet nonvanishing `New.grh`.

Only zeros already in the original window are removed. Their number with multiplicity is $O_b(L)$ in the height range. Thus each character sum changes by $O_b(LX^b/\sqrt X)$. Even after summation over the primitive characters of any one modulus the error is bounded by

$$
O_b(LQX^b/\sqrt X)=O_b(\sqrt X\,L e^{-L^{1/3}}).
$$

This saves any fixed power of $L$, uniformly in both height and class. For each positive integer $r$ the inequality $u^{2r}\le 2^{2r}(v^{2r}+|u-v|^{2r})$ and its reverse with $u,v$ exchanged transfer the complete moment estimates on arbitrary subsets. The diagonal remains negligible by the original diagonal estimate and the same two-term bound for each character. Removing it transfers the signed pair criterion.

For Theorem 2.1 the Fourier maximum satisfies the original bound up to a further power of $L$. Put $V_q^2=\sum_\chi^*|Z_\chi|^2$ for the original sum. Once the perturbation per character is at most one, the second norm after shortening is at most $2\sqrt q(1+V_q^2/q)$. By [the dyadic large sieve](../Direct/Dyadic.lean) the factors $1+V_q^2/q$ have a sum bounded by $L^5$ over the retained moduli with weights $1/\varphi(q)$. The exponential saving in §9 absorbs this loss. The union of subgroups is unchanged.

For Theorem 2.2 the perturbation has squared norm $O_b(Q^2/\sqrt L)$ on the character band. Cauchy–Schwarz against the original squared norm $O_b(Q^2\sqrt L)$ costs $O_b(1)$ in the normalised covariance. Every old large value still qualifies after halving the positive threshold. To bound the absolute mass from below it suffices to use tuples formed from those large values that also pass the exclusions. For the upper bound at $r=1$, the new second moment suffices.

There are stronger **error estimates** available with the proved location of zeros. Both sums then have modulus $O_b(L)$. Telescoping products transfers the saving in the perturbation to each pair of heights and each fixed tuple. There are at most $Q^2$ characters in the band and at most $\varphi(q)^{2r}$ primitive tuples at each modulus. Thus the changes in the normalised covariance and the absolute tuple mass are respectively $O_{b,A}(L^{-A})$ and $O_{b,r,A}(Q^{2r}L^{-A})$ for each fixed $A$, uniform for $|t|,|s|\le X/2$. These last comparisons are separate from the direct proofs on the strip.

Proposition 13.1 concerns a uniform bound for $F$ itself at and beyond the cutoff. Here it is enough to bound $X^{\rho-1/2}F(\rho-it)$ at discarded zeros. In particular the line result imposes no small-tail condition on either boundary. It gives no claim of optimality for the zero criterion.

## Exact cost of discarding one point

Fix $0\le H<U$, $L\ge1$ and a height $t$. For $H<|\Im \rho-t|\le U$ consider the inequality

$$
\big|X^{\rho-1/2} F(\rho-it)\big| \le M X^{b-1/2}.
$$

Over all points of the open strip, or all points of its central line, respectively, the least possible $M$ is $R(H)^L$ with

$$
R_{\rm strip}(H)=\frac{e^{1-b}}{\sqrt{1+h^2\sinh^2(\pi H)}},
\qquad R_{\rm line}(H)=\frac{e^{(1-b)/2}}{1+h\cosh(\pi H)}.
$$

In the strip the worst value is approached by taking $\Re\rho=1-\delta$ and $\Im\rho=t+H+\delta$ as $\delta\downarrow0$. This limit matters because the new endpoints are retained and $\Re\rho=1$ lies outside the open strip. On the line we take $\Re\rho=1/2$ and the same ordinates. These limits work with any strict outer margin $U-H>0$.

Thus a multiplier of one is possible exactly when $H$ is at least the corresponding half-width above. For fixed $H$ the same condition is necessary even if one allows $CL^k$ for some fixed $C>0$ and $k\in\mathbb N$, for all sufficiently large $L$, with arbitrary varying centres. Indeed an exponential of base greater than one outgrows every such polynomial. For a varying $H$ and a specified real $A$, the exact test at each $L$ is $L\log R(H)\le \log C+A\log L$.

These statements concern the cost of the kernel on a continuum. They imply no lower bound for the cost on the actual zeros, where location, sparsity and cancellation may help. All the sharpness proofs here, including the test on the central line, concern points and use no theorem on the location of zeros.

## Prime conductors in the example of §13

Let $N_L$ count primes in $(Q/2,Q]$ that pass the conductor restrictions of Theorem 2.1. In [PrimeBand](PrimeBand.lean) we prove the following estimates for every fixed admissible $b$.

$
\left|N_L \log Q - Q/2\right| \le 5Q/L
\quad\text{for all sufficiently large } L,\qquad
N_L \log Q / Q \longrightarrow 1/2.
$

The result uses Bombieri–Vinogradov at modulus one, the count of excluded moduli in §9 and the logarithmic weights of the primes on this interval. In particular there are eligible prime moduli at **every** sufficiently large scale. For every fixed $r\ge1$ and $0<\alpha<\theta<1$, `prime_witness` gives one such modulus and an admissible tuple of $2r$ distinct primitive characters, each of order greater than $\exp(L^\alpha)$. These conclusions are independent of Dirichlet GRH.

## Reading §§1 and 2

The following checks spell out consequences stated in the introductory discussion. They use the original half-width $T$.

* [Normalisations](Normalisations.lean) differentiates the transform itself. At $1$ the derivative is $dL$, and at $1/2$ it is $-bL$. Adding $\log X$ gives $\log Y$ and $\log R$, respectively. Their difference is $\pi h L$. The second logarithmic derivative on the real axis is $L$ times the variance parameter of §3.
* [Phases](Phases.lean) cancels the leading phase of (1.4) in a pair and proves that rotating the sums as in Theorem 2.2 preserves every balanced product, including for nonreal character values. Reversing all exponents of a relation preserves its conductor.
* [Separation](Separation.lean) gives the limit of (2.5) divided by $\sqrt L$ at varying polynomially bounded heights. When $\sqrt L(t-s)\longrightarrow u$, the limit is $3(1-b)e^{-\nu u^2/4}/(16\zeta(2)^2\sqrt{\pi\nu})$. When $\sqrt L|t-s|\longrightarrow\infty$, it is zero. This describes a mixed second moment.
* [AbsoluteLoss](AbsoluteLoss.lean) proves that the ratio of the absolute mass to $X^r$ eventually exceeds $K X^\delta L^D$ for every $\delta<r(1-2b)$, real $D$ and fixed $K>0$. This holds in the upper half of the band after all exclusions, uniformly for arbitrary choices of reduced classes and heights in the stated range.
* [AbsolutePairs](AbsolutePairs.lean) embeds the surviving ordered pairs in the exact off-diagonal of Theorem 1.1. It deduces the lower bound of §1 over all conductors and proves that putting absolute values around the individual products makes the grid estimate false, even allowing the classes to depend on the height. This leaves the signed test open.

## Real or integer endpoints in §5

For $x\ge0$ and positive $q$, let $S(x,q)$ be the supremum of $|\Delta(y;q,a)|$ over $0\le y\le x$ and all reduced classes. Here $y$ ranges over the reals. Write $M(x,q)$ for the maximum over integers in the same interval. Both have finite formulas.

On $k\le y<k+1$ one has $\Delta(y;q,a)=\Delta(k;q,a)-(y-k)/\varphi(q)$. Put $v_k=\min(x,k+1)$. Then

$$
S(x,q)=\max_{0\le k\le\lfloor x\rfloor}\max_a
\max\left(\Delta(k;q,a),\frac{v_k-k}{\varphi(q)}-\Delta(k;q,a)\right).
$$

The second term comes from a left limit when $v_k=k+1$. [Endpoints](Endpoints.lean) gives this identity in the form of a finite test for $S(x,q)\le C$. If the supremum is attained, it is attained at an integer or at $x$. Both conclusions use the same reduced classes as the main criterion.

[FirstJump](FirstJump.lean) proves that $S(x,1)=2$ for $2\le x<2+\log 2$, and no real endpoint attains this value. Indeed the error equals $-y$ before $2$ and $\log 2-y$ from $2$ up to $3$, excluding $3$. At $x=2+\log 2$ the value $2$ is attained again.

[Rounding](Rounding.lean) shows $M(x,q)\le S(x,q)\le M(x,q)+1/\varphi(q)$. The upper bound follows by taking $k=\lfloor y\rfloor$. On every subset of the moduli up to $U\ge1$ this changes the sum by at most $(1+\log U)^2$. Thus the estimate of Proposition 5.1 is equivalent to its integer version, even though a greatest value over all real endpoints may fail to exist. The comparison works for every fixed nonnegative level.

## Lean proofs

* [Radii](Radii.lean), [Truncation](Truncation.lean) and [Nested](Nested.lean) give the strict ordering, exact kernel identity and per-character estimate. `stable_edge` is independent of `New.grh`.
* [Change](Change.lean), [Powers](Powers.lean) and [Energy](Energy.lean) control the class sum, complete even powers and diagonal.
* [Pairs](Pairs.lean) proves `strip_pairs` and `strip_pairs_along` independently of `New.grh`. The corresponding line result `pairs_line` uses that theorem.
* [SharpCost](SharpCost.lean), [Sharpness](Sharpness.lean) and [OptimalCost](OptimalCost.lean) compute the least multiplier, test polynomial losses and treat real exponents.
* [Decimal](Decimal.lean) and [Savings](Savings.lean) prove the numerical intervals and both limits.
* [Even](Even.lean) proves `strip_tuples`, `strip_tuples_along` and `strip_fixed_tests`. [Removal](Removal.lean) is a coefficient-independent form of the deletion estimate.
* [Covariance](Covariance.lean) and [Mass](Mass.lean) give `strip_theorem_2_2` without a zero location input. The wider range of radii in `theorem_2_2` uses `New.grh` through `stable_line`.

Build with Lean and Mathlib 4.37.1. From the repository root run

~~~sh
lake exe cache get
lake build ProofNotes
python3 scripts/notes.py
~~~

The last command checks the allowed axioms and reports dependency paths for selected proofs. The same credits and Apache 2.0 licence as in the main project apply. OpenAI Codex (GPT-6) developed and checked these supplementary proofs under the direction of Brice Pouly.

## Checking the 29 main statements across every library

[Reach.lean](../scripts/Reach.lean) checks the union of the dependency graphs of the 29 results at [the main revision](https://github.com/Vulkin-prog/elliott-halberstam-windows-lean/tree/4efb3b705af54850a096b06076dcd656c5898155). In an already built checkout of that revision, use `lake env lean --run path/to/Reach.lean`. When using this checkout directly, run

~~~sh
lake build WindowSolution
lake env lean --run scripts/Reach.lean
~~~

The script queues every named reference in the type and value of each declaration reached. It follows Lean's `ConstantInfo.getUsedConstantsAsSet` through Mathlib, Lean's core and other libraries without restricting the module names. It first verifies that the earlier, unselected proof `EHWindow.on_line` actually refers to `New.grh` in this environment. For the 29 proofs in `WindowSolution` the traversal found 81,244 declarations across 2,722 modules and 2,425,000 dependency edges. It did not reach `New.grh` or `sorryAx`. The only reachable axioms were `propext`, `Classical.choice` and `Quot.sound`. The only declaration reached from the modules under `AffineGRH` or `ErdosGRH` was `ErdosGRH.integral_vertical_eq_of_strip`, a contour integral lemma.

The traversal checks which dependencies the given proof terms use. The Lean kernel handles proof checking. The two shorter windows in these notes have their own dependency checks in [notes.py](../scripts/notes.py).
