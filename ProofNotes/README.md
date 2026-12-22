# Shorter windows and the prime conductor example

These proofs extend the [first edition](https://doi.org/10.5281/zenodo.25484619) on the `proof-notes` branch. They are separate from the [29 statements at 4efb3b7](https://github.com/Vulkin-prog/elliott-halberstam-windows-lean/blob/4efb3b705af54850a096b06076dcd656c5898155/WindowChallenge.lean). This branch changes neither the statement file nor its solutions.

## Which conclusions change?

Keep the Mellin transform $F$, level, conductor cutoff, grid, weights, signed products and order of all maxima. Change only the half-width in the definition of $Z_\chi(t)$. Set $h=e^{b/2}-1$ as before and write

$$
T_{\rm strip}=\frac1\pi\operatorname{arsinh}\frac{\sqrt{e^{2(1-b)}-1}}{h},
\qquad
T_{\rm line}=\frac1\pi\operatorname{arcosh}\frac{e^{(1-b)/2}-1}{h}.
$$

For every $0<b<1/4$ we have $0<T_{\rm line}<T_{\rm strip}<T$. The equivalences of Theorems 1.1 and 2.1 hold throughout $[T_{\rm line},T]$, with the width fixed at each $b$ and common to all characters. The same is true along sequences of parameters tending to zero. A test at one fixed $b$ still implies every level strictly below $(1-b)/(1+d)$, with the endpoint supremum taken separately at each modulus.

Theorem 2.2 also holds throughout this interval of radii. Its covariance retains the same coefficient and Gaussian exponent. The large-values conclusion and both estimates for the absolute tuple mass hold with the same order of quantifiers.

At $b=0.01$ the half-widths satisfy $2.197<T_{\rm strip}<2.198$ and $1.764<T_{\rm line}<1.765$. The second gives a full interval shorter than $3.53$ at the same example level $0.98434$. In each case **the signed estimate is open**.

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

For the exclusions in Theorem 2.1, the new Fourier maximum satisfies the same bound up to a further power of $L$, and the second norm is at most $O_b(\sqrt q L)$ using the proved location of the zeros. Apply Lemma 8.1 on the unchanged union of subgroups. The complete moment comparison then gives the equivalence after deletion of the forbidden tuples.

For Theorem 2.2 the change in each zero sum saves every power of $L$. Both sums have modulus $O_b(L)$. Telescoping products transfers this saving to each pair of heights and each fixed tuple. There are at most $Q^2$ characters in the band. At a modulus $q$ there are at most $\varphi(q)^{2r}$ primitive tuples before exclusions. Thus the changes in the normalised covariance and the absolute tuple mass are respectively $O_{b,A}(L^{-A})$ and $O_{b,r,A}(Q^{2r}L^{-A})$ for each fixed $A$, uniform for $|t|,|s|\le X/2$. Every old large value still qualifies after halving the positive threshold.

Proposition 13.1 concerns a uniform bound for $F$ itself at and beyond the cutoff. Here it is enough to bound $X^{\rho-1/2}F(\rho-it)$ at discarded zeros. In particular the line result imposes no small-tail condition on either boundary. It gives no claim of optimality for the zero criterion.

## Prime conductors in the example of §13

Let $N_L$ count primes in $(Q/2,Q]$ that pass the conductor restrictions of Theorem 2.1. In [PrimeBand](PrimeBand.lean) we prove the following estimates for every fixed admissible $b$.

$
\left|N_L \log Q - Q/2\right| \le 5Q/L
\quad\text{for all sufficiently large } L,\qquad
N_L \log Q / Q \longrightarrow 1/2.
$

The result uses Bombieri–Vinogradov at modulus one, the count of excluded moduli in §9 and the logarithmic weights of the primes on this interval. In particular there are eligible prime moduli at **every** sufficiently large scale. For every fixed $r\ge1$ and $0<\alpha<\theta<1$, `prime_witness` gives one such modulus and an admissible tuple of $2r$ distinct primitive characters, each of order greater than $\exp(L^\alpha)$. These conclusions are independent of Dirichlet GRH.

## Lean proofs

* [Radii](Radii.lean), [Truncation](Truncation.lean) and [Nested](Nested.lean) give the strict ordering, exact kernel identity and per-character estimate. `stable_edge` is independent of `New.grh`.
* [Change](Change.lean), [Powers](Powers.lean) and [Energy](Energy.lean) control the class sum, complete even powers and diagonal.
* [Pairs](Pairs.lean) proves `EHWindow.Short.Stable.transfer` using just the stability and diagonal bounds. It proves `pairs_edge` and `pairs_line` by composing with the previous formalisation. Both full proofs in Lean therefore reach `New.grh`. For the strip radius the **additional** proof works with the original printed inputs.
* [Decimal](Decimal.lean) and [Savings](Savings.lean) prove the numerical intervals and both limits.
* [Even](Even.lean) gives the equivalence for products of even length and its sequence and fixed-level versions. [Removal](Removal.lean) is a coefficient-independent form of the deletion estimate.
* [Covariance](Covariance.lean) and [Mass](Mass.lean) give the two error estimates and all four conclusions of Theorem 2.2 at each shorter radius. The final statement is `EHWindow.Short.theorem_2_2`.

Build with Lean and Mathlib 4.37.1. From the repository root run

~~~sh
lake exe cache get
lake build ProofNotes
python3 scripts/notes.py
~~~

The last command checks the allowed axioms and reports dependency paths for selected proofs. The same credits and Apache 2.0 licence as in the main project apply. OpenAI Codex (GPT-6) developed and checked these supplementary proofs under the direction of Brice Pouly.
