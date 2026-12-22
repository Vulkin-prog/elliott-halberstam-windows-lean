# Shorter intervals for the common-window criterion

These proofs extend the [first edition](https://doi.org/10.5281/zenodo.25484619) on the `proof-notes` branch. They are separate from the [29 statements at 41bade9](https://github.com/Vulkin-prog/elliott-halberstam-windows-lean/blob/41bade9f0589d9268a3496199f07e73b4e6aa878/WindowChallenge.lean). This branch changes neither the statement file nor its solutions.

## Which conclusions change?

Keep the Mellin transform $F$, level, conductor cutoff, grid, weights, signed products and order of all maxima. Change only the half-width in the definition of $Z_\chi(t)$. Set $h=e^{b/2}-1$ as before and write

$$
T_{\rm strip}=\frac1\pi\operatorname{arsinh}\frac{\sqrt{e^{2(1-b)}-1}}{h},
\qquad
T_{\rm line}=\frac1\pi\operatorname{arcosh}\frac{e^{(1-b)/2}-1}{h}.
$$

For every $0<b<1/4$ we have $0<T_{\rm line}<T_{\rm strip}<T$. The equivalence of Theorem 1.1 holds throughout $[T_{\rm line},T]$, with the width fixed at each $b$ and common to all characters. The same is true along sequences of parameters tending to zero. A test at one fixed $b$ still implies every level strictly below $(1-b)/(1+d)$, with the endpoint supremum taken separately at each modulus.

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

Proposition 13.1 concerns a uniform bound for $F$ itself at and beyond the cutoff. Here it is enough to bound $X^{\rho-1/2}F(\rho-it)$ at discarded zeros. In particular the line result imposes no small-tail condition on either boundary. It gives no claim of optimality for the zero criterion.

## Lean proofs

* [Radii](Radii.lean), [Truncation](Truncation.lean) and [Nested](Nested.lean) give the strict ordering, exact kernel identity and per-character estimate. `stable_edge` is independent of `New.grh`.
* [Change](Change.lean), [Powers](Powers.lean) and [Energy](Energy.lean) control the class sum, complete even powers and diagonal.
* [Pairs](Pairs.lean) proves `EHWindow.Short.Stable.transfer` using just the stability and diagonal bounds. It proves `pairs_edge` and `pairs_line` by composing with the previous formalisation. Both full proofs in Lean therefore reach `New.grh`. For the strip radius the **additional** proof works with the original printed inputs.
* [Decimal](Decimal.lean) and [Savings](Savings.lean) prove the numerical intervals and both limits.

Build with Lean and Mathlib 4.37.1. From the repository root run

~~~sh
lake exe cache get
lake build ProofNotes
python3 scripts/notes.py
~~~

The last command checks the allowed axioms and reports dependency paths for selected proofs. The same credits and Apache 2.0 licence as in the main project apply. OpenAI Codex (GPT-6) developed and checked these supplementary proofs under the direction of Brice Pouly.
