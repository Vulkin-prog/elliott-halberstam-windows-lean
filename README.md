# A criterion for the Elliott–Halberstam conjecture using Dirichlet zeros in a common window

**[Brice Pouly](https://orcid.org/0009-0008-8491-2467)** · [Paper, first edition](https://doi.org/10.5281/zenodo.25484619) · [Hexagon 2612.05418v1](https://hexagonmath.org/2612.05418v1) · **Lean 4.37.1**

How much information on zeros is needed to recover the distribution of primes in progressions? In each test we use just one interval of ordinates, the same for all conductors. Theorems 1.1 and 2.1 give **equivalences**. Proving cancellation in either family of signed tests remains open.

[Read the 29 statements](WindowChallenge.lean) · [See the proofs](WindowSolution.lean) · [Find a result by number](docs/proof-map.md) · [Changes from the paper](docs/changes.md)

**Supplementary branch** · [Shorter windows for Theorems 1.1, 2.1 and 2.2](ProofNotes/README.md) and [the prime conductor example of §13](ProofNotes/PrimeBand.lean). These additions are separate from the 29 Comparator statements on the main branch.

## The pair criterion

Write $\Delta(x;q,a)$ for the sum of von Mangoldt weights in the reduced class $a$ up to $x$, less $x/\varphi(q)$. The form of Elliott–Halberstam here asks for

$$
\sum_{q\le x^{1-\delta}}\max_a |\Delta(x;q,a)|\ll_{\delta,A} x(\log x)^{-A}
$$

for all $0<\delta<1$ and $A>0$. Fix $0<b<1/4$. For integers $L\to\infty$ put $X=e^L$, $Q=X^{1-b}e^{-L^{1/3}}$, $h=e^{b/2}-1$ and $T=\operatorname{arsinh}(4/h)/\pi$. For each primitive character set

$$
Z_\chi(t)=
\sum_{|\Im\rho-t|\le T}
X^{\rho-1/2}
\left(\frac{e^{b(1-\rho+it)}}{1+h\sin(\pi(\rho-it))}\right)^L .
$$

The sum counts zeros in the open critical strip with analytic multiplicity, including both ends of the ordinate interval. It includes the zeta case at conductor one. Every polynomial height range has a uniform $O_b(L)$ count for sufficiently large $L$. On the critical line the factor separates into the phase $e^{ibLt} X^{i(1-b)\Im\rho}$ and a nonnegative weight.

The conjecture is equivalent to the following estimate for every $b$ as above and $A,B>0$, with $t=j/L$ and $j$ an integer satisfying $|j|\le L^{B+1}$.

$$
\max_t \sum_{q\le Q}\frac{1}{\varphi(q)}
\max_a\left|\sum_{\substack{\chi,\psi\bmod q\ \mathrm{primitive}\\\chi\ne\psi}}
\overline{\chi(a)}\,\psi(a)\,Z_\chi(t)\overline{Z_\psi(t)}\right|
\ll_{b,A,B} X L^{-A}.
$$

The class can depend on $q$. The height is chosen **outside** the sum. Any fixed sequence of admissible $b$ tending to zero suffices. At one $b$ the estimate implies the maximal result, with a separate supremum over $0\le y\le x$ for each $q$, at every level strictly below $(1-b)/(1+\pi h-b)$. For instance the test at $b=0.01$ has $T<2.35$ and would yield level $0.98434$. As $b$ decreases to zero, $T-\log(1/b)/\pi$ tends to $\log(16)/\pi$.

## Products, covariance and mass

* **Theorem 2.1.** Put $d=\pi h-b$ and retain $X^{1/2+d/4}<q\le Q$ with $\Omega(\varphi(q))\le 2(\log L)^4$, counting prime factors with multiplicity. Fix a positive integer $r$ and $0<\alpha<\theta<1$. Use ordered tuples of $2r$ primitive characters. Each nonzero integer vector $u$ with $\max |u_i|\le e^{L^\alpha}$ must give a product $\prod \chi_i^{u_i}$ of conductor greater than $(X/q)e^{-L^\theta}$. Sum the products of $r$ phased values $\overline{\chi(a)}Z_\chi(t)$ and $r$ conjugates. Replace $X$ on the right of the pair test by $X^r$. This gives the same criterion, including the sequence and fixed-level conclusions.
* **Examples and range.** Eventually all surviving characters in a tuple are distinct and have order larger than $e^{L^\alpha}$. At any retained prime conductor there are at least $q^{2r}/2^{2r+1}$ surviving tuples. The Lean equivalence and the count also cover $0<\alpha<\theta$ with $\theta\ge1$. There the conductor threshold can fall below one, so the distinctness assertion needs its original range.
* **Theorem 2.2.** Remove $e^{ibLt}$ from each $Z_\chi(t)$. Sum the resulting product at $t$ and conjugate at $s$ for the same primitive character over $Q/2<q\le Q$, then divide by $Q^2$. With $\nu=\pi^2h/(1+h)$ the answer is
  $3(1-b)\sqrt L\exp(-\nu L(t-s)^2/4)/(16\zeta(2)^2\sqrt{\pi\nu})+O_b(1)$.
  This holds for all real $|s|,|t|\le L^B$. The threshold for $L$ may depend on $B$.
* At every such $t$, at least $c_bQ^2$ of the sums have magnitude at least $c_bL^{1/4}$. On the retained part of that band, summing the **absolute values of the products** with weight $1/\varphi(q)$ gives at least a constant times $Q^{2r}L^{r/2}$, for every choice of classes. For pairs a matching upper bound holds.

## Other comparisons

| Paper | Statements and conventions |
|---|---|
| §3 | Invert the transform on each line from $-1/25$ to $1+1/100$ and compute the transform of $y^{-it}W(y)$. The closed range includes both endpoints. All derivatives of the logarithmic profiles on $0,1/2,1$ decay faster than any power in the scaled variable. The Gaussian approximation has uniform error $O_b(1/L)$ in the middle and $O_b(1/\sqrt L)$ on the edges. |
| §§4–6 | The twisted sums over progressions and over characters converge absolutely. The conjecture gives the weighted bound up to $Q$, and the bound up to $X^{1/2+d/4}$ holds unconditionally. The converse recovers sharp intervals at one scale by finite Fejér approximation. An endpoint supremum need not be attained. The primitive explicit formula subtracts $\sqrt X Z_\chi(t)$ from the pole term, present only for $q=1$. The error is at most $X^b L^{\max(1,B)+1}$ eventually. |
| §7 | On any chosen subsets of moduli the first moment and every positive even moment give equivalent tests after normalization by $\sqrt X$. The dyadic mean square has logarithmic exponent two. |
| §8 | The Fourier bound for a union of thin cosets permits a different thin coordinate for each translate. For one coset the combinatorial factor drops out. The group is realized as the units of a finite commutative monoid, covering both finite abelian groups and residue rings. |
| §§10–11 | For arbitrary coefficients on primes up to $1\le N\le Q^{1.001}$ the primitive second moment on $(Q/2,Q]$ has its exact diagonal with error $O(Q^2\log(2+N/Q)/\log Q)$ times the squared coefficient norm. After division by $Q^2$ the diagonal count at $p$ is $3/(8\zeta(2)^2)$ up to $1/p+10(1+\log Q)^2/Q$. The extra case $p=0$ counts the whole band and uses Lean's $1/0=0$. |
| §11 | Projection onto rational frequencies on successive blocks approximates the off-diagonal form in operator norm. A second bound controls the projected mass on primes above $Q^{2/3}$. The formal compatibility conditions on the lengths include the dyadic choices in the paper. |
| §13 | For bounded holomorphic functions continuous up to the strip edges, the paper gives necessary half-widths with one or two tail bounds. The supplement below proves sufficiency within this class. |

## Sharpness in the strip problem

Fix $a\ge0$. Bound the two edges by $X^b$ and $1$, and their tails beyond the half-width $T_X$ by $X^{b-a}$ and $X^{-1}$ respectively. A family with central modulus at least $X^{-\varepsilon}$ eventually for each $\varepsilon>0$ exists exactly when

$$
\liminf_{X\to\infty}T_X\ \ge\
\frac1\pi\log\cot\left(\frac{\pi b}{4(1+a)}\right).
$$

The two cases in Proposition 13.1 correspond to $a=0$ and $a=b+1$. Necessity allows the subpower losses in the paper. The converse enforces the exact ceilings. It concerns this boundary problem alone. It leaves open whether the narrower windows support the other Mellin estimates in the criteria.

## Proof dependencies

The [manifest](lake-manifest.json) pins [the prime variance project](https://github.com/Vulkin-prog/prime-variance-lean/tree/ee507c1dca1c2d8ad825ade691d9069d1abea1ce), registered as [PALOMAR-2026-12-22-000089 v1](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-22-000089&version=1). It supplies character and sieve estimates, the analytic bridge and upstream libraries. We use Zeta23 for local counts and multiplicities. The explicit formula for this weight is proved here.

All 29 selected proofs follow [arguments independent of Dirichlet GRH](Direct/README.md). The explicit formula moves the contour to −1/25, the dyadic bound comes from the multiplicative large sieve, and the low range uses the classical Bombieri–Vinogradov theorem. For that theorem we adapted 67 modules from Steve Hubbard’s [PALOMAR-2026-10-22-000026](https://palomar-registry.org/entry.html?id=PALOMAR-2026-10-22-000026&version=1), including work by the PrimeNumberTheoremAnd contributors. See the [credits, changes and checksums](THIRD_PARTY/goldbach-lean/CHANGES.md).

The build also imports an earlier line of proof using `New.grh` from the pinned library. The dependency check traverses the proof terms from all 29 results and fails if it reaches that theorem. The proofs use neither Chowla nor the affine correlation theorem.

[Source metadata](formalization.yaml) identifies the mathematical background and earlier Lean projects. The paper describes a Lean 4.35.0 proof for subgroups in `SignedUnion.lean`. The present argument treats the translated case directly. Brice Pouly is the author and responsible maintainer. OpenAI Codex (GPT-6) developed and checked the Lean proofs and documentation under his direction. The paper reports AI assistance as well. No independent human review is claimed.

## Reproduce the checks

Use Lean and Mathlib **4.37.1**. The first build also compiles the pinned proof libraries.

~~~sh
lake exe cache get
lake build
bash scripts/check.sh
python3 scripts/routes.py --json
python3 scripts/direct.py
~~~

[WindowChallenge](WindowChallenge.lean) imports only Mathlib. Its 29 proof placeholders specify the mathematical claims for one [Comparator configuration](comparator.json). [WindowSolution](WindowSolution.lean) imports [Windows](Windows.lean) privately, repeats the statements and definitions and supplies all proofs. The two modules are checked separately. Only `propext`, `Classical.choice` and `Quot.sound` are permitted. The specification exceeds the preferred 300 lines so that all definitions and results remain readable in one comparison.

The local checks compare the source statements, build both modules, [compare compiled constants](scripts/Constants.lean), inspect axioms and trace the references in all the compiled proofs. The separate [manual Palomar workflow](.github/workflows/palomar.yml) runs the full mechanical preflight on a chosen commit. This job has read-only access and cannot submit or register the result.

New code and documentation are under [Apache 2.0](LICENSE). See [NOTICE](NOTICE) for attribution. The [first edition](https://doi.org/10.5281/zenodo.25484619) retains its CC BY 4.0 licence.
