module

public import Mathlib.Analysis.Analytic.Order
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Complex.PhragmenLindelof
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Analysis.MellinTransform
public import Mathlib.Analysis.SpecialFunctions.Arsinh
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.NumberTheory.ArithmeticFunction.Misc
public import Mathlib.NumberTheory.ArithmeticFunction.Moebius
public import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
public import Mathlib.NumberTheory.DirichletCharacter.Orthogonality
public import Mathlib.NumberTheory.LSeries.DirichletContinuation
public import Mathlib.NumberTheory.MulChar.Duality
public import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import Windows

/-! # A criterion for the Elliott–Halberstam conjecture using Dirichlet zeros in a common window

One height is used across the whole sum over conductors. The first two
criteria concern signed sums. The estimate needed to prove the conjecture
remains open. All comparison statements are uniform in the variables
quantified after the asymptotic threshold. The source is Brice Pouly,
Zenodo 10.5281/zenodo.25484619, first edition.
-/

open Filter Finset MeasureTheory
open Complex (I)
open scoped Real Classical ComplexConjugate Topology ArithmeticFunction ArithmeticFunction.Omega

noncomputable section
namespace CommonWindow
@[expose] public section

variable {b t α θ σ : ℝ} {q L r : ℕ}

/-! ## Prime counts and heights -/

/-- The positive integers up to the real endpoint u. -/
def moduli (u : ℝ) : Finset ℕ := Icc 1 ⌊u⌋₊

/-- Euler's totient as a real weight. -/
def φ (q : ℕ) : ℝ := q.totient

/-- The reduced classes modulo q. -/
abbrev UnitClass (q : ℕ) := (ZMod q)ˣ

/-- Maximum modulus of finitely many complex numbers. -/
def maxNorm {ι : Type*} [Finite ι] [Nonempty ι] (g : ι → ℂ) : ℝ :=
  let _ := Fintype.ofFinite ι
  univ.sup' univ_nonempty fun a => ‖g a‖

/-- Indicator of membership of n in the given reduced class. -/
def mark (a : UnitClass q) (n : ℕ) : ℝ := if a.val = n then 1 else 0

/-- Von Mangoldt count up to y in class a, less y divided by the totient. -/
def Δ (y : ℝ) (a : UnitClass q) : ℝ :=
  (∑ n ∈ moduli y, mark a n * Λ n) - y / φ q

/-- Largest absolute error at y over the reduced classes modulo q. -/
def sharpMax (y : ℝ) (q : ℕ) := maxNorm (fun a : UnitClass q => (Δ y a : ℂ))

/-- Supremum over all real upper endpoints in [0,x] at this modulus. -/
def sharpSup (x : ℝ) (q : ℕ) := sSup ((fun u => sharpMax u q) '' Set.Icc 0 x)

/-- Saving every power of the logarithm relative to x. -/
def LogEstimate (M : ℝ → ℝ) : Prop :=
  ∀ A : ℝ, 0 < A → ∃ C : ℝ, 0 < C ∧
    ∀ᶠ x : ℝ in atTop, M x ≤ C*x*Real.log x^(-A)

/-- Elliott–Halberstam in the form (EH) of Section 1. -/
def ElliottHalberstam : Prop :=
  ∀ δ : ℝ, 0 < δ → δ < 1 →
    LogEstimate (fun x => ∑ q ∈ moduli (x^(1-δ)), sharpMax x q)

/-- Distribution at level θ, with a separate supremum for each modulus. -/
def MaximalAt (θ : ℝ) : Prop :=
  LogEstimate (fun x => ∑ q ∈ moduli (x^θ), sharpSup x q)

/-- Range of the fixed window parameter b. -/
def Admissible (b : ℝ) : Prop := 0 < b ∧ b < 1/4

/-- The scale X at the integer parameter L. -/
def X (L : ℕ) := Real.exp L

/-- The centre of the mean-square calculation. -/
def R (b : ℝ) (L : ℕ) := X L ^ (1-b)

/-- Conductor cutoff in (1.1). -/
def Q (b : ℝ) (L : ℕ) := R b L * Real.exp (-(L:ℝ)^(1/3:ℝ))

/-- Sine coefficient giving the two normalisations of the transform. -/
def h (b : ℝ) := Real.exp (b/2) - 1

/-- Half-width in the ordinate of a zero. -/
def T (b : ℝ) := Real.arsinh (4 / h b) / π

/-- Exponent shift between X and the scale of the sharp count. -/
def d (b : ℝ) := π*h b - b

/-- Strict upper limit for the levels recovered at this fixed b. -/
def level (b : ℝ) := (1-b)/(1+d b)

/-- Heights j/L with integer numerator of absolute value at most L^(B+1). -/
def Grid (L : ℕ) (B : ℝ) : Finset ℝ :=
  (Icc (-⌊(L:ℝ)^(B+1)⌋₊ : ℤ) ⌊(L:ℝ)^(B+1)⌋₊).image fun j : ℤ => (j:ℝ)/L

/-- Save each power of L against x, uniformly on every polynomial grid. -/
def GridEstimate (x : ℕ → ℝ) (M : ℕ → ℝ → ℝ) : Prop :=
  ∀ A B : ℝ, 0 < A → 0 < B → ∃ C : ℝ, 0 < C ∧
    ∀ᶠ L : ℕ in atTop, ∀ t ∈ Grid L B, M L t ≤ C*x L*(L:ℝ)^(-A)

/-! ## The zeros and the first criterion -/

/-- Complex Dirichlet characters modulo q. -/
abbrev DC (q : ℕ) := DirichletCharacter ℂ q

/-- Characters of exact conductor q. -/
def prim (q : ℕ) : Finset (DC q) := univ.filter DirichletCharacter.IsPrimitive

/-- Dirichlet L-function. The unused modulus zero is assigned the zero function. -/
def dirL (χ : DC q) : ℂ → ℂ :=
  if hq : q = 0 then 0 else
    letI : NeZero q := ⟨hq⟩
    χ.LFunction

/-- Nontrivial zeros in the open critical strip and closed common window. -/
def window (b t : ℝ) (χ : DC q) : Set ℂ :=
  {ρ | (dirL χ ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1) ∧ |ρ.im-t| ≤ T b}

/-- Analytic order of vanishing of the Dirichlet L-function at ρ. -/
def mult (χ : DC q) (ρ : ℂ) : ℕ := (analyticOrderAt (dirL χ) ρ).toNat

/-- Number of zeros in the window with multiplicities. -/
def count (b t : ℝ) (χ : DC q) : ℕ := ∑ᶠ ρ ∈ window b t χ, mult χ ρ

/-- Mellin transform in (1.2). -/
def F (b : ℝ) (L : ℕ) (s : ℂ) : ℂ :=
  (Complex.exp (b*(1-s)) / (1 + h b * Complex.sin (π*s)))^L

/-- The contribution per unit of multiplicity, at height t. -/
def kernel (b : ℝ) (L : ℕ) (t : ℝ) (ρ : ℂ) :=
  (X L : ℂ)^(ρ-1/2) * F b L (ρ-t*I)

/-- The weighted sum of zeros for a single primitive character. -/
def Z (b : ℝ) (L : ℕ) (t : ℝ) (χ : DC q) : ℂ :=
  ∑ᶠ ρ ∈ window b t χ, (mult χ ρ : ℂ) * kernel b L t ρ

/-- Section 1. Finiteness, positive multiplicity and a linear count for the closed window.
The constant may be chosen before the polynomial height exponent. -/
theorem finiteWindow (hb : Admissible b) :
    ∃ C : ℝ, 0 < C ∧ ∀ B : ℝ, ∀ᶠ L : ℕ in atTop, ∀ {q : ℕ} [NeZero q], (q:ℝ) ≤ Q b L →
      ∀ χ ∈ prim q, ∀ t : ℝ, |t| ≤ (L:ℝ)^B →
        (window b t χ).Finite ∧ (∀ ρ ∈ window b t χ, 1 ≤ mult χ ρ) ∧
        (count b t χ : ℝ) ≤ C*L := by
  obtain ⟨C,hC,h⟩ := EHWindow.count_uniform b
  refine ⟨C,zero_lt_one.trans_le hC,fun B => ?_⟩
  filter_upwards [h,EHWindow.height_room B] with L hL he
  intro q _ hq χ hχ t ht
  have hp := EHWindow.mem_prim.mp hχ
  exact ⟨EHWindow.finite_window hp b t,fun _ hz => EHWindow.mult_pos hp hz.1,
    hL (hq.trans (EHWindow.Q_le_X hb L)) χ hp t (ht.trans he)⟩

/-- Equation (1.4) at any point on the critical line. -/
theorem onLine (b : ℝ) (L : ℕ) (t : ℝ) (ρ : ℂ) (hz : ρ.re = 1/2) :
    kernel b L t ρ = Complex.exp (I*b*L*t) * (R b L:ℂ)^(I*ρ.im) *
      (↑((1+h b)/(1+h b*Real.cosh (π*(ρ.im-t)))):ℂ)^L := EHWindow.kernel_on_line b L t hz

/-- Multiply by the conjugate of the character at the chosen class. -/
def phased (b : ℝ) (L : ℕ) (t : ℝ) (a : UnitClass q) (χ : DC q) :=
  conj (χ a.val) * Z b L t χ

/-- Sum over ordered pairs of distinct primitive characters. -/
def offDiag (b : ℝ) (L : ℕ) (t : ℝ) (a : UnitClass q) :=
  ∑ χ ∈ prim q, ∑ ψ ∈ (prim q).erase χ, phased b L t a χ * conj (phased b L t a ψ)

/-- Maximum magnitude of the signed sum, taken after summing the pairs. -/
def pairMax (b : ℝ) (L : ℕ) (t : ℝ) (q : ℕ) := maxNorm (offDiag (q:=q) b L t)

/-- The test in (1.3). The height is chosen outside the modulus sum. -/
def PairEstimate (b : ℝ) :=
  GridEstimate X (fun L t => ∑ q ∈ moduli (Q b L), pairMax b L t q / φ q)

/-- Theorem 1.1. The distinct-character criterion is equivalent to Elliott–Halberstam. -/
theorem pairs : ElliottHalberstam ↔ ∀ b, Admissible b → PairEstimate b := EHWindow.Direct.pair_criterion

/-- The same equivalence for any fixed admissible sequence tending to zero. -/
theorem pairsAlong {β : ℕ → ℝ} (ht : Tendsto β atTop (𝓝 0)) (ha : ∀ n, Admissible (β n)) :
    ElliottHalberstam ↔ ∀ n, PairEstimate (β n) := EHWindow.Direct.pair_sequence ht ha

/-- The illustrative level in Section 1 follows from the estimate at b = 1/100. -/
theorem illustration :
    T (1/100) < 2.35 ∧ (PairEstimate (1/100) → MaximalAt 0.98434) := EHWindow.Direct.example_fixed

/-- The width in the abstract, including its constant term as b decreases to zero. -/
theorem halfWidth :
    Tendsto (fun b => T b - Real.log (1/b)/π) (𝓝[>] (0:ℝ)) (𝓝 (Real.log 16/π)) := EHWindow.length_limit

/-! ## Conductor exclusions and even products -/

/-- The low range has an unconditional weighted estimate. -/
def low (b : ℝ) (L : ℕ) := X L ^ (1/2 + d b/4)

/-- Ω counts prime factors with multiplicity, here in the totient. -/
def Regular (L q : ℕ) : Prop := (Ω q.totient : ℝ) ≤ 2 * Real.log (L:ℝ)^4

/-- The moduli retained in (2.1). -/
def retained (b : ℝ) (L : ℕ) :=
  (moduli (Q b L)).filter fun q : ℕ => low b L < (q:ℝ) ∧ Regular L q

/-- Two ordered lists of r positions, indexed by the left and right summands. -/
abbrev Slots (r : ℕ) := Fin r ⊕ Fin r

/-- Integer bound on the absolute values of the exponents. -/
def coeffBox (α : ℝ) (L : ℕ) := ⌊Real.exp ((L:ℝ)^α)⌋₊

/-- Exclude conductors at or below this real cutoff. -/
def cutoffC (θ : ℝ) (L q : ℕ) := X L / q * Real.exp (-(L:ℝ)^θ)

/-- The nonzero integer vectors in the closed box of radius N. -/
def vectors (r N : ℕ) :=
  (Fintype.piFinset (fun _ : Slots r => Icc (-(N:ℤ)) N)).erase 0

/-- The condition (2.2) on every small signed product in the group of characters. -/
def FreeOfRelations (N : ℕ) (R : ℝ) (x : Slots r → DC q) : Prop :=
  ∀ u ∈ vectors r N, R < ((∏ j, x j ^ u j).conductor : ℝ)

/-- The ordered primitive tuples that pass the conductor tests. -/
def kept (r q N : ℕ) (R : ℝ) :=
  univ.filter (fun x : Slots r → DC q => (∀ i, (x i).IsPrimitive) ∧ FreeOfRelations N R x)

/-- Use the phased zero sum on the first half, its conjugate on the second. -/
def entry (b : ℝ) (L : ℕ) (t : ℝ) (a : UnitClass q) (i : Slots r) (χ : DC q) :=
  Sum.elim (fun _ => phased b L t a χ) (fun _ => conj (phased b L t a χ)) i

/-- Product over both halves at one class and one common height. -/
def tupleWeight (b : ℝ) (L : ℕ) (t : ℝ) (a : UnitClass q) (x : Slots r → DC q) :=
  ∏ i, entry b L t a i (x i)

/-- The signed sum in (2.3) at a reduced class. -/
def tupleSum (r : ℕ) (α θ b : ℝ) (L : ℕ) (t : ℝ) (a : UnitClass q) :=
  ∑ x ∈ kept r q (coeffBox α L) (cutoffC θ L q), tupleWeight b L t a x

/-- Criterion (2.3), with a maximum over the class at each retained modulus. -/
def TupleEstimate (r : ℕ) (α θ b : ℝ) :=
  GridEstimate (fun L => X L^r) (fun L t =>
    ∑ q ∈ retained b L, maxNorm (tupleSum (q:=q) r α θ b L t) / φ q)

/-- Theorem 2.1. The equivalence holds for every fixed positive r and 0 < α < θ.
The paper assumes θ < 1 to make the exclusions nontrivial. -/
theorem tuples (hr : 0 < r) (ha : 0 < α) (hθ : α < θ) :
    ElliottHalberstam ↔ ∀ b, Admissible b → TupleEstimate r α θ b := EHWindow.Direct.tuple_criterion hr ha hθ

/-- The tuple criterion along an arbitrary admissible sequence tending to zero. -/
theorem tuplesAlong (hr : 0 < r) (ha : 0 < α) (hθ : α < θ)
    {β : ℕ → ℝ} (ht : Tendsto β atTop (𝓝 0)) (hb : ∀ n, Admissible (β n)) :
    ElliottHalberstam ↔ ∀ n, TupleEstimate r α θ (β n) := EHWindow.Direct.tuple_sequence hr ha hθ ht hb

/-- At fixed b the tests are equivalent and imply the maximal form below (2.4). -/
theorem fixedLevel (hb : Admissible b) (hr : 0 < r) (ha : 0 < α) (hθ : α < θ) :
    (PairEstimate b ↔ TupleEstimate r α θ b) ∧
    (PairEstimate b → ∀ u, u < level b → MaximalAt u) := EHWindow.Direct.fixed_tests hb hr ha hθ

/-- In the range θ < 1 every surviving tuple has distinct entries of large order. -/
theorem distinct (hb : Admissible b) (α : ℝ) (hθ : θ < 1) (r : ℕ) :
    ∀ᶠ L : ℕ in atTop, ∀ q ∈ moduli (Q b L),
      ∀ x ∈ kept r q (coeffBox α L) (cutoffC θ L q),
        Function.Injective x ∧ ∀ i, Real.exp ((L:ℝ)^α) < (orderOf (x i):ℝ) := EHWindow.tuples_distinct hb α hθ r

/-- The prime-conductor example ending Section 13, for all fixed positive r. -/
theorem primeExample (hb : Admissible b) (hα : 0 < α) (hθ : α < θ) (hr : 0 < r) :
    ∀ᶠ L : ℕ in atTop, ∀ q ∈ retained b L, q.Prime →
      (q:ℝ)^(2*r)/2^(2*r+1) ≤ ((kept r q (coeffBox α L) (cutoffC θ L q)).card:ℝ) ∧
      ((kept r q (coeffBox α L) (cutoffC θ L q)).card:ℝ) ≤ (q:ℝ)^(2*r) := EHWindow.retained_prime_count hb hα hθ hr

/-! ## The four assertions of Theorem 2.2 -/

/-- The sharp conductor band with lower endpoint excluded. -/
def band (Q : ℝ) := (moduli Q).filter fun n : ℕ => Q/2 < n

/-- ζ(2) as an absolutely convergent real series. The zero term is zero in Lean. -/
def ztwo := ∑' n : ℕ, 1/(n:ℝ)^2

/-- Gaussian variance at the central line. -/
def ν (b : ℝ) := π^2*h b/(1+h b)

/-- Remove the first phase in (1.4) from the sum of zeros. -/
def rotated (b : ℝ) (L : ℕ) (t : ℝ) (χ : DC q) :=
  Complex.exp (-((b*L*t:ℝ)*I)) * Z b L t χ

/-- Average product for the same primitive character at two heights, normalised by Q². -/
def correlation (b : ℝ) (L : ℕ) (t s : ℝ) :=
  (∑ q ∈ band (Q b L), ∑ χ ∈ prim q, rotated b L t χ * conj (rotated b L s χ)) /
    (↑(Q b L^2):ℂ)

/-- Gaussian main term including the primitive density on the conductor band. -/
def predicted (b : ℝ) (L : ℕ) (t s : ℝ) :=
  3*(1-b)/(16*ztwo^2*Real.sqrt (π*ν b)) * Real.sqrt L *
    Real.exp (-(ν b)*L*(t-s)^2/4)

/-- The covariance (2.5) holds on the full real height range.
Only the threshold for L needs to depend on B. -/
theorem covariance (hb : Admissible b) :
    ∃ C : ℝ, 0 < C ∧ ∀ B : ℝ, ∀ᶠ L : ℕ in atTop, ∀ t s : ℝ,
      |t| ≤ (L:ℝ)^B → |s| ≤ (L:ℝ)^B →
      ‖correlation b L t s - (predicted b L t s:ℂ)‖ ≤ C := EHWindow.Direct.covariance hb

/-- The number of large values on the same conductor band at a given height. -/
def tallCount (b : ℝ) (L : ℕ) (t a : ℝ) :=
  ∑ q ∈ band (Q b L),
    (((prim q).filter fun χ => a*(L:ℝ)^(1/4:ℝ) ≤ ‖Z b L t χ‖).card:ℝ)

/-- At each height a positive proportion reaches the stated threshold. -/
theorem largeValues (hb : Admissible b) :
    ∃ a : ℝ, 0 < a ∧ ∀ B : ℝ, ∀ᶠ L : ℕ in atTop, ∀ t : ℝ, |t| ≤ (L:ℝ)^B →
      a*Q b L^2 ≤ tallCount b L t a := EHWindow.Direct.positive_proportion hb

/-- Sum (2.6) with absolute values before summing the products of zero sums. -/
def absoluteMass (r : ℕ) (α θ b : ℝ) (L : ℕ) (t : ℝ) (z : ∀ q : ℕ, UnitClass q) :=
  ∑ q ∈ band (Q b L) ∩ retained b L,
    (∑ x ∈ kept r q (coeffBox α L) (cutoffC θ L q), ‖tupleWeight b L t (z q) x‖) / φ q

/-- Lower bound after all exclusions, with a constant depending only on b and r. -/
theorem absoluteLower (hb : Admissible b) (hr : 0 < r) :
    ∃ c : ℝ, 0 < c ∧ ∀ α θ : ℝ, 0 < α → α < θ → ∀ B : ℝ, ∀ᶠ L : ℕ in atTop,
      ∀ t : ℝ, |t| ≤ (L:ℝ)^B → ∀ z : ∀ q : ℕ, UnitClass q,
        c*Q b L^(2*r)*(L:ℝ)^((r:ℝ)/2) ≤ absoluteMass r α θ b L t z := EHWindow.Direct.mass_lower hb hr

/-- Matching upper bound for pairs. It holds for arbitrary exclusion parameters. -/
theorem absoluteUpper (hb : Admissible b) :
    ∃ C : ℝ, 0 < C ∧ ∀ B : ℝ, ∀ᶠ L : ℕ in atTop, ∀ t : ℝ, |t| ≤ (L:ℝ)^B →
      ∀ α θ : ℝ, ∀ z : ∀ q : ℕ, UnitClass q,
        absoluteMass 1 α θ b L t z ≤ C*Q b L^2*√(L:ℝ) := EHWindow.Direct.mass_upper hb

/-! ## Mellin inversion and the passage to primes -/

/-- Integrand for the kth derivative of the logarithmic profile on Re s = 1. -/
def integrand (b : ℝ) (L : ℕ) (σ : ℝ) (k : ℕ) (v u : ℝ) :=
  let s := (↑(1:ℝ):ℂ) + u*I
  ((σ:ℂ)-s)^k * F b L s * Complex.exp (v*((σ:ℂ)-s))

/-- Inverse Mellin transform on y positive. -/
def W (b : ℝ) (L : ℕ) (y : ℝ) :=
  (∫ u : ℝ, integrand b L 0 0 (Real.log y) u) / (2*π:ℂ)

/-- Twist W by the phase y to the power −it. -/
def Wt (b : ℝ) (L : ℕ) (t y : ℝ) := Complex.exp (-(t*I)*Real.log y) * W b L y

/-- The logarithmic profile of W on the line σ. -/
def profile (b : ℝ) (L : ℕ) (σ v : ℝ) := (Real.exp (σ*v):ℂ) * W b L (Real.exp v)

/-- Sine denominator at the real point σ. -/
def D0 (b σ : ℝ) := 1 + h b * Real.sin (π*σ)

/-- Logarithmic derivative of this denominator. -/
def slope (b σ : ℝ) := π*h b * Real.cos (π*σ) / D0 b σ

/-- Shift per unit L. On 0, 1/2, 1 the values are −πh−b, −b, d. -/
def drift (b σ : ℝ) := -slope b σ - b

/-- Variance π²h² on the edges, ν in the middle. -/
def variance (b σ : ℝ) := slope b σ ^ 2 + h b * π^2 * Real.sin (π*σ) / D0 b σ

/-- Normalising mass on each of the three lines. -/
def amp (b : ℝ) (L : ℕ) (σ : ℝ) := if σ = 0 then X L ^ b else 1

/-- Real normal density with variance a. -/
def bell (a w : ℝ) := Real.exp (-w^2/(2*a)) / Real.sqrt (2*π*a)

/-- Lemma 3.1. All derivatives decay faster than each fixed inverse power.
The normal approximation is uniform, with error 1/L on the middle line. -/
theorem profiles (hb : Admissible b) (hσ : σ = 0 ∨ σ = 1/2 ∨ σ = 1) :
    (∀ L : ℕ, 0 < L → ∀ k : ℕ, Differentiable ℝ (iteratedDeriv k (profile b L σ))) ∧
    (∀ j k : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ᶠ L : ℕ in atTop, ∀ v : ℝ,
      ‖iteratedDeriv k (profile b L σ) v‖ ≤
        C * amp b L σ / (√(L:ℝ))^(k+1) / (1+|(v-L*drift b σ)/√(L:ℝ)|)^j) ∧
    (∃ C : ℝ, 0 < C ∧ ∀ᶠ L : ℕ in atTop, ∀ w : ℝ,
      ‖(↑(√(L:ℝ)):ℂ) / amp b L σ * profile b L σ (L*drift b σ + w*√(L:ℝ)) -
        bell (variance b σ) w‖ ≤ C / (√(L:ℝ))^(if σ=1/2 then 2 else 1 : ℕ)) := by
  refine ⟨?_,EHWindow.lemma_3_1 hb hσ⟩
  intro L hL k
  have hs : EHWindow.Axis σ := hσ
  have hs' := EHWindow.safe_core hs.mem.1 hs.mem.2
  change Differentiable ℝ (iteratedDeriv k (EHWindow.profile b L σ))
  rw [funext fun v => EHWindow.profile_deriv_line hb hL hs' k v hs']
  exact fun v => (EHWindow.vertical_deriv hb hL hs' k v).differentiableAt

/-- Von Mangoldt weight at n, twisted at t. Its value at n = 0 is zero. -/
def primeTerm (b : ℝ) (L : ℕ) (t : ℝ) (n : ℕ) : ℂ :=
  (Λ n : ℂ) * Wt b L t (n/X L)

/-- Contribution of the pole for the character of conductor one. -/
def pole (b : ℝ) (L : ℕ) (t : ℝ) := (X L:ℂ) * F b L (1-t*I)

/-- Section 3 and Lemma 6.1. Mellin inversion, the transform of the twist and
convergence of both kinds of prime sums. Both ends of the enlarged strip are included. -/
theorem convergence (hb : Admissible b) (hL : 0 < L) (t : ℝ) :
    (∀ σ : ℝ, -(1/25) ≤ σ ∧ σ ≤ 1+1/100 → ∀ y : ℝ, 0 < y →
      W b L y = mellinInv σ (F b L) y) ∧
    (∀ s : ℂ, -(1/25) ≤ s.re ∧ s.re ≤ 1+1/100 →
      MellinConvergent (Wt b L t) s ∧ mellin (Wt b L t) s = F b L (s-t*I)) ∧
    (∀ v, Integrable (integrand b L 0 0 v)) ∧
    (∀ {q : ℕ} (a : UnitClass q), Summable (fun n => (mark a n:ℂ) * primeTerm b L t n)) ∧
    (∀ {q : ℕ} (χ : DC q), Summable (fun n : ℕ => χ n * primeTerm b L t n)) := by
  refine ⟨fun _ h _ hy => EHWindow.W_mellinInv hb hL ⟨by linarith [h.1],by linarith [h.2]⟩ hy,
    fun _ hs => EHWindow.Wt_mellin hb hL t hs,
    fun v => EHWindow.integrand_int hb hL EHWindow.safe_zero 0 v EHWindow.safe_one,
    fun a => ?_,fun χ => EHWindow.char_summable hb hL t χ⟩
  exact (EHWindow.prime_summable hb hL t).norm.of_norm_bounded
    (fun n => EHWindow.mark_norm a n _)

/-- Weighted discrepancy in a reduced class, equation (4.1). -/
def D (b : ℝ) (L : ℕ) (t : ℝ) (a : UnitClass q) : ℂ :=
  (∑' n : ℕ, (mark a n:ℂ) * primeTerm b L t n) - pole b L t / φ q

/-- Weighted estimate (4.3) up to the conductor limit U. -/
def WeightedEstimate (b : ℝ) (U : ℕ → ℝ) :=
  GridEstimate X (fun L t => ∑ q ∈ moduli (U L), maxNorm (D (q:=q) b L t))

/-- Proposition 4.1. Elliott–Halberstam gives the weighted bound.
At the lower cutoff the bound is unconditional. -/
theorem forward (hb : Admissible b) :
    (ElliottHalberstam → WeightedEstimate b (Q b)) ∧ WeightedEstimate b (low b) := EHWindow.Direct.weighted_forward hb

/-- Proposition 5.1. Recover sharp intervals with the supremum inside the sum. -/
theorem reverse (hb : Admissible b) (h : WeightedEstimate b (Q b))
    (hθ : θ < level b) : MaximalAt θ := EHWindow.Direct.weighted_reverse hb h hθ

/-- Lemma 6.1. Uniform formula in a closed window, with an explicit power of L. -/
theorem explicitFormula (hb : Admissible b) (B : ℝ) :
    ∀ᶠ L : ℕ in atTop, ∀ {q : ℕ} [NeZero q], (q:ℝ) ≤ Q b L →
      ∀ {χ : DC q}, χ.IsPrimitive → ∀ t : ℝ, |t| ≤ (L:ℝ)^B →
        ‖(∑' n : ℕ, χ n * primeTerm b L t n) -
          ((if q = 1 then pole b L t else 0) - (↑(√(X L)):ℂ)*Z b L t χ)‖ ≤
          X L^b * (L:ℝ)^(max 1 B + 1) := EHWindow.Direct.lemma_6_1 hb B

/-- The largest modulus of the primitive character sum at a fixed conductor. -/
def Pmax (b : ℝ) (L : ℕ) (t : ℝ) (q : ℕ) :=
  maxNorm (fun a : UnitClass q => ∑ χ ∈ prim q, phased b L t a χ)

/-- Lemma 7.1. The first and any positive even moment give equivalent conditions
on every selection S of the moduli up to Q. -/
theorem moments (hb : Admissible b) {S : ℕ → Finset ℕ}
    (hs : ∀ᶠ L in atTop, S L ⊆ moduli (Q b L)) (hr : 0 < r) :
    GridEstimate (fun L => √(X L)) (fun L t => ∑ q ∈ S L, Pmax b L t q / φ q) ↔
    GridEstimate (fun L => X L^r) (fun L t => ∑ q ∈ S L, Pmax b L t q^(2*r) / φ q) := EHWindow.Direct.even_moment hb hs hr

/-- Lemma 7.2. The dyadic second moment with logarithmic exponent two. -/
theorem dyadicMoment (hb : Admissible b) (B : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ L : ℕ in atTop, ∀ t : ℝ, |t| ≤ (L:ℝ)^B →
      ∀ U : ℝ, 1 ≤ U → U ≤ Q b L →
        ∑ q ∈ (moduli (min (2*U) (Q b L))).filter (fun q : ℕ => U < (q:ℝ)),
          (∑ χ ∈ prim q, ‖Z b L t χ‖^2) / φ q ≤ C*((U+X L/U)*(L:ℝ)^2) := EHWindow.Direct.dyadic_second_moment hb B

/-! ## The finite Fourier bound -/

/-- A translate of a subgroup, viewed as a set without repetitions. -/
def Coset {A : Type*} [CommGroup A] (C : Finset A) : Prop :=
  ∃ (K : Subgroup A) (a : A), ∀ x, x ∈ C ↔ a⁻¹*x ∈ K

/-- Some coordinate has at most D possible entries with the others held fixed.
Translation of the selected coordinate runs over the entire group. -/
def Thin {A : Type*} [CommGroup A] [Fintype A] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (D : ℝ) (C : Finset (ι → A)) : Prop :=
  ∃ i : ι, ∀ x : ι → A,
    ((univ.filter (fun a : A => x * Pi.mulSingle i a ∈ C)).card:ℝ) ≤ D

/-- Lemma 8.1, including the sharper one-coset bound.
The group is the unit group of the finite commutative monoid M.
One can take M to be any finite abelian group. The index set ι gives the slots. -/
theorem cosets {ι M : Type*} [Fintype ι] [DecidableEq ι] [CommMonoid M] [Finite M]
    [Fintype (MulChar M ℂ)] {p v D : ℝ} {f : ι → MulChar M ℂ → ℂ}
    (h : ∀ i, (∀ a : Mˣ, ‖∑ χ, f i χ * χ a.val‖ ≤ p) ∧ (∑ χ, ‖f i χ‖^2) ≤ v^2)
    (hp : 0 ≤ p) (hv : 0 ≤ v) (hd : 0 ≤ D) :
    (∀ S : Finset (Finset (ι → MulChar M ℂ)), (∀ E ∈ S, Coset E ∧ Thin D E) →
      ‖∑ x ∈ S.biUnion id, ∏ i, f i (x i)‖ ≤
        (↑(∑ k ∈ range (Fintype.card ι * Ω (Nat.card Mˣ)+1), S.card.choose k):ℝ) *
          (p^(Fintype.card ι - 1) * √D * v)) ∧
    (∀ E : Finset (ι → MulChar M ℂ), Coset E → Thin D E →
      ‖∑ x ∈ E, ∏ i, f i (x i)‖ ≤ p^(Fintype.card ι - 1) * √D * v) := by
  constructor
  · intro S hS
    exact EHWindow.lemma_8_1 (f:=f) h hp hv hd S (fun E hE => (hS E hE))
  · intro E hE hD
    exact EHWindow.one_coset (f:=f) (EHWindow.ft_eval h) hp hv hd (C:=E) hE hD

/-! ## The large sieve on primes -/

/-- Positive primes not exceeding N. -/
def primeSet (N : ℝ) := (Icc 1 ⌊N⌋₊).filter Nat.Prime

/-- Number of primitive characters in the conductor band, omitting multiples of p. -/
def diagCount (Q : ℝ) (p : ℕ) :=
  ∑ q ∈ band Q with ¬p ∣ q, ((prim q).card:ℝ)

/-- Theorem 10.1. Asymptotic large sieve with an absolute constant, arbitrary
coefficients on the primes and the sharp half-open conductor band. -/
theorem primeSieve :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ Q : ℝ in atTop, ∀ N : ℝ, 1 ≤ N → N ≤ Q^(1.001:ℝ) →
      ∀ a : ℕ → ℂ,
        |(∑ q ∈ band Q, ∑ χ ∈ prim q, ‖∑ p ∈ primeSet N, a p * χ p‖^2) -
          (∑ p ∈ primeSet N, ‖a p‖^2 * diagCount Q p)| ≤
          C * Q^2 * Real.log (2+N/Q) / Real.log Q * (∑ p ∈ primeSet N, ‖a p‖^2) := EHWindow.Sieve.theorem_10_1

/-- The diagonal density in (10.2), with explicit error and every integer p ≥ 0.
For p = 0 no conductor in the band is removed and 1/0 is zero. -/
theorem diagonal {Q : ℝ} (hQ : 2 ≤ Q) (p : ℕ) :
    |diagCount Q p / Q^2 - 3/(8*ztwo^2)| ≤ 1/(p:ℝ) + 10*(1+Real.log Q)^2/Q := EHWindow.Sieve.diagonal_asymptotic hQ p

/-! ## Orthogonal projections on consecutive blocks -/

/-- Compatible lengths for Section 11. The dyadic choices (11.1) are included. -/
def Compatible (Q : ℝ) (M P H : ℕ) : Prop :=
  2 ≤ P ∧ (P:ℝ)^100 ≤ Q ∧ Q ≤ M ∧ (M:ℝ) ≤ Q*P ∧ H ∣ M ∧
  Q ≤ 2*H*(P:ℝ)^8 ∧ (H:ℝ)*(P:ℝ)^8 ≤ Q

/-- All rational frequencies in [0,1) with denominator at most D, without repetition. -/
def spectrum (D : ℕ) :=
  (Icc 1 D).biUnion fun d => (range d).image (fun n : ℕ => (n:ℚ)/d)

/-- Additive phase at frequency x and integer n. -/
def tone (x : ℚ) (n : ℕ) := Complex.exp (↑(n*(x:ℝ)) * (2 * Real.pi * Complex.I))

/-- Hilbert space of complex vectors indexed by a finite block. -/
abbrev VectorOn (s : Finset ℕ) := EuclideanSpace ℂ ↥s

/-- The subspace spanned by the restricted phases with denominator at most D. -/
def space (D : ℕ) (s : Finset ℕ) : Submodule ℂ (VectorOn s) :=
  Submodule.span ℂ ((fun x : ℚ => (WithLp.toLp 2 (fun n : ↥s => tone x n) : VectorOn s)) ''
    (spectrum D : Set ℚ))

/-- Projection on each length H block of positive integers for D = 2P⁷. -/
def project (P H : ℕ) (f : ℕ → ℂ) (n : ℕ) : ℂ :=
  let a := (n-1)/H*H
  let s := Ioc a (a+H)
  let v : VectorOn s := WithLp.toLp 2 (fun i : ↥s => f i)
  if hn : n ∈ s then (space (2*P^7) s).starProjection v ⟨n,hn⟩ else 0

/-- The matrix of Section 10 after deleting its diagonal.
The weights are Möbius in k and Euler's totient in d. -/
def bigK (Q : ℝ) (m n : ℕ) : ℝ :=
  if m = n then 0 else
    ∑ k ∈ moduli Q, ∑ d ∈ (moduli Q).filter (fun d => k*d ∈ band Q),
      if d ∣ ((m:ℤ)-n).natAbs then (ArithmeticFunction.moebius k:ℝ)*φ d else 0

/-- Sesquilinear form of the off-diagonal matrix on [1,M]. -/
def form (Q : ℝ) (M : ℕ) (f g : ℕ → ℂ) :=
  ∑ m ∈ Icc 1 M, ∑ n ∈ Icc 1 M, (bigK Q m n:ℂ) * f m * conj (g n)

/-- Squared Euclidean norm on [1,M]. -/
def mass (M : ℕ) (f : ℕ → ℂ) := ∑ n ∈ Icc 1 M, ‖f n‖^2

/-- Lemma 11.1. The operator norm bound as an inequality against all pairs of vectors. -/
theorem compression {Q : ℝ} {M P H : ℕ} (h : Compatible Q M P H) (f g : ℕ → ℂ) :
    ‖form Q M f g - form Q M (project P H f) (project P H g)‖ ≤
      1060*Q^2/P * √(mass M f) * √(mass M g) := by
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇⟩ := h
  have hh : EHWindow.Sieve.Level Q M P H := ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇⟩
  have hp (u : ℕ → ℂ) : project P H u = EHWindow.Sieve.projectP P H u :=
    EHWindow.Sieve.projected_span P H u
  rw [hp f, hp g]
  exact EHWindow.Sieve.lemma_11_1 hh f g

/-- Lemma 11.2. The projection of a vector supported on the larger primes. -/
theorem projection {Q : ℝ} {M P H : ℕ} (h : Compatible Q M P H) {f : ℕ → ℂ}
    (hf : ∀ n ∈ Icc 1 M, f n ≠ 0 → Nat.Prime n ∧ Q^(2/3:ℝ) < n) :
    mass M (project P H f) ≤
      2400*ztwo * (Real.log (2*(P:ℝ)) / Real.log Q) * mass M f := by
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇⟩ := h
  have hh : EHWindow.Sieve.Level Q M P H := ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇⟩
  have hp (u : ℕ → ℂ) : project P H u = EHWindow.Sieve.projectP P H u :=
    EHWindow.Sieve.projected_span P H u
  rw [hp f]
  exact EHWindow.Sieve.lemma_11_2 hh hf

/-! ## Necessary and sufficient half-widths in the strip problem -/

/-- The open unit strip, whose edges are the lines of real part zero and one. -/
def strip := Complex.re ⁻¹' Set.Ioo 0 1

/-- Proposition 13.1. The two lower limits with a right tail alone or tails on both edges.
An eventual bound for every strictly smaller number also covers an infinite lower limit. -/
theorem necessaryWidth (hb : Admissible b) (t : ℝ → ℝ) (G : ℝ → ℂ → ℂ)
    (hg : ∀ x, 0 ≤ t x ∧ DiffContOnCl ℂ (G x) strip ∧ ∃ C, ∀ z ∈ strip, ‖G x z‖ ≤ C)
    (he : ∀ ε : ℝ, 0 < ε → ∀ᶠ x in atTop,
      x ^ (-ε) ≤ ‖G x (1/2)‖ ∧
      (∀ z : ℂ, z.re = 0 → ‖G x z‖ ≤ x ^ (b+ε)) ∧
      (∀ z : ℂ, z.re = 1 → ‖G x z‖ ≤ x ^ ε ∧
        (t x ≤ |z.im| → ‖G x z‖ ≤ x ^ (-1+ε)))) :
    (∀ w < Real.log (Real.cot (π*b/4)) / π, ∀ᶠ x in atTop, w ≤ t x) ∧
    ((∀ ε : ℝ, 0 < ε → ∀ᶠ x in atTop, ∀ z : ℂ, z.re = 0 →
      t x ≤ |z.im| → ‖G x z‖ ≤ x ^ (-1+ε)) →
      ∀ w < Real.log (Real.cot (π*b/(4*(b+2)))) / π, ∀ᶠ x in atTop, w ≤ t x) := EHWindow.necessary_half_width hb t G hg he

/-- Supplement to Section 13. The exact lower limit characterises existence in this
strip class for any fixed left tail gain a. Values 0 and b+1 recover the two thresholds.
This is a statement about boundary bounds, with no assertion of the other Mellin properties. -/
theorem optimalWidth (hb : Admissible b) {a : ℝ} (ha : 0 ≤ a) (t : ℝ → ℝ) :
    (∀ w < Real.log (Real.cot (π*b/(4*(1+a)))) / π, ∀ᶠ x in atTop, w ≤ t x) ↔
    ∃ G : ℝ → ℂ → ℂ,
      (∀ᶠ x in atTop, 0 ≤ t x ∧ DiffContOnCl ℂ (G x) strip ∧
        (∃ C, ∀ z ∈ strip, ‖G x z‖ ≤ C) ∧
        (∀ z : ℂ, z.re = 0 → ‖G x z‖ ≤ x^b ∧ (t x ≤ |z.im| → ‖G x z‖ ≤ x^(b-a))) ∧
        (∀ z : ℂ, z.re = 1 → ‖G x z‖ ≤ 1 ∧ (t x ≤ |z.im| → ‖G x z‖ ≤ x^(-1:ℝ)))) ∧
      (∀ ε : ℝ, 0 < ε → ∀ᶠ x in atTop, x^(-ε) ≤ ‖G x (1/2)‖) := EHWindow.optimal_width hb ha t

end
end CommonWindow
