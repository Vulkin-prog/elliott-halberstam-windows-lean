module

public import Windows.Scales
public import Mathlib.Analysis.Analytic.Order
public import Mathlib.NumberTheory.LSeries.DirichletContinuation
public import Mathlib.NumberTheory.DirichletCharacter.Orthogonality
public import Mathlib.NumberTheory.DirichletCharacter.Bounds
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open Finset Filter
open scoped Real Classical ComplexConjugate Topology
noncomputable section
namespace EHWindow
@[expose] public section

/-! # Spectral tests at a common height
Only positive moduli enter the sums. Total functions of a natural argument
let us sum without threading positivity proofs through dependent expressions. -/

open Complex (I)

abbrev DC (q : ℕ) := DirichletCharacter ℂ q
abbrev UnitClass (q : ℕ) := (ZMod q)ˣ

def prim (q : ℕ) : Finset (DC q) := univ.filter DirichletCharacter.IsPrimitive

variable {q L : ℕ} {χ : DC q} {b t : ℝ} {ρ : ℂ}

@[simp] theorem mem_prim : χ ∈ prim q ↔ χ.IsPrimitive := by
  simp [prim]

theorem card_DC [NeZero q] : Fintype.card (DC q) = q.totient := by
  rw [← Nat.card_eq_fintype_card]
  exact DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ q

theorem card_prim_le [NeZero q] : (prim q).card ≤ q.totient :=
  (card_le_univ _).trans_eq card_DC

def dirL (χ : DC q) : ℂ → ℂ :=
  if hq : q = 0 then 0 else
    letI : NeZero q := ⟨hq⟩
    χ.LFunction

theorem dirL_eq [NeZero q] (χ : DC q) : dirL χ = χ.LFunction := by
  simp [dirL,NeZero.ne q]

def NontrivialZero (χ : DC q) (ρ : ℂ) : Prop :=
  dirL χ ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1

def mult (χ : DC q) (ρ : ℂ) : ℕ := (analyticOrderAt (dirL χ) ρ).toNat

/-- Both endpoints are included. -/
def window (b t : ℝ) (χ : DC q) : Set ℂ :=
  {ρ | NontrivialZero χ ρ ∧ |ρ.im - t| ≤ T b}

def count (b t : ℝ) (χ : DC q) : ℕ := ∑ᶠ ρ ∈ window b t χ, mult χ ρ

def kernel (b : ℝ) (L : ℕ) (t : ℝ) (ρ : ℂ) :=
  (X L : ℂ)^(ρ-1/2) * F b L (ρ-t*I)

def Z (b : ℝ) (L : ℕ) (t : ℝ) (χ : DC q) : ℂ :=
  ∑ᶠ ρ ∈ window b t χ, (mult χ ρ : ℂ) * kernel b L t ρ

def phased (b : ℝ) (L : ℕ) (t : ℝ) (a : UnitClass q) (χ : DC q) :=
  conj (χ a.val) * Z b L t χ

def P (b : ℝ) (L : ℕ) (t : ℝ) (a : UnitClass q) :=
  ∑ χ ∈ prim q, phased b L t a χ

def V2 (b : ℝ) (L : ℕ) (t : ℝ) (q : ℕ) : ℝ :=
  ∑ χ ∈ prim q, ‖Z b L t χ‖ ^ 2

def offDiag (b : ℝ) (L : ℕ) (t : ℝ) (a : UnitClass q) :=
  ∑ χ ∈ prim q, ∑ ψ ∈ (prim q).erase χ, phased b L t a χ * conj (phased b L t a ψ)

def maxNorm {ι : Type*} [Finite ι] [Nonempty ι] (g : ι → ℂ) : ℝ :=
  let _ := Fintype.ofFinite ι
  univ.sup' univ_nonempty fun a => ‖g a‖

def Pmax (b : ℝ) (L : ℕ) (t : ℝ) (q : ℕ) :=
  maxNorm (P (q := q) b L t)

def pairMax (b : ℝ) (L : ℕ) (t : ℝ) (q : ℕ) :=
  maxNorm (offDiag (q := q) b L t)

section Max
variable {ι : Type*} [Finite ι] [Nonempty ι] {g : ι → ℂ} {c : ℝ}

theorem norm_le_maxNorm (g : ι → ℂ) (i : ι) : ‖g i‖ ≤ maxNorm g := by
  let _ := Fintype.ofFinite ι
  exact le_sup' (fun a => ‖g a‖) (mem_univ i)

theorem maxNorm_le : maxNorm g ≤ c ↔ ∀ i, ‖g i‖ ≤ c := by
  let _ := Fintype.ofFinite ι
  simp only [maxNorm,sup'_le_iff,mem_univ,forall_true_left]

theorem maxNorm_eq (g : ι → ℂ) : ∃ i, maxNorm g = ‖g i‖ := by
  let _ := Fintype.ofFinite ι
  obtain ⟨i,_,hi⟩ := Finset.exists_mem_eq_sup' univ_nonempty (fun a => ‖g a‖)
  exact ⟨i,hi⟩

theorem maxNorm_nn (g : ι → ℂ) : 0 ≤ maxNorm g :=
  (norm_nonneg _).trans (norm_le_maxNorm g (Classical.arbitrary ι))

end Max

theorem phased_norm (b : ℝ) (L : ℕ) (t : ℝ) (a : UnitClass q) (χ : DC q) :
    ‖phased b L t a χ‖ = ‖Z b L t χ‖ := by
  rw [phased,norm_mul,RCLike.norm_conj,χ.unit_norm_eq_one a,one_mul]

theorem V2_nn (b : ℝ) (L : ℕ) (t : ℝ) (q : ℕ) : 0 ≤ V2 b L t q :=
  sum_nonneg fun _ _ => sq_nonneg _

theorem diagonal_identity (b : ℝ) (L : ℕ) (t : ℝ) (a : UnitClass q) :
    offDiag b L t a + (V2 b L t q : ℂ) = ↑(‖P b L t a‖^2 : ℝ) := by
  rw [Complex.ofReal_pow,← Complex.mul_conj',P,map_sum,sum_mul,offDiag,V2,Complex.ofReal_sum,← sum_add_distrib]
  refine sum_congr rfl fun χ hχ => ?_
  rw [mul_sum, ← phased_norm b L t a χ, Complex.ofReal_pow,← Complex.mul_conj']
  exact sum_erase_add _ _ hχ

theorem pair_close (b : ℝ) (L : ℕ) (t : ℝ) (q : ℕ) :
    |pairMax b L t q - Pmax b L t q ^ 2| ≤ V2 b L t q := by
  have h (a : UnitClass q) : |‖offDiag b L t a‖ - ‖P b L t a‖^2| ≤ V2 b L t q := by
    have hu := abs_norm_sub_norm_le (offDiag b L t a) (↑(‖P b L t a‖^2 : ℝ) : ℂ)
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg ‖P b L t a‖),
      ← diagonal_identity,sub_add_cancel_left,norm_neg,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (V2_nn ..)] at hu
    exact hu
  obtain ⟨i,hi⟩ := maxNorm_eq (offDiag (q := q) b L t)
  obtain ⟨j,hj⟩ := maxNorm_eq (P (q := q) b L t)
  unfold pairMax Pmax
  refine abs_le.mpr ⟨?_,?_⟩
  · rw [hj]
    linarith [(abs_le.mp (h j)).1,norm_le_maxNorm (offDiag b L t) j]
  · rw [hi]
    linarith [(abs_le.mp (h i)).2,pow_le_pow_left₀ (norm_nonneg _) (norm_le_maxNorm (P b L t) i) 2]

end
end EHWindow
