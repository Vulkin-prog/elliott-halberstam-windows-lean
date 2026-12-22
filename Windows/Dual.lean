module

public import Mathlib.NumberTheory.MulChar.Duality
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open Finset Filter
open scoped Real Classical ComplexConjugate Topology
noncomputable section
namespace EHWindow
@[expose] public section

variable {A H : Type*} [CommGroup A] [Fintype A] [CommGroup H] [Fintype H]
variable {p v D : ℝ} {ι : Type*} [Fintype ι] [DecidableEq ι]


/-! # Fourier bounds on a finite commutative group -/

def chars (A : Type*) [CommGroup A] [Fintype A] : Finset (MulChar A ℂ) :=
  let _ := Fintype.ofFinite (MulChar A ℂ)
  univ

theorem chars_card (A : Type*) [CommGroup A] [Fintype A] :
    (chars A).card = Fintype.card A := by
  let _ := Fintype.ofFinite (MulChar A ℂ)
  rw [chars,card_univ,← Nat.card_eq_fintype_card,
    MulChar.card_eq_card_units_of_hasEnoughRootsOfUnity,
    ← Nat.card_congr (toUnits (G:=A)).toEquiv,Nat.card_eq_fintype_card]

theorem char_abs (χ : MulChar A ℂ) (x : A) : ‖χ x‖ = 1 := by
  refine (pow_eq_one_iff_of_nonneg (norm_nonneg _) (Fintype.card_pos (α:=A)).ne').mp ?_
  rw [← norm_pow,← map_pow,pow_card_eq_one,map_one,norm_one]

theorem char_inv (χ : MulChar A ℂ) (x : A) : χ x⁻¹ = conj (χ x) := by
  apply mul_left_cancel₀ (norm_ne_zero_iff.mp
    (by rw [char_abs]; exact one_ne_zero : ‖χ x‖ ≠ 0))
  rw [← map_mul,mul_inv_cancel,map_one,Complex.mul_conj',char_abs,Complex.ofReal_one,one_pow]

theorem chars_sum (a : A) :
    ∑ χ ∈ chars A, χ a = if a = 1 then (Fintype.card A:ℂ) else 0 := by
  by_cases ha : a = 1
  · simp [ha,chars_card]
  rw [ite_eq_right ha]
  obtain ⟨χ,hχ⟩ := MulChar.exists_apply_ne_one_of_hasEnoughRootsOfUnity A ℂ ha
  apply eq_zero_of_mul_eq_self_left hχ
  rw [mul_sum]
  let _ := Fintype.ofFinite (MulChar A ℂ)
  exact Fintype.sum_bijective _ (Group.mulLeft_bijective χ) (fun ψ => χ a * ψ a)
    (fun ψ => ψ a) (fun _ => rfl)

theorem orthogonal (x y : A) :
    ∑ χ ∈ chars A, conj (χ x)*χ y = if x=y then (Fintype.card A:ℂ) else 0 := by
  simp only [← char_inv,← map_mul,chars_sum,inv_mul_eq_one]

def ft (f : A → ℂ) (χ : MulChar A ℂ) := ∑ x, f x * χ x

theorem parseval (f : A → ℂ) :
    ∑ χ ∈ chars A, ‖ft f χ‖^2 = (Fintype.card A:ℝ) * ∑ x, ‖f x‖^2 := by
  have he (z : ℂ) : ((‖z‖^2:ℝ):ℂ) = conj z * z := by
    rw [mul_comm,Complex.mul_conj',Complex.ofReal_pow]
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_sum,Complex.ofReal_mul,Complex.ofReal_natCast,he,ft,map_sum,map_mul,
    Fintype.sum_mul_sum]
  rw [sum_comm,mul_sum]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_comm]
  have h (y : A) : ∑ χ ∈ chars A, conj (f x)*conj (χ x)*(f y*χ y) =
      conj (f x)*f y*(if x=y then (Fintype.card A:ℂ) else 0) := by
    rw [← orthogonal x y,mul_sum]
    exact sum_congr rfl fun _ _ => by ring
  simp only [h,mul_ite,mul_zero,sum_ite_eq,mem_univ,ite_true]
  ring

def fiber (π₀ : A → H) (y : H) := univ.filter fun x => π₀ x = y
def fiberSum (π₀ : A → H) (f : A → ℂ) (y : H) := ∑ x ∈ fiber π₀ y, f x

omit [CommGroup A] in
theorem fiber_ft (π₀ : A → H) (f : A → ℂ) (χ : MulChar H ℂ) :
    ft (fiberSum π₀ f) χ = ∑ x, f x * χ (π₀ x) := by
  rw [← sum_fiberwise univ π₀ (fun x => f x * χ (π₀ x))]
  unfold ft fiberSum fiber
  refine sum_congr rfl fun y _ => ?_
  rw [sum_mul]
  exact sum_congr rfl fun x hx => by rw [(mem_filter.mp hx).2]

omit [CommGroup A] [CommGroup H] in
theorem fiber_energy (π₀ : A → H) (f : A → ℂ)
    (hD : ∀ y, ((fiber π₀ y).card:ℝ) ≤ D) :
    ∑ y, ‖fiberSum π₀ f y‖^2 ≤ D * ∑ x, ‖f x‖^2 := by
  rw [← sum_fiberwise univ π₀ (fun x => ‖f x‖^2),mul_sum]
  refine sum_le_sum fun y _ => ?_
  let S := fiber π₀ y
  have he := sum_mul_sq_le_sq_mul_sq S (fun _ => (1:ℝ)) (fun x => ‖f x‖)
  simp only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one] at he
  apply (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le S f) 2).trans
  exact he.trans (mul_le_mul_of_nonneg_right (hD _) (sum_nonneg fun _ _ => sq_nonneg _))

end
end EHWindow
