module

public import ProofNotes.Bounds
public import Windows.BandCount
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open Finset Filter
open scoped Real Classical ComplexConjugate Topology
noncomputable section
namespace EHWindow.Short
@[expose] public section

open Complex (I)
variable {b t H : ℝ} {q L : ℕ} {χ : DC q} {ρ : ℂ}

/-! # Changes smaller than any power of L on the whole conductor band -/

open Sieve

theorem Stable.small (h : Stable b H) (hb : Admissible b) (A : ℝ) :
    ∀ᶠ L : ℕ in atTop, ∀ q ∈ moduli (Q b L), ∀ χ ∈ prim q, ∀ t : ℝ, |t| ≤ X L/2 →
      ‖Z b L t χ - cut H b L t χ‖ ≤ (L:ℝ)^(-A) := by
  obtain ⟨C,hC,h⟩ := h
  filter_upwards [h,X_saving (show 0 < 1/2-b by linarith [hb.2]) C 1 A] with L he hl q hq χ hχ t ht
  have := moduli_nz hq
  have hx := X_pos L
  rw [Real.rpow_one,Real.rpow_sub hx,← Real.sqrt_eq_rpow] at hl
  refine (he (mem_moduli.mp hq).2 χ hχ t ht).trans ?_
  refine (mul_le_mul_of_nonneg_right hl (budget_pos b L).le).trans_eq ?_
  unfold budget
  field_simp [Real.rpow_pos_of_pos hx, Real.sqrt_pos.mpr hx]

theorem Stable.simple (h : Stable b H) (hb : Admissible b) :
    ∀ᶠ L : ℕ in atTop, ∀ q ∈ moduli (Q b L), ∀ χ ∈ prim q, ∀ t : ℝ, |t| ≤ X L/2 →
      ‖Z b L t χ‖ ≤ (L:ℝ)^2 ∧ ‖cut H b L t χ‖ ≤ (L:ℝ)^2 := by
  obtain ⟨C,_,hz⟩ := Z_uniform hb
  obtain ⟨D,_,hu⟩ := h.uniform hb
  filter_upwards [hz,hu,eventually_real C,eventually_real D] with L hL he hc hd q hq χ hχ t ht
  have := moduli_nz hq
  have hq' := (mem_moduli.mp hq).2
  rw [sq]
  exact ⟨(hL (hq'.trans (Q_le_X hb _)) χ hχ t ht).trans (by gcongr),
    (he hq' χ hχ t ht).trans (by gcongr)⟩

/-- Uniform error in a product of arbitrarily many complex numbers. -/
theorem product_error {ι : Type*} (s : Finset ι) {x y : ι → ℂ} {e D : ℝ}
    (he : 0 ≤ e) (hD : 1 ≤ D)
    (hx : ∀ i, ‖x i‖ ≤ D) (hy : ∀ i, ‖y i‖ ≤ D) (hd : ∀ i, ‖x i-y i‖ ≤ e) :
    ‖(∏ i ∈ s, x i)-(∏ i ∈ s, y i)‖ ≤ (s.card:ℝ)*D^s.card*e := by
  have hd' : 0 ≤ D := by linarith
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [prod_insert ha,prod_insert ha,card_insert_of_notMem ha]
    have hn : ‖∏ i ∈ s, y i‖ ≤ D^s.card := by
      rw [norm_prod,← prod_const]
      exact prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun i _ => hy i)
    rw [show x a*(∏ i ∈ s, x i)-y a*(∏ i ∈ s, y i) =
      x a*((∏ i ∈ s, x i)-(∏ i ∈ s, y i)) + (x a-y a)*(∏ i ∈ s, y i) by ring]
    refine (norm_add_le ..).trans ?_
    rw [norm_mul,norm_mul]
    refine (add_le_add (mul_le_mul (hx a) ih (norm_nonneg _) hd')
      (mul_le_mul (hd a) hn (norm_nonneg _) he)).trans ?_
    rw [pow_succ,Nat.cast_add,Nat.cast_one]
    nlinarith [mul_nonneg (sub_nonneg.mpr hD) (mul_nonneg he (pow_nonneg hd' s.card))]

end
end EHWindow.Short
