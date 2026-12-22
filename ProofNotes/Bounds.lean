module

public import ProofNotes.Energy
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

/-! # Inputs for the conductor exclusions -/

theorem Stable.peak_bound (h : Stable b H) (hP : PrimitiveBound b)
    (B : ℝ) (hB : 0 < B) :
    ∃ d : ℝ, ∀ᶠ L : ℕ in atTop, ∀ t ∈ Grid L B, ∀ q ∈ moduli (Q b L),
      peak H b L t q ≤ τ q * root L * (L:ℝ)^d := by
  obtain ⟨d,hP⟩ := hP B hB
  refine ⟨d+1,?_⟩
  filter_upwards [hP,h.close (-d) B,eventually_real 2] with L hp he hl t ht q hq
  have hc := (abs_le.mp (he t ht q hq)).1
  rw [neg_neg] at hc
  have hl' : 0 < (L:ℝ) := by linarith
  have hx := root_pos L
  have hτ := τ_one_le (mem_moduli.mp hq).1
  have hh : root L * (L:ℝ)^d ≤ τ q * root L * (L:ℝ)^d :=
    mul_le_mul_of_nonneg_right (le_mul_of_one_le_left hx.le hτ) (by positivity)
  have ht' := τ_nn q
  rw [Real.rpow_add hl',Real.rpow_one,← mul_assoc]
  exact (show peak H b L t q ≤ τ q * root L * (L:ℝ)^d * 2 by
    linarith [hp t ht q hq]).trans (mul_le_mul_of_nonneg_left hl (by positivity))

theorem Stable.uniform (h : Stable b H) (hb : Admissible b) :
    ∃ D : ℝ, 1 ≤ D ∧ ∀ᶠ L : ℕ in atTop, ∀ {q : ℕ} [NeZero q], (q:ℝ) ≤ Q b L →
      ∀ χ ∈ prim q, ∀ t : ℝ, |t| ≤ X L/2 → ‖cut H b L t χ‖ ≤ D*L := by
  obtain ⟨C,hC,h⟩ := h
  obtain ⟨D,hD,h₂⟩ := Z_uniform hb
  refine ⟨C+D,by linarith,?_⟩
  filter_upwards [h,h₂] with L he hz
  intro q _ hq χ hχ t ht
  have hc : 0 ≤ C := by linarith
  have ha := (abs_norm_sub_norm_le _ _).trans ((he hq χ hχ t ht).trans
    (mul_le_of_le_one_right (by positivity) (budget_le_one hb L)))
  linarith [(abs_le.mp ha).1,hz (hq.trans (Q_le_X hb L)) χ hχ t ht]

theorem Stable.sqrt_energy (h : Stable b H) (hb : Admissible b) (B : ℝ) :
    ∀ᶠ L : ℕ in atTop, ∀ t : ℝ, |t| ≤ (L:ℝ)^B → ∀ q ∈ moduli (Q b L),
      √(energy H b L t q) ≤ √(q:ℝ)*(L:ℝ)^2 := by
  obtain ⟨D,hD,h⟩ := h.uniform hb
  filter_upwards [h,height_room B,eventually_real D] with L he hB hl t ht q hq
  have := moduli_nz hq
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity,?_⟩
  rw [mul_pow,Real.sq_sqrt (Nat.cast_nonneg _)]
  have hh (χ) (hχ : χ ∈ prim q) : ‖cut H b L t χ‖^2 ≤ ((L:ℝ)^2)^2 :=
    pow_le_pow_left₀ (norm_nonneg _) ((he (mem_moduli.mp hq).2 χ hχ t (ht.trans hB)).trans
      (by rw [sq];gcongr)) _
  refine (sum_le_sum hh).trans ?_
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right
    ((Nat.cast_le.mpr card_prim_le).trans (φ_le q)) (sq_nonneg _)

end
end EHWindow.Short
