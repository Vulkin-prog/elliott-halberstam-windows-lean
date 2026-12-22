module

public import Windows.BoxLimit
public import Windows.ResidueTail
public import Windows.Growth
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open Finset Filter
open scoped Real Classical ComplexConjugate Topology
noncomputable section
namespace EHWindow
@[expose] public section

open MeasureTheory
open Complex (I)
open scoped ArithmeticFunction
variable {b t a u : ℝ} {q n L : ℕ} {χ : DC q} {s : ℂ}


/-! # Lemma 6.1

The error is uniform up to `q ≤ X` and has explicit dependence on the
translation. At conductor one the pole term has positive sign. -/

theorem explicit_window (hb : Admissible b) :
    ∃ C : ℝ, 0 < C ∧ ∀ {L : ℕ}, 0 < L → ∀ {q : ℕ} [NeZero q], (q:ℝ) ≤ X L →
      ∀ {χ : DC q}, χ.IsPrimitive → ∀ t : ℝ, |t| ≤ X L →
        ‖primeTwist b L t χ - ((if q = 1 then pole b L t else 0) - root L * Z b L t χ)‖ ≤
          C*X L^b*(L+|t|) := by
  obtain ⟨C,hC,h⟩ := left_integral hb
  obtain ⟨D,hD,hd⟩ := box_window hb
  refine ⟨C+D,by positivity,?_⟩
  intro L hL q _ hq χ hχ t ht
  obtain ⟨hg,hg'⟩ := h hL hq hχ t
  obtain ⟨r,hr,hc,hl⟩ := rectangle_limit hb hL t hχ hg
  let p := if q = 1 then pole b L t else 0
  let z := (root L:ℂ) * Z b L t χ
  let w := vertical (edge L) (contour b L t χ)
  let a := primeTwist b L t χ
  have he : ‖-a-w+p-z‖ ≤ D*L := by
    refine le_of_tendsto (((hl.add_const p).sub_const z).norm) ?_
    filter_upwards [hr.eventually (eventually_gt_atTop (|t|+T b))] with j hj
    rw [residues hb L t hχ (hc j).1 (hc j).2]
    unfold p z
    rw [sub_add_cancel]
    exact hd hL hq χ hχ t ht _ hj
  change ‖a-(p-z)‖ ≤ _
  rw [show a-(p-z) = -w - (-a-w+p-z) by abel]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_neg,add_mul,add_mul]
  exact add_le_add hg' (he.trans (mul_le_mul (le_mul_of_one_le_right hD.le (Xb_one hb L))
    (le_add_of_nonneg_right (abs_nonneg _)) (Nat.cast_nonneg _) (by have := X_pos L; positivity)))

theorem absorb_two (C k m : ℝ) (hc : 0 ≤ C) :
    ∀ᶠ L : ℕ in atTop, C * ((L:ℝ)^k + (L:ℝ)^m) ≤ (L:ℝ)^(max k m + 1) := by
  filter_upwards [eventually_real 1,eventually_real (2*C)] with L hL h
  have hl : 0 < (L:ℝ) := by linarith
  have h₁ := Real.rpow_le_rpow_of_exponent_le hL (le_max_left k m)
  have h₂ := Real.rpow_le_rpow_of_exponent_le hL (le_max_right k m)
  rw [Real.rpow_add_one hl.ne']
  nlinarith [mul_le_mul_of_nonneg_left (add_le_add h₁ h₂) hc,
    mul_le_mul_of_nonneg_left h (Real.rpow_nonneg hl.le (max k m))]

theorem lemma_6_1 (hb : Admissible b) (B : ℝ) :
    ∀ᶠ L : ℕ in atTop, ∀ {q : ℕ} [NeZero q], (q:ℝ) ≤ Q b L →
      ∀ {χ : DC q}, χ.IsPrimitive → ∀ t : ℝ, |t| ≤ (L:ℝ)^B →
        ‖primeTwist b L t χ - ((if q = 1 then pole b L t else 0) - root L * Z b L t χ)‖ ≤
          X L^b * (L:ℝ)^(max 1 B + 1) := by
  obtain ⟨C,hC,h⟩ := explicit_window hb
  filter_upwards [eventually_gt_atTop 0,poly_le_X B 0,absorb_two C 1 B hC.le] with L hL hx he
  rw [add_zero] at hx
  rw [Real.rpow_one] at he
  intro q _ hq χ hχ t ht
  apply (h hL (hq.trans (Q_le_X hb _)) hχ t (ht.trans hx)).trans
  rw [mul_comm C,mul_assoc]
  exact mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left (add_le_add le_rfl ht)
    hC.le).trans he) (Real.rpow_nonneg (X_pos _).le _)

end
end EHWindow
