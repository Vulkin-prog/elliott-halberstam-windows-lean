module

public import Direct.Limit
public import Direct.Residues
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open Finset Filter
open scoped Real Classical ComplexConjugate Topology
noncomputable section
namespace EHWindow.Direct
@[expose] public section

open MeasureTheory
open Complex (I)
open scoped ArithmeticFunction
open Zeta23 ThmE DirichletCharacter
variable {b t a u R C : ℝ} {q n L : ℕ} {χ : DC q} {s z : ℂ}
variable [NeZero q]


/-! # Lemma 6.1 by the contour in the paper

This proof shifts to Re s = −1/25. It controls the possible trivial
zero using its actual multiplicity, and the pole at one exactly.
It needs no critical-line theorem. -/

theorem explicit_window (hb : Admissible b) :
    ∃ C : ℝ, 0 < C ∧ ∀ {L : ℕ}, 0 < L → ∀ {q : ℕ} [NeZero q], (q:ℝ) ≤ X L →
      ∀ {χ : DC q}, χ.IsPrimitive → ∀ t : ℝ, |t| ≤ X L →
        ‖primeTwist b L t χ - ((if q = 1 then pole b L t else 0) - root L * Z b L t χ)‖ ≤
          C*X L^b*(L+|t|) := by
  obtain ⟨C,hC,h⟩ := left_integral hb
  obtain ⟨D,hD,hd⟩ := box_window hb
  refine ⟨C+(1+D),by positivity,?_⟩
  intro L hL q _ hq χ hχ t ht
  obtain ⟨hg,hg'⟩ := h hL hq hχ t
  obtain ⟨r,hr,hc,hl⟩ := rectangle_limit hb hL t hχ hg
  let p := if q = 1 then pole b L t else 0
  let z := (root L:ℂ) * Z b L t χ
  let w := vertical left (contour b L t χ)
  let a := primeTwist b L t χ
  have he : ‖-a-w+p-z‖ ≤ X L^b + D*L := by
    refine le_of_tendsto (((hl.add_const p).sub_const z).norm) ?_
    filter_upwards [hr.eventually (eventually_gt_atTop (|t|+T b))] with j hj
    rw [residues hb L t hχ (hc j).1 (hc j).2]
    unfold p z
    rw [sub_add_cancel]
    exact (norm_sub_le_norm_sub_add_norm_sub _ (residueSum b L t χ (boxZero hχ (r j))) _).trans
      (add_le_add (origin_cost hb L t hχ _) (hd hL hq χ hχ t ht _ hj))
  change ‖a-(p-z)‖ ≤ _
  rw [show a-(p-z) = -w - (-a-w+p-z) by abel]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_neg,add_mul,add_mul]
  have hx := X_pos L
  refine add_le_add hg' (he.trans ?_)
  rw [add_mul,add_mul,one_mul]
  have hl : 1 ≤ (L:ℝ) := by exact_mod_cast hL
  exact add_le_add (le_mul_of_one_le_right (by positivity) (by linarith [abs_nonneg t]))
    (mul_le_mul (le_mul_of_one_le_right hD.le (Xb_one hb L))
      (le_add_of_nonneg_right (abs_nonneg _)) (Nat.cast_nonneg _) (by positivity))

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
end EHWindow.Direct
