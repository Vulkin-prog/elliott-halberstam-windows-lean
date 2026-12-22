module

public import ProofNotes.Nested
public import Windows.Transfer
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

/-! # Error in the sum over characters

The factor φ(q) lost by summing character by character is absorbed by
Q X^b = X exp(−L^(1/3)). There is no change in grid or modulus range. -/

def phase (H b : ℝ) (L : ℕ) (t : ℝ) (a : UnitClass q) (χ : DC q) :=
  conj (χ a.val) * cut H b L t χ

def project (H b : ℝ) (L : ℕ) (t : ℝ) (a : UnitClass q) :=
  ∑ χ ∈ prim q, phase H b L t a χ

def peak (H b : ℝ) (L : ℕ) (t : ℝ) (q : ℕ) :=
  maxNorm (project (q:=q) H b L t)

theorem peak_nn (H b : ℝ) (L : ℕ) (t : ℝ) (q : ℕ) :
    0 ≤ peak H b L t q := maxNorm_nn _

theorem phase_norm (H b : ℝ) (L : ℕ) (t : ℝ) (a : UnitClass q) (χ : DC q) :
    ‖phase H b L t a χ‖ = ‖cut H b L t χ‖ := by
  rw [phase,norm_mul,RCLike.norm_conj,χ.unit_norm_eq_one a,one_mul]

theorem max_dist {ι : Type*} [Finite ι] [Nonempty ι] {f g : ι → ℂ} {e : ℝ}
    (h : ∀ a, ‖f a - g a‖ ≤ e) : |maxNorm f - maxNorm g| ≤ e := by
  obtain ⟨i,hi⟩ := maxNorm_eq f
  obtain ⟨j,hj⟩ := maxNorm_eq g
  have ht (a) := abs_le.mp ((abs_norm_sub_norm_le (f a) (g a)).trans (h a))
  exact abs_le.mpr ⟨by linarith [(ht j).1,norm_le_maxNorm f j],
    by linarith [(ht i).2,norm_le_maxNorm g i]⟩

theorem peak_close [NeZero q] {e : ℝ} (he : 0 ≤ e)
    (h : ∀ χ ∈ prim q, ‖Z b L t χ - cut H b L t χ‖ ≤ e) :
    |Pmax b L t q - peak H b L t q| ≤ φ q * e := by
  refine max_dist fun a => ?_
  rw [P,project,← sum_sub_distrib]
  refine (norm_sum_le _ _).trans ((sum_le_card_nsmul _ _ e ?_).trans ?_)
  · intro χ hχ
    rw [phased,phase,← mul_sub,norm_mul,RCLike.norm_conj,χ.unit_norm_eq_one,one_mul]
    exact h _ hχ
  rw [nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr card_prim_le) he

theorem budget_balance (b : ℝ) (L : ℕ) :
    Q b L * budget b L = root L * Real.exp (-gap L) := by
  rw [budget,mul_div_assoc',Q_budget,← show root L = √(X L) from rfl,← root_mul]
  field_simp [ne_of_gt (root_pos L)]

theorem Stable.close (h : Stable b H) (A B : ℝ) :
    ∀ᶠ L : ℕ in atTop, ∀ t ∈ Grid L B, ∀ q ∈ moduli (Q b L),
      |Pmax b L t q - peak H b L t q| ≤ root L * (L:ℝ)^(-A) := by
  obtain ⟨C,hC,h⟩ := h
  filter_upwards [h,height_room B,eventually_real C,eventually_gt_atTop 0,
    gap_saving (A+2)] with L hc hB hL hl hg t ht q hq
  have : NeZero q := moduli_nz hq
  have hq' := (mem_moduli.mp hq).2
  have hb₀ := budget_pos b L
  have hc' : 0 < C := by linarith
  have hp : 0 < (L:ℝ) := by positivity
  have hx := root_pos L
  refine (peak_close (H:=H) (e:=C*L*budget b L) (by positivity)
    (fun χ hχ => hc hq' χ hχ _ ((grid_bound hl ht).trans hB))).trans ?_
  calc
    _ ≤ Q b L * ((L:ℝ)*L*budget b L) :=
      mul_le_mul ((φ_le _).trans hq') (by gcongr) (by positivity) (Q_pos _ _).le
    _ = root L * (Real.exp (-gap L) * (L:ℝ)^2) := by
      rw [← mul_assoc (root L),← budget_balance]; ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ hx.le
      refine (mul_le_mul_of_nonneg_right hg (sq_nonneg _)).trans_eq ?_
      rw [← Real.rpow_two,← Real.rpow_add hp,show -(A+2)+2 = -A by ring]

end
end EHWindow.Short
