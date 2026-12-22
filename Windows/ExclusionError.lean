module

public import Windows.Cost
public import Windows.Transfer
public import Windows.Remote
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open Finset Filter
open scoped Real Classical ComplexConjugate Topology
noncomputable section
namespace EHWindow
@[expose] public section

variable {q k L r : ℕ} {a t α θ b u v : ℝ}

/-! # Summing the cost of the exclusions at one common height -/

def retained (b : ℝ) (L : ℕ) :=
  (moduli (Q b L)).filter fun q : ℕ => low b L < (q:ℝ) ∧ Regular L q

theorem retained_subset (b : ℝ) (L : ℕ) : retained b L ⊆ moduli (Q b L) := filter_subset ..

def manyMax (r : ℕ) (α θ b : ℝ) (L : ℕ) (t : ℝ) (q : ℕ) :=
  tuplesMax r q (coeffBox α L) (cutoffC θ L q) b L t

def ManyCondition (r : ℕ) (α θ b : ℝ) :=
  Saves (fun L => X L^r) (fun L t => ∑ q ∈ retained b L, manyMax r α θ b L t q / φ q)

theorem sqrt_V2 (hb : Admissible b) (B : ℝ) :
    ∀ᶠ L : ℕ in atTop, ∀ t : ℝ, |t| ≤ (L:ℝ)^B → ∀ q ∈ moduli (X L),
      √(V2 b L t q) ≤ √(q:ℝ)*(L:ℝ)^2 := by
  obtain ⟨C,hC,h⟩ := Z_uniform hb
  filter_upwards [h,height_room B,eventually_real C] with L he hB hl t ht q hq
  have := moduli_nz hq
  have hV := V2_le_of_bound (fun χ hχ => he (mem_moduli.mp hq).2 χ hχ t (ht.trans hB))
  have hc : 0 ≤ C := by linarith
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity,?_⟩
  rw [mul_pow,Real.sq_sqrt (Nat.cast_nonneg _),mul_comm]
  exact ((div_le_iff₀ φ_pos).mp hV).trans (mul_le_mul (pow_le_pow_left₀ (by positivity)
    (by rw [sq]; gcongr) _) (φ_le _) (φ_nn _) (by positivity))

theorem exclude_estimate [NeZero q] (hr : 0 < r)
    (hP : Pmax b L t q ≤ τ q * root L * (L:ℝ)^u)
    (hV : √(V2 b L t q) ≤ √(q:ℝ)*(L:ℝ)^2)
    (hE : relationLoss r q (coeffBox α L) (cutoffC θ L q) * √(q:ℝ) * τ q^(2*r-1) ≤
      root L * (L:ℝ)^v) :
    |Pmax b L t q ^ (2*r) - manyMax r α θ b L t q| ≤
      X L ^ r * ((L:ℝ)^v * ((L:ℝ)^u)^(2*r-1) * (L:ℝ)^2) := by
  let C := relationLoss r q (coeffBox α L) (cutoffC θ L q)
  let m := 2*r - 1
  have hm : root L ^ m * root L = X L ^ r := by
    rw [← pow_succ,show m+1 = 2*r by unfold m; omega,pow_mul,root_sq]
  have hc : 0 ≤ C := relationLoss_nn ..
  have hp := root_pos L
  have ht := τ_nn q
  refine (excluded_max (cutoffC_nn θ L q)).trans ?_
  refine (mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Pmax_nn ..) hP m) hc)
    hV (Real.sqrt_nonneg _) (by positivity)).trans ?_
  rw [← hm]
  calc
    _ = (C * √(q:ℝ) * τ q^m) * (root L^m * ((L:ℝ)^u)^m * (L:ℝ)^2) := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_right hE
      (show 0 ≤ root L^m * ((L:ℝ)^u)^m * (L:ℝ)^2 by positivity)).trans_eq (by unfold m; ring)

theorem exclude_uniform (hb : Admissible b) (hr : 0 < r) (ha : 0 < α) (hθ : α < θ)
    (A B : ℝ) (hB : 0 < B) :
    ∀ᶠ L : ℕ in atTop, ∀ t ∈ Grid L B, ∀ q ∈ moduli (Q b L), Regular L q →
      |Pmax b L t q ^ (2*r) - manyMax r α θ b L t q| ≤ X L ^ r * (L:ℝ)^(-A) := by
  obtain ⟨u,hP⟩ := primitive_bound hb B hB
  let m := 2*r-1
  let v := A + u * m + 2
  filter_upwards [hP,sqrt_V2 hb B,cost_exponential ha hθ r m
    (by norm_num : (1:ℝ)/3 < 1/2),exp_save (by norm_num : (0:ℝ)<1/3) (ha.trans hθ) v,
    eventually_gt_atTop 0] with L hp hv he hs hl t ht q hq hR
  have := moduli_nz hq
  refine (exclude_estimate hr (hp t ht q hq)
    (hv t (grid_bound hl ht) q (moduli_mono (Q_le_X hb L) hq))
    ((he q (NeZero.pos _) hR).trans (mul_le_mul_of_nonneg_left hs (root_pos _).le))).trans_eq ?_
  have h : 0 < (L:ℝ) := by positivity
  rw [← Real.rpow_mul_natCast h.le,← Real.rpow_add h,← Real.rpow_two,← Real.rpow_add h]
  congr 2
  unfold v m
  ring

theorem exclusion_equiv (hb : Admissible b) (hr : 0 < r) (ha : 0 < α) (hθ : α < θ) :
    completeTest b (retained b) r ↔ ManyCondition r α θ b := by
  apply close_saves (fun L => pow_nonneg (X_pos L).le r)
  intro A B hB
  filter_upwards [exclude_uniform hb hr ha hθ (A+4) B hB,eventually_real 2] with L he hL t ht
  have hp := X_pos L
  have hl : 0 < (L:ℝ) := by linarith
  rw [← sum_sub_distrib]
  calc
    _ ≤ ∑ q ∈ retained b L, (X L ^ r * (L:ℝ)^(-(A+4))) * (1/φ q) := by
      apply (abs_sum_le_sum_abs _ _).trans
      refine sum_le_sum fun q hq => ?_
      rw [← sub_div,abs_div,abs_of_nonneg (φ_nn _),mul_one_div]
      exact div_le_div_of_nonneg_right
        (he t ht q (retained_subset _ _ hq) (mem_filter.mp hq).2.2) (φ_nn _)
    _ ≤ _ := by
      rw [← mul_sum]
      have h := (retained_subset b L).trans (moduli_mono (Q_le_X hb L))
      refine (mul_le_mul_of_nonneg_left (φ_sum_poly hL h) (by positivity)).trans_eq ?_
      rw [mul_assoc,← Real.rpow_natCast (L:ℝ) 4,← Real.rpow_add hl]
      congr 2
      norm_num

end
end EHWindow
