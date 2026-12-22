module

public import ProofNotes.Products
public import ProofNotes.Bounds
public import Direct.Tuples
public import ProofNotes.Uniform
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open Finset Filter
open scoped Real Classical ComplexConjugate Topology
noncomputable section
namespace EHWindow.Short
@[expose] public section

variable {q k L r : ℕ} {a t α θ H b u v : ℝ}

/-! # Summing the exclusion error at the smaller radius

Apply the quantitative bound of §9 on the original modulus set. The only
analytic inputs in the sum are the peak estimate and the energy sum for the original cutoff.
The subgroups, thresholds and the cost estimate are unchanged. -/

def manyMax (r : ℕ) (α θ H b : ℝ) (L : ℕ) (t : ℝ) (q : ℕ) :=
  tuplesMax r q (coeffBox α L) (cutoffC θ L q) H b L t

def ManyCondition (r : ℕ) (α θ H b : ℝ) :=
  Saves (fun L => X L^r) (fun L t => ∑ q ∈ retained b L, manyMax r α θ H b L t q / φ q)

def cost (b : ℝ) (L : ℕ) (t : ℝ) (q : ℕ) := 2 * Direct.penalty b L t q

theorem cost_pos (b : ℝ) (L : ℕ) (t : ℝ) (q : ℕ) : 0 < cost b L t q :=
  mul_pos zero_lt_two (Direct.penalty_pos ..)

theorem cost_sum (hb : Admissible b) (B : ℝ) :
    ∀ᶠ L : ℕ in atTop, ∀ t : ℝ, |t| ≤ (L:ℝ)^B →
      ∑ q ∈ retained b L, cost b L t q / φ q ≤ (L:ℝ)^6 := by
  filter_upwards [Direct.penalty_sum hb B,eventually_real 2] with L he hl t ht
  simp only [cost,mul_div_assoc,← mul_sum]
  rw [pow_succ _ 5,mul_comm _ (L:ℝ)]
  exact mul_le_mul hl (he t ht)
    (sum_nonneg fun _ _ => div_nonneg (Direct.penalty_pos ..).le (φ_nn _)) (by positivity)

theorem root_cost [NeZero q] (he : ∀ χ ∈ prim q, ‖Z b L t χ - cut H b L t χ‖ ≤ 1) :
    √(energy H b L t q) ≤ √(q:ℝ)*cost b L t q := by
  have hp : (0:ℝ) < q := by exact_mod_cast NeZero.pos q
  have hc := cost_pos b L t q
  have hh := energy_change he
  rw [div_le_iff₀ φ_pos,mul_assoc,add_mul,div_mul_cancel₀ _ (ne_of_gt φ_pos),
    one_pow,one_mul] at hh
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity,hh.trans ?_⟩
  have hu := φ_le q
  rw [mul_pow,Real.sq_sqrt hp.le,cost,mul_pow,Direct.penalty]
  have h₀ : (0:ℝ) ≤ V2 b L t q / q := div_nonneg (V2_nn ..) hp.le
  calc
    _ ≤ 4*((q:ℝ)*(1 + V2 b L t q/q)) := by
      rw [mul_add (q:ℝ),mul_one,mul_comm (q:ℝ) (_ / _),div_mul_cancel₀ _ hp.ne']
      linarith
    _ ≤ _ := by
      have h := mul_le_mul_of_nonneg_left (show 1 + V2 b L t q / q ≤
        (1 + V2 b L t q/q)^2 by nlinarith) hp.le
      linarith

theorem Stable.pay (hst : Stable b H) (hb : Admissible b) (B : ℝ) :
    ∀ᶠ L : ℕ in atTop, ∀ t : ℝ, |t| ≤ (L:ℝ)^B → ∀ q ∈ moduli (Q b L),
      √(energy H b L t q) ≤ √(q:ℝ)*cost b L t q := by
  filter_upwards [hst.small hb 0,height_room B] with L he hh t ht q hq
  have := moduli_nz hq
  exact root_cost fun χ hχ => by
    simpa only [neg_zero,Real.rpow_zero] using he q hq χ hχ t (ht.trans hh)

theorem exclude_estimate [NeZero q] {R : ℝ} (hR : 0 ≤ R) (hr : 0 < r)
    (hP : peak H b L t q ≤ τ q * root L * (L:ℝ)^u)
    (hV : √(energy H b L t q) ≤ √(q:ℝ)*R)
    (hE : relationLoss r q (coeffBox α L) (cutoffC θ L q) * √(q:ℝ) * τ q^(2*r-1) ≤
      root L * (L:ℝ)^v) :
    |peak H b L t q ^ (2*r) - manyMax r α θ H b L t q| ≤
      X L ^ r * ((L:ℝ)^v * ((L:ℝ)^u)^(2*r-1) * R) := by
  let C := relationLoss r q (coeffBox α L) (cutoffC θ L q)
  let m := 2*r - 1
  have hm : root L ^ m * root L = X L ^ r := by
    rw [← pow_succ,show m+1 = 2*r by unfold m; omega,pow_mul,root_sq]
  have hc : 0 ≤ C := relationLoss_nn ..
  have hp := root_pos L
  have ht := τ_nn q
  refine (excluded_max (cutoffC_nn θ L q)).trans ?_
  refine (mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (peak_nn ..) hP m) hc)
    hV (Real.sqrt_nonneg _) (by positivity)).trans ?_
  rw [← hm]
  calc
    _ = (C * √(q:ℝ) * τ q^m) * (root L^m * ((L:ℝ)^u)^m * R) := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_right hE
      (show 0 ≤ root L^m * ((L:ℝ)^u)^m * R by positivity)).trans_eq (by unfold m; ring)

theorem exclude_uniform (hst : Stable b H) (hb : Admissible b) (hr : 0 < r) (ha : 0 < α) (hθ : α < θ)
    (A B : ℝ) (hB : 0 < B) :
    ∀ᶠ L : ℕ in atTop, ∀ t ∈ Grid L B, ∀ q ∈ moduli (Q b L), Regular L q →
      |peak H b L t q ^ (2*r) - manyMax r α θ H b L t q| ≤ X L ^ r * (L:ℝ)^(-A) * cost b L t q := by
  obtain ⟨u,hP⟩ := hst.peak_bound (Direct.primitive_bound hb) B hB
  let m := 2*r-1
  let v := A + u * m
  filter_upwards [hP,hst.pay hb B,cost_exponential ha hθ r m
    (by norm_num : (1:ℝ)/3 < 1/2),exp_save (by norm_num : (0:ℝ)<1/3) (ha.trans hθ) v,
    eventually_gt_atTop 0] with L hp hv he hs hl t ht q hq hR
  have := moduli_nz hq
  refine (exclude_estimate (cost_pos b L t q).le hr (hp t ht q hq)
    (hv t (grid_bound hl ht) q hq)
    ((he q (NeZero.pos _) hR).trans (mul_le_mul_of_nonneg_left hs (root_pos _).le))).trans_eq ?_
  have h : 0 < (L:ℝ) := by positivity
  rw [← Real.rpow_mul_natCast h.le,← Real.rpow_add h,← mul_assoc]
  congr 3
  unfold v m
  ring

theorem exclusion_equiv (hst : Stable b H) (hb : Admissible b) (hr : 0 < r) (ha : 0 < α) (hθ : α < θ) :
    complete H b (retained b) r ↔ ManyCondition r α θ H b := by
  apply close_saves (fun L => pow_nonneg (X_pos L).le r)
  intro A B hB
  filter_upwards [exclude_uniform hst hb hr ha hθ (A+6) B hB,cost_sum hb B,eventually_gt_atTop 0]
    with L he hs hL t ht
  have hp := X_pos L
  have hl : 0 < (L:ℝ) := by positivity
  rw [← sum_sub_distrib]
  calc
    _ ≤ ∑ q ∈ retained b L, (X L ^ r * (L:ℝ)^(-(A+6))) * (cost b L t q/φ q) := by
      apply (abs_sum_le_sum_abs _ _).trans
      refine sum_le_sum fun q hq => ?_
      rw [← sub_div,abs_div,abs_of_nonneg (φ_nn _),← mul_div_assoc]
      exact div_le_div_of_nonneg_right
        (he t ht q (retained_subset _ _ hq) (mem_filter.mp hq).2.2) (φ_nn _)
    _ ≤ _ := by
      rw [← mul_sum]
      apply power_absorb (pow_nonneg hp.le r) hl le_rfl
      · exact sum_nonneg fun q _ => div_nonneg (cost_pos ..).le (φ_nn _)
      · rw [Real.rpow_ofNat]
        exact hs t (grid_bound hL ht)

end
end EHWindow.Short
