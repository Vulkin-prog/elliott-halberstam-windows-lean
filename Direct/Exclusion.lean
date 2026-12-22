module

public import Direct.Pairs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open Finset Filter
open scoped Real Classical ComplexConjugate Topology
noncomputable section
namespace EHWindow.Direct
@[expose] public section

variable {q k L r : ℕ} {a t α θ b u v : ℝ}
/-! # The tuple exclusions via the dyadic estimate

Keep the factor 1 + V₂/q inside the sum. This allows the use of
the mean energy bound for the high moduli throughout §9.
-/

def penalty (b : ℝ) (L : ℕ) (t : ℝ) (q : ℕ) := 1 + V2 b L t q / q

theorem penalty_pos (b : ℝ) (L : ℕ) (t : ℝ) (q : ℕ) : 0 < penalty b L t q :=
  add_pos_of_pos_of_nonneg one_pos (div_nonneg (V2_nn ..) (Nat.cast_nonneg _))

theorem sqrt_cost [NeZero q] (b : ℝ) (L : ℕ) (t : ℝ) :
    √(V2 b L t q) ≤ √(q:ℝ) * penalty b L t q := by
  have hp : (0:ℝ) < q := by exact_mod_cast NeZero.pos q
  have hm := penalty_pos b L t q
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity,?_⟩
  rw [mul_pow,Real.sq_sqrt hp.le,← div_le_iff₀' hp,penalty]
  nlinarith [div_nonneg (V2_nn b L t q) hp.le,sq_nonneg (V2 b L t q / q)]

theorem penalty_sum (hb : Admissible b) (B : ℝ) :
    ∀ᶠ L : ℕ in atTop, ∀ t : ℝ, |t| ≤ (L:ℝ)^B →
      ∑ q ∈ retained b L, penalty b L t q / φ q ≤ (L:ℝ)^5 := by
  filter_upwards [high_energy hb B,eventually_real 2] with L he hl t ht
  have hs := retained_subset b L
  have hd := φ_sum_poly hl (hs.trans (moduli_mono (Q_le_X hb _)))
  have hh := he t ht hs
    (fun q hq => (root_low hb L).trans_lt (mem_filter.mp hq).2.1)
  have heq (q : ℕ) : penalty b L t q / φ q = 1/φ q + energy b L t q := by
    rw [penalty,add_div,energy,div_right_comm (V2 b L t q)]
  simp only [heq,sum_add_distrib]
  exact (add_le_add hd hh).trans (by
    linarith [mul_le_mul_of_nonneg_right hl (by positivity : 0 ≤ (L:ℝ)^4)])

theorem exclude_estimate [NeZero q] {R : ℝ} (hR : 0 ≤ R) (hr : 0 < r)
    (hP : Pmax b L t q ≤ τ q * root L * (L:ℝ)^u)
    (hV : √(V2 b L t q) ≤ √(q:ℝ)*R)
    (hE : relationLoss r q (coeffBox α L) (cutoffC θ L q) * √(q:ℝ) * τ q^(2*r-1) ≤
      root L * (L:ℝ)^v) :
    |Pmax b L t q ^ (2*r) - manyMax r α θ b L t q| ≤
      X L ^ r * ((L:ℝ)^v * ((L:ℝ)^u)^(2*r-1) * R) := by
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
    _ = (C * √(q:ℝ) * τ q^m) * (root L^m * ((L:ℝ)^u)^m * R) := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_right hE
      (show 0 ≤ root L^m * ((L:ℝ)^u)^m * R by positivity)).trans_eq (by unfold m; ring)

theorem exclude_uniform (hb : Admissible b) (hr : 0 < r) (ha : 0 < α) (hθ : α < θ)
    (A B : ℝ) (hB : 0 < B) :
    ∀ᶠ L : ℕ in atTop, ∀ t ∈ Grid L B, ∀ q ∈ moduli (Q b L), Regular L q →
      |Pmax b L t q ^ (2*r) - manyMax r α θ b L t q| ≤ X L ^ r * (L:ℝ)^(-A) * penalty b L t q := by
  obtain ⟨u,hP⟩ := primitive_bound hb B hB
  let m := 2*r-1
  let v := A + u * m
  filter_upwards [hP,cost_exponential ha hθ r m
    (by norm_num : (1:ℝ)/3 < 1/2),exp_save (by norm_num : (0:ℝ)<1/3) (ha.trans hθ) v,
    eventually_gt_atTop 0] with L hp he hs hl t ht q hq hR
  have := moduli_nz hq
  refine (exclude_estimate (penalty_pos b L t q).le hr (hp t ht q hq)
    (sqrt_cost b L t)
    ((he q (NeZero.pos _) hR).trans (mul_le_mul_of_nonneg_left hs (root_pos _).le))).trans_eq ?_
  have h : 0 < (L:ℝ) := by positivity
  rw [← Real.rpow_mul_natCast h.le,← Real.rpow_add h,← mul_assoc]
  congr 3
  unfold v m
  ring

theorem exclusion_equiv (hb : Admissible b) (hr : 0 < r) (ha : 0 < α) (hθ : α < θ) :
    completeTest b (retained b) r ↔ ManyCondition r α θ b := by
  apply close_saves (fun L => pow_nonneg (X_pos L).le r)
  intro A B hB
  filter_upwards [exclude_uniform hb hr ha hθ (A+5) B hB,penalty_sum hb B,eventually_gt_atTop 0]
    with L he hs hL t ht
  have hp := X_pos L
  have hl : 0 < (L:ℝ) := by positivity
  rw [← sum_sub_distrib]
  calc
    _ ≤ ∑ q ∈ retained b L, (X L ^ r * (L:ℝ)^(-(A+5))) * (penalty b L t q/φ q) := by
      apply (abs_sum_le_sum_abs _ _).trans
      refine sum_le_sum fun q hq => ?_
      rw [← sub_div,abs_div,abs_of_nonneg (φ_nn _),← mul_div_assoc]
      exact div_le_div_of_nonneg_right
        (he t ht q (retained_subset _ _ hq) (mem_filter.mp hq).2.2) (φ_nn _)
    _ ≤ _ := by
      rw [← mul_sum]
      apply power_absorb (pow_nonneg hp.le r) hl le_rfl
      · exact sum_nonneg fun q _ => div_nonneg (penalty_pos ..).le (φ_nn _)
      · rw [Real.rpow_ofNat]
        exact hs t (grid_bound hL ht)

end
end EHWindow.Direct
