module

public import Windows.Response
public import Windows.CentreTest
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open Finset Filter
open scoped Real Classical ComplexConjugate Topology
noncomputable section
namespace EHWindow
@[expose] public section

open scoped ArithmeticFunction
variable {b t x y θ A B k σ : ℝ} {q n L : ℕ}


variable {M : ℕ}

theorem weighted_sum_saving (hb : Admissible b) {F : ℕ → ℝ} (hl : (2:ℝ) ≤ L)
    {Y : ℝ} (hy : 0 ≤ Y) (h : ∀ q ∈ moduli (Q b L), φ q * F q ≤ Y*(L:ℝ)^(-(A+4))) :
    ∑ q ∈ moduli (Q b L), F q ≤ Y * (L:ℝ)^(-A) := by
  have hp : (0:ℝ) < L := by linarith
  have he := φ_sum_poly hl (moduli_mono (Q_le_X hb _))
  rw [← Real.rpow_ofNat] at he
  refine le_trans ?_ (power_absorb hy hp le_rfl (sum_nonneg fun q _ =>
    div_nonneg zero_le_one (φ_nn q)) he)
  rw [mul_sum]
  refine sum_le_sum fun q hq => ?_
  have := moduli_nz hq
  rw [← mul_div_assoc,mul_one,le_div_iff₀ φ_pos,mul_comm]
  exact h q hq

theorem summed_error (hb : Admissible b) (A : ℝ) :
    ∀ᶠ L : ℕ in atTop, ∀ (a : ∀ q, UnitClass q) (g : ℕ → ℝ → ℂ),
      (∀ q ∈ moduli (Q b L), ∀ u, ‖g q u‖ ≤ (L:ℝ)^3) →
      (∀ q ∈ moduli (Q b L), ∀ u : ℝ, |u| ≤ L → ‖g q u‖ ≤ (L:ℝ)^(-(A+11))) →
      ∑ q ∈ moduli (Q b L), ‖response b L (a q) (g q)‖ ≤ X L * (L:ℝ)^(-A) := by
  filter_upwards [response_error_zero hb,response_error_one hb (A+8),
    (tends_Q hb).eventually (eventually_ge_atTop 1),eventually_real 1002,
    gap_saving (A+4+1+1+6)] with L h0 h1 hQ hl he a g hg hc
  have hx := X_pos L
  have hp : (0:ℝ) < L := by linarith
  refine weighted_sum_saving hb (by linarith) hx.le fun q hq => ?_
  have h := h1 _ (hg q hq) (by rw [show A+8+3 = A+11 by ring]; exact hc q hq)
  apply (response_interval hQ hq (by positivity) (by positivity) (h0 _ (hg q hq)) h).trans
  rw [mul_comm 2]
  apply power_absorb hx.le hp (k:=1) _ (by norm_num) (by rw [Real.rpow_one]; linarith)
  apply rpow_two_terms hx.le (by linarith)
  · rw [← mul_assoc,Q_budget]
    exact power_absorb hx.le hp (mul_le_mul_of_nonneg_left he hx.le) (by positivity) le_rfl
  · rw [show A+8 = A+4+1+1+2 by ring]
    exact power_absorb hx.le hp le_rfl (by positivity) (by rw [Real.rpow_two]; nlinarith)

theorem trig_sum (h : DiscreteTest b (Q b)) (A : ℝ) (hB : 0 < B) :
    ∀ᶠ L : ℕ in atTop, ∀ M : ℕ, 0 < M → (M:ℝ) ≤ (L:ℝ)^B →
      ∀ (a : ∀ q, UnitClass q) (f : ℕ → ℝ → ℂ),
      (∀ q ∈ moduli (Q b L), ∀ u, ‖f q u‖ ≤ (L:ℝ)^2) →
      ∑ q ∈ moduli (Q b L), ‖response b L (a q) (trig L M (f q))‖ ≤ X L*(L:ℝ)^(-A) := by
  filter_upwards [h (A+B+B+2) B hB,eventually_real 1] with L he hl M hp hM a f hf
  have hn : (0:ℝ) < L := by linarith
  have hx := X_pos L
  have hu : (M:ℝ) ≤ (L:ℝ)^(B+1) :=
    hM.trans (Real.rpow_le_rpow_of_exponent_le hl (by linarith))
  apply (sum_le_sum (fun q hq => response_le hp (by positivity) (hf q hq) b L (a q))).trans
  rw [sum_comm]
  apply le_trans (b := ∑ _ ∈ range M, X L * (L:ℝ)^(-(A+B)))
  · refine sum_le_sum fun i hi => ?_
    rw [sum_comm]
    apply le_trans (b := ∑ _ ∈ range M, X L*(L:ℝ)^(-(A+B+B)))
    · refine sum_le_sum fun j hj => ?_
      rw [← mul_sum,mul_comm]
      exact power_absorb hx.le hn (he _ (freq_grid hu hi hj)) (by positivity)
        (le_of_eq (Real.rpow_two _).symm)
    · rw [sum_const,card_range,nsmul_eq_mul,mul_comm]
      exact power_absorb hx.le hn le_rfl (by positivity) hM
  · rw [sum_const,card_range,nsmul_eq_mul,mul_comm]
    exact power_absorb hx.le hn le_rfl (by positivity) hM

/-- Each modulus may carry its own Lipschitz multiplier. All the
heights in the upper bound are still independent of this choice. -/
theorem response_test (hb : Admissible b) (h : Weighted b (Q b)) (A k : ℝ) :
    ∀ᶠ L : ℕ in atTop, ∀ (a : ∀ q, UnitClass q) (f : ℕ → ℝ → ℂ),
      (∀ q ∈ moduli (Q b L), ∀ u, ‖f q u‖ ≤ (L:ℝ)^2) →
      (∀ q ∈ moduli (Q b L), ∀ u v, ‖f q u-f q v‖ ≤ (L:ℝ)^k * |u-v|) →
      ∑ q ∈ moduli (Q b L), ‖response b L (a q) (f q)‖ ≤ X L*(L:ℝ)^(-A) := by
  have hd := (weighted_iff_discrete hb (Eventually.of_forall fun _ => le_rfl)).mp h
  obtain ⟨B,hB,ht⟩ := trig_scale k (A+1+11)
  filter_upwards [ht,trig_sum hd (A+1) hB,summed_error hb (A+1),eventually_real 2]
    with L he hu hs hl a f hf hk
  obtain ⟨M,hp,hm,hu'⟩ := he
  let g := fun q x => trig L M (f q) x - f q x
  have herr := hs a g (fun q hq u => by
    apply (norm_sub_le ..).trans
    apply (add_le_add (trig_norm hp (hf q hq) L u) (hf q hq u)).trans
    nlinarith [mul_le_mul_of_nonneg_left hl (sq_nonneg (L:ℝ))])
    (fun q hq => hu' (f q) (hk q hq))
  refine le_trans ?_ (rpow_two_terms (X_pos L).le hl (hu M hp hm a f hf) herr)
  rw [← sum_add_distrib]
  refine sum_le_sum fun q _ => ?_
  unfold g
  rw [← response_sub]
  exact norm_le_norm_add_norm_sub ..

end
end EHWindow
