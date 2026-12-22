module

public import Direct.One
public import Direct.Level
public import Windows.Reverse
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open Finset Filter
open scoped Real Classical ComplexConjugate Topology
noncomputable section
namespace EHWindow.Direct
@[expose] public section

open scoped ArithmeticFunction
open DirichletCharacter
variable {b t x y θ A B k σ : ℝ} {q n L r : ℕ} {χ : DC q}
variable {V : ℕ → ℝ} {S : ℕ → Finset ℕ}

/-! # Proposition 5.1 with the classical maximal estimate at modulus one

The same finite Fourier approximation works on one scale. Only the
restoration of the main term needs a sharp prime number theorem.
-/

variable {D : ℝ}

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

theorem smooth_test (hb : Admissible b) (h : Weighted b (Q b)) (A : ℝ) (hD : 0 ≤ D) :
    ∀ᶠ L : ℕ in atTop, ∀ (a : ∀ q, UnitClass q) (y : ℕ → ℝ),
      (∀ q ∈ moduli (Q b L), y q ≤ Y b L * Real.exp 2) →
      ∑ q ∈ moduli (Q b L), |smoothed b L ((L:ℝ)^D) (y q) (a q)| ≤ Y b L*(L:ℝ)^(-A) := by
  filter_upwards [smooth_eq hb,response_test hb h A (D+5),divider_regular hb hD]
    with L he hr hf a y hy
  let g := fun q => divider b L ((L:ℝ)^D) (y q / Y b L)
  have hu (q : ℕ) (hq : q ∈ moduli (Q b L)) : y q/Y b L ≤ Real.exp 2 :=
    (div_le_iff₀ (Y_pos ..)).mpr (by rw [mul_comm]; exact hy q hq)
  have hh := hr a g (fun q hq => (hf _ (hu _ hq)).1) (fun q hq => (hf _ (hu _ hq)).2)
  have hx := X_pos L
  have hp := Y_pos b L
  apply le_of_mul_le_mul_left _ (div_pos hx hp)
  rw [← mul_assoc,div_mul_cancel₀ _ hp.ne',mul_sum]
  apply le_trans _ hh
  refine sum_le_sum fun q hq => ?_
  unfold g
  rw [he _ (by positivity) _ (hy _ hq),norm_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos (div_pos hx hp),Complex.norm_real,Real.norm_eq_abs]

theorem prefixes_at_scale (hb : Admissible b) (h : Weighted b (Q b)) (hA : 0 < A) :
    ∀ᶠ L : ℕ in atTop, ∀ y : ℕ → ℝ,
      (∀ q ∈ moduli (Q b L), y q ∈ Set.Icc 0 (Y b L * Real.exp 2)) →
      ∑ q ∈ moduli (Q b L), prefixMax (y q) q ≤ Y b L * (L:ℝ)^(-A) := by
  filter_upwards [edge_sum hb (A+1),smooth_test hb h (A+1) (show 0 ≤ A+1+7 by linarith),
    eventually_real 2] with L he hs hl y hy
  choose a ha using fun q => maxNorm_eq (fun a : UnitClass q => (prefixSum (y q) a:ℂ))
  apply le_trans _ (rpow_two_terms (Y_pos b L).le hl (he a y hy)
    (hs a y (fun q hq => (hy q hq).2)))
  rw [← sum_add_distrib]
  refine sum_le_sum fun q _ => ?_
  rw [prefixMax, ha q,Complex.norm_real,Real.norm_eq_abs]
  simpa only [Real.norm_eq_abs] using
    norm_le_norm_sub_add (prefixSum (y q) (a q))
      (smoothed b L ((L:ℝ)^(A+1+7)) (y q) (a q))

theorem pnt_at_scale (hb : Admissible b) (A : ℝ) :
    ∀ᶠ L : ℕ in atTop, ∀ y : ℝ, y ∈ Set.Icc 0 (Y b L * Real.exp 2) →
      sharpMax y 1 ≤ Y b L*(L:ℝ)^(-A) := by
  have hh : Tendsto (fun L => Y b L * Real.exp 2) atTop atTop :=
    tendsto_atTop_mono (fun L => le_mul_of_one_le_right (Y_pos b L).le
      (Real.one_le_exp_iff.mpr (by norm_num))) (tends_Y hb)
  let k := max 0 A
  have hk : 0 ≤ k := le_max_left ..
  filter_upwards [hh.eventually (maximal_one (k+1) (by linarith)),
    eventually_real (Real.exp 2),eventually_real 1] with L he hl hL y hy
  have hp := Y_pos b L
  have hl' : 0 < (L:ℝ) := by linarith
  have hd : (L:ℝ) ≤ Real.log (Y b L * Real.exp 2) := by
    refine le_trans (b:=Real.log (X L)) (log_X L).ge ?_
    exact Real.log_le_log (X_pos _) ((Y_ge_X hb L).trans
      (le_mul_of_one_le_right hp.le (Real.one_le_exp_iff.mpr (by norm_num))))
  have h₁ : Real.log (Y b L * Real.exp 2) ^ (-(k+1)) ≤ (L:ℝ)^(-(k+1)) := by
    rw [Real.rpow_neg (hl'.le.trans hd),Real.rpow_neg hl'.le]
    have := hl'.trans_le hd
    exact (inv_le_inv₀ (by positivity) (by positivity)).mpr
      (Real.rpow_le_rpow hl'.le hd (by linarith))
  refine (he y hy).trans ((mul_le_mul_of_nonneg_left h₁ (by positivity)).trans ?_)
  rw [mul_right_comm]
  apply (power_absorb hp.le hl' (k:=1) le_rfl (Real.exp_pos _).le
    (by rwa [Real.rpow_one])).trans
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hL
    (neg_le_neg (le_max_right ..))) hp.le

theorem sharp_at_scale (hb : Admissible b) (h : Weighted b (Q b)) (hA : 0 < A) :
    ∀ᶠ L : ℕ in atTop, ∀ y : ℕ → ℝ,
      (∀ q ∈ moduli (Q b L), y q ∈ Set.Icc 0 (Y b L * Real.exp 2)) →
      ∑ q ∈ moduli (Q b L), sharpMax (y q) q ≤ Y b L * (L:ℝ)^(-A) := by
  filter_upwards [prefixes_at_scale hb h (show 0 < A+1 by linarith),pnt_at_scale hb (A+1+4),
    eventually_real 2] with L he hp hl y hy
  apply (sum_le_sum (fun q _ => sharp_prefix (y q) q)).trans
  rw [sum_add_distrib]
  apply rpow_two_terms (Y_pos b L).le hl (he y hy)
  refine weighted_sum_saving hb hl (Y_pos b L).le fun q hq => ?_
  have := moduli_nz hq
  rw [mul_div_cancel₀ _ φ_pos.ne']
  exact hp _ (hy _ hq)

theorem proposition_5_1 (hb : Admissible b) (h : Weighted b (Q b)) (ht : θ < level b) :
    MaxLevel θ := by
  rcases le_or_gt 0 θ with hθ|hθ
  · intro A hA
    filter_upwards [chosen_moduli hb hθ ht,chosen_saving hb hA,eventually_ge_atTop 1,
      (chooseScale_tendsto hb).eventually (sharp_at_scale hb h (show 0 < A+1 by linarith))]
      with x hh he hx hs y hy
    let T := moduli (x^θ)
    let z := fun q => if q ∈ T then y q else 0
    obtain ⟨_,hu⟩ := chosen_bracket hb hx
    have hz : ∀ q ∈ moduli (Q b (chooseScale b x)),
        z q ∈ Set.Icc 0 (Y b (chooseScale b x) * Real.exp 2) := by
      intro q _
      unfold z
      split
      next hq => exact ⟨(hy q hq).1,(hy q hq).2.trans hu⟩
      next => exact ⟨le_rfl,by linarith⟩
    refine le_trans ?_ ((hs z hz).trans he)
    have h' : (∑ q ∈ T, sharpMax (y q) q) = ∑ q ∈ T, sharpMax (z q) q :=
      sum_congr rfl fun q hq => by simp [z,hq]
    change (∑ q ∈ T, sharpMax (y q) q) ≤ _
    rw [h']
    exact sum_le_sum_of_subset_of_nonneg (moduli_mono hh) (fun _ _ _ => sharpMax_nn ..)
  · exact max_below_half (by linarith)

end
end EHWindow.Direct
