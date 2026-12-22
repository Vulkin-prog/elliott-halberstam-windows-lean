module

public import Windows.InnerArc
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open Finset Filter
open scoped Real Classical ComplexConjugate Topology
noncomputable section
namespace EHWindow
@[expose] public section


namespace Strip

open Complex (I)
variable {U T η D c₀ c₁ p₀ p₁ v : ℝ} {z : ℂ}

/-! # Exact finite supremum for the strip problem -/

/-- The optimum is a supremum. The logarithmic data may jump at the
four endpoints while every function in the comparison is continuous. -/
theorem sharp_strip (hT : 0 < T) (hp₀ : 0 ≤ p₀) (hp₁ : 0 ≤ p₁) (c₀ c₁ : ℝ) :
    IsLUB {v : ℝ | ∃ G, Fits T c₀ c₁ p₀ p₁ G ∧ v = ‖G (1/2)‖}
      (Real.exp ((c₀+c₁+p₀+p₁)/2 - (p₀+p₁) * tail T)) := by
  constructor
  · rintro _ ⟨G,⟨hd,hb,hl,hr⟩,rfl⟩
    exact finite_strip hd hb hp₀ hp₁ hl hr hT.le
  intro v hv
  let f (u : ℝ) := Real.exp ((c₀+c₁+p₀+p₁)/2 - (p₀+p₁) * tail u)
  have hf : Continuous f := by unfold f tail radius; fun_prop
  refine le_of_tendsto
    (tendsto_nhdsWithin_of_tendsto_nhds (s := Set.Iio T) (hf.tendsto T)) ?_
  filter_upwards [Ioo_mem_nhdsLT hT] with U hU
  let D := min (radius U - radius T) (radius (-T) - radius (-U))
  have hD : 0 < D := lt_min (sub_pos.mpr (radius_anti hU.2))
    (sub_pos.mpr (radius_anti (neg_lt_neg hU.2)))
  let g (η : ℝ) := Real.exp ((c₀+c₁)/2 + (p₀+p₁) * (mid η U - allowance η D))
  have hg : ContinuousAt g 0 := by
    unfold g mid allowance
    fun_prop (disch := norm_num)
  have he : f U = g 0 := by
    unfold f g
    rw [mid_zero]
    simp only [allowance,zero_div,Real.arctan_zero,mul_zero,sub_zero]
    congr 1
    ring
  rw [he]
  refine le_of_tendsto
    (tendsto_nhdsWithin_of_tendsto_nhds (s := Set.Ioi (0 : ℝ)) hg.tendsto) ?_
  filter_upwards [self_mem_nhdsWithin] with η hη
  obtain ⟨G,hG,hg'⟩ := inner_test hp₀ hp₁ hη hD (min_le_left _ _) (min_le_right _ _) c₀ c₁
  exact hv ⟨G,hG,hg'.symm⟩

end Strip

open Strip
variable {b a x t c : ℝ}

theorem minWidth_pos (hb : Admissible b) (ha : 0 ≤ a) : 0 < MinWidth b a := by
  by_contra! h
  have ht := tail_anti.antitone h
  have hz : tail 0 = 1/2 := by
    rw [tail,radius,mul_zero,Real.exp_zero,Real.arctan_one]
    field_simp
    ring
  have h' := mul_le_mul_of_nonneg_left ht (by linarith : 0 ≤ 1+a)
  rw [tail_minWidth hb ha,hz] at h'
  linarith [hb.2]

/-- Every fixed width at or above the threshold works even with exact
edge bounds, for any of the left-tail gains and every scale above one. -/
theorem extremal_test (hb : Admissible b) (ha : 0 ≤ a) (ht : MinWidth b a ≤ t)
    (hx : 1 < x) (hc : c < 1) :
    ∃ G : ℂ → ℂ, DiffContOnCl ℂ G Ω ∧ (∃ C, ∀ z ∈ Ω, ‖G z‖ ≤ C) ∧ c < ‖G (1/2)‖ ∧
    (∀ z : ℂ, z.re = 0 → ‖G z‖ ≤ x^b ∧ (t ≤ |z.im| → ‖G z‖ ≤ x^(b-a))) ∧
    (∀ z : ℂ, z.re = 1 → ‖G z‖ ≤ 1 ∧ (t ≤ |z.im| → ‖G z‖ ≤ x^(-1:ℝ))) := by
  have hp := Real.log_pos hx
  have h := sharp_strip ((minWidth_pos hb ha).trans_le ht) (mul_nonneg hp.le ha) hp.le
    (Real.log x * (b-a)) (-Real.log x)
  have hs := mul_le_mul_of_nonneg_left (tail_anti.antitone ht) (by linarith : 0 ≤ 1+a)
  rw [tail_minWidth hb ha] at hs
  obtain ⟨v,⟨G,⟨hd,hB,hl,hr⟩,rfl⟩,hv,_⟩ := h.exists_between
    (hc.trans_le (Real.one_le_exp_iff.mpr (by linarith [mul_le_mul_of_nonneg_left hs hp.le])))
  refine ⟨G,hd,hB,hv,?_,?_⟩
  · intro z hz
    have hu := hl z hz
    rw [show Real.log x * (b-a) + Real.log x * a = Real.log x * b by ring] at hu
    simpa only [Real.rpow_def_of_pos (zero_lt_one.trans hx)] using hu
  · intro z hz
    simpa only [Real.rpow_def_of_pos (zero_lt_one.trans hx),neg_add_cancel,Real.exp_zero,
      mul_neg,mul_one] using hr z hz

def stripExponent (b a t : ℝ) := b/2 - (1+a) * tail t

theorem near_optimal (b : ℝ) (ha : 0 ≤ a) (ht : 0 < t) (hx : 1 < x) :
    ∃ G : ℂ → ℂ, DiffContOnCl ℂ G Ω ∧ (∃ C, ∀ z ∈ Ω, ‖G z‖ ≤ C) ∧
      Real.exp (Real.log x * stripExponent b a t - 1) ≤ ‖G (1/2)‖ ∧
      (∀ z : ℂ, z.re = 0 → ‖G z‖ ≤ x^b ∧ (t ≤ |z.im| → ‖G z‖ ≤ x^(b-a))) ∧
      (∀ z : ℂ, z.re = 1 → ‖G z‖ ≤ 1 ∧ (t ≤ |z.im| → ‖G z‖ ≤ x^(-1:ℝ))) := by
  have hp := Real.log_pos hx
  have h := sharp_strip ht (mul_nonneg hp.le ha) hp.le (Real.log x * (b-a)) (-Real.log x)
  obtain ⟨v,⟨G,⟨hd,hB,hl,hr⟩,rfl⟩,hv,_⟩ := h.exists_between
    (b:=Real.exp (Real.log x * stripExponent b a t - 1))
    (Real.exp_lt_exp.mpr (by unfold stripExponent; linarith))
  refine ⟨G,hd,hB,hv.le,?_,?_⟩
  · intro z hz
    have hu := hl z hz
    rw [show Real.log x * (b-a) + Real.log x * a = Real.log x * b by ring] at hu
    simpa only [Real.rpow_def_of_pos (zero_lt_one.trans hx)] using hu
  · intro z hz
    simpa only [Real.rpow_def_of_pos (zero_lt_one.trans hx),neg_add_cancel,Real.exp_zero,
      mul_neg,mul_one] using hr z hz

theorem almost_nonnegative (hb : Admissible b) (ha : 0 ≤ a) {t : ℝ → ℝ}
    (ht : ∀ w < MinWidth b a, ∀ᶠ x in atTop, w ≤ t x) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ x in atTop, -ε ≤ stripExponent b a (t x) := by
  have hf : Continuous (stripExponent b a) := by unfold stripExponent tail radius; fun_prop
  have he : -ε < stripExponent b a (MinWidth b a) := by
    rw [stripExponent,tail_minWidth hb ha]
    linarith
  have hw' : ∀ᶠ u in 𝓝[<] (MinWidth b a), u < MinWidth b a := self_mem_nhdsWithin
  obtain ⟨w,hw,hh⟩ := (hw'.and
    ((hf.tendsto _).eventually (eventually_gt_nhds he) |>.filter_mono
      nhdsWithin_le_nhds)).exists
  filter_upwards [ht w hw] with x hx
  exact hh.le.trans (sub_le_sub_left (mul_le_mul_of_nonneg_left (tail_anti.antitone hx)
    (by linarith : 0 ≤ 1+a)) _)

theorem realize_lower_limit (hb : Admissible b) (ha : 0 ≤ a) {t : ℝ → ℝ}
    (ht : ∀ w < MinWidth b a, ∀ᶠ x in atTop, w ≤ t x) :
    ∃ G : ℝ → ℂ → ℂ,
      (∀ᶠ x in atTop, 0 ≤ t x ∧ DiffContOnCl ℂ (G x) Ω ∧
        (∃ C, ∀ z ∈ Ω, ‖G x z‖ ≤ C) ∧
        (∀ z : ℂ, z.re = 0 → ‖G x z‖ ≤ x^b ∧ (t x ≤ |z.im| → ‖G x z‖ ≤ x^(b-a))) ∧
        (∀ z : ℂ, z.re = 1 → ‖G x z‖ ≤ 1 ∧ (t x ≤ |z.im| → ‖G x z‖ ≤ x^(-1:ℝ)))) ∧
      (∀ ε : ℝ, 0 < ε → ∀ᶠ x in atTop, x^(-ε) ≤ ‖G x (1/2)‖) := by
  let G (x : ℝ) : ℂ → ℂ := if h : 0 < t x ∧ 1 < x then
    (near_optimal b ha h.1 h.2).choose else 0
  have hp : ∀ᶠ x in atTop, 0 < t x ∧ 1 < x := by
    obtain ⟨w,hw,hw'⟩ := exists_between (minWidth_pos hb ha)
    filter_upwards [ht w hw',eventually_gt_atTop 1] with x hx h1 using ⟨hw.trans_le hx,h1⟩
  refine ⟨G,?_,fun ε hε => ?_⟩
  · filter_upwards [hp] with x hx
    obtain ⟨hd,hB,_,hl,hr⟩ := (near_optimal b ha hx.1 hx.2).choose_spec
    rw [show G x = _ from dite_eq_left hx]
    exact ⟨hx.1.le,hd,hB,hl,hr⟩
  · filter_upwards [hp,almost_nonnegative hb ha ht (half_pos hε),
      Real.tendsto_log_atTop.eventually (eventually_ge_atTop (2/ε))] with x hx he hL
    rw [show G x = _ from dite_eq_left hx,Real.rpow_def_of_pos (zero_lt_one.trans hx.2)]
    refine le_trans (Real.exp_le_exp.mpr ?_) (near_optimal b ha hx.1 hx.2).choose_spec.2.2.1
    rw [div_le_iff₀ hε] at hL
    linarith [mul_le_mul_of_nonneg_left he (Real.log_pos hx.2).le]

/-- The lower limit in Proposition 13.1 is also sufficient in the stated
strip class. Even the boundary exponents can be imposed exactly. The
test functions need not satisfy the additional Mellin requirements of §§3–6. -/
theorem optimal_width (hb : Admissible b) (ha : 0 ≤ a) (t : ℝ → ℝ) :
    (∀ w < MinWidth b a, ∀ᶠ x in atTop, w ≤ t x) ↔
    ∃ G : ℝ → ℂ → ℂ,
      (∀ᶠ x in atTop, 0 ≤ t x ∧ DiffContOnCl ℂ (G x) Ω ∧
        (∃ C, ∀ z ∈ Ω, ‖G x z‖ ≤ C) ∧
        (∀ z : ℂ, z.re = 0 → ‖G x z‖ ≤ x^b ∧ (t x ≤ |z.im| → ‖G x z‖ ≤ x^(b-a))) ∧
        (∀ z : ℂ, z.re = 1 → ‖G x z‖ ≤ 1 ∧ (t x ≤ |z.im| → ‖G x z‖ ≤ x^(-1:ℝ)))) ∧
      (∀ ε : ℝ, 0 < ε → ∀ᶠ x in atTop, x^(-ε) ≤ ‖G x (1/2)‖) := by
  refine ⟨realize_lower_limit hb ha,?_⟩
  rintro ⟨G,hg,he⟩
  refine width_of_budgets hb ha tendsto_id
    (hg.mono fun _ hx => ⟨hx.1,hx.2.1,hx.2.2.1⟩) ?_
  intro ε hε
  filter_upwards [hg,he ε hε,eventually_ge_atTop (1:ℝ)] with x hx h1 hp
  obtain ⟨_,_,_,hl,hr⟩ := hx
  have hh (c : ℝ) : x^c ≤ x^(c+ε) := Real.rpow_le_rpow_of_exponent_le hp (by linarith)
  refine ⟨h1,fun z hz => ⟨(hl z hz).1.trans (hh _),
    fun hu => ((hl z hz).2 hu).trans (hh _)⟩,fun z hz => ?_⟩
  exact ⟨(hr z hz).1.trans (Real.one_le_rpow hp hε.le),fun hu => ((hr z hz).2 hu).trans (hh _)⟩

end
end EHWindow
