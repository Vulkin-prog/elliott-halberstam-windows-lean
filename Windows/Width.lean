module

public import Windows.Strip
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open Finset Filter
open scoped Real Classical ComplexConjugate Topology
noncomputable section
namespace EHWindow
@[expose] public section

/-! # Necessary half-width (Proposition 13.1)

The gain `a` on the left edge interpolates between the two variants of
the proposition. We express lower limits by eventual lower bounds, so
the statement also covers widths tending to infinity. -/

open Strip

def MinWidth (b a : ℝ) : ℝ := Real.log (Real.cot (π*b/(4*(1+a)))) / π

theorem tail_anti : StrictAnti tail := fun _ _ h =>
  mul_lt_mul_of_pos_left (Real.arctan_strictMono (radius_anti h))
    (div_pos (by norm_num) Real.pi_pos)

theorem tail_minWidth {b a : ℝ} (hb : Admissible b) (ha : 0 ≤ a) :
    (1+a) * tail (MinWidth b a) = b/2 := by
  let v := π*b/(4*(1+a))
  have hv : 0 < v := div_pos (mul_pos Real.pi_pos hb.1) (by positivity)
  have hv' : v < π/2 := by
    refine (div_lt_iff₀ (by positivity : 0 < 4*(1+a))).mpr ?_
    have := mul_lt_mul_of_pos_left (show b < 2*(1+a) by linarith [hb.2]) Real.pi_pos
    linarith
  have ht := Real.tan_pos_of_pos_of_lt_pi_div_two hv hv'
  have he : radius (MinWidth b a) = Real.tan v := by
    have hc : Real.cot v = (Real.tan v)⁻¹ := by
      rw [Real.cot_eq_cos_div_sin, Real.tan_eq_sin_div_cos,inv_div]
    change Real.exp (-π*(Real.log (Real.cot v)/π)) = Real.tan v
    rw [neg_mul,mul_div_cancel₀ _ Real.pi_ne_zero,hc,Real.log_inv,neg_neg,Real.exp_log ht]
  rw [tail,he,Real.arctan_tan (by linarith [Real.pi_pos]) hv']
  unfold v
  field_simp
  ring

/-- A finite-scale form of the strip estimate, allowing intermediate
left-edge gains. No nonvanishing hypothesis on the test function is used. -/
theorem finite_width {b a x t ε : ℝ} (hx : 1 < x) (ht : 0 ≤ t) (ha : 0 ≤ a)
    {G : ℂ → ℂ} (hd : DiffContOnCl ℂ G Ω) (hB : ∃ C, ∀ z ∈ Ω, ‖G z‖ ≤ C)
    (hm : x ^ (-ε) ≤ ‖G (1/2)‖)
    (hl : ∀ z : ℂ, z.re = 0 →
      ‖G z‖ ≤ x ^ (b+ε) ∧ (t ≤ |z.im| → ‖G z‖ ≤ x ^ (b-a+ε)))
    (hr : ∀ z : ℂ, z.re = 1 →
      ‖G z‖ ≤ x ^ ε ∧ (t ≤ |z.im| → ‖G z‖ ≤ x ^ (-1+ε))) :
    (1+a) * tail t ≤ b / 2 + 2*ε := by
  have hpos : 0 < x := by linarith
  have hlog := Real.log_pos hx
  have hu := finite_strip (c₀ := Real.log x * (b-a+ε)) (c₁ := Real.log x * (-1+ε))
    hd hB (mul_nonneg hlog.le ha) hlog.le
    (by
      intro z hz
      rw [show Real.log x*(b-a+ε) + Real.log x*a = Real.log x*(b+ε) by ring]
      simpa only [Real.rpow_def_of_pos hpos] using hl z hz)
    (by
      intro z hz
      rw [show Real.log x*(-1+ε) + Real.log x = Real.log x*ε by ring]
      simpa only [Real.rpow_def_of_pos hpos] using hr z hz) ht
  rw [Real.rpow_def_of_pos hpos] at hm
  have := Real.exp_le_exp.mp (hm.trans hu)
  apply le_of_mul_le_mul_left _ hlog
  linarith

theorem width_of_budgets {ι : Type*} {l : Filter ι} {b a : ℝ} {x t : ι → ℝ} {G : ι → ℂ → ℂ}
    (hb : Admissible b) (ha : 0 ≤ a) (hx : Tendsto x l atTop)
    (hg : ∀ᶠ i in l, 0 ≤ t i ∧ DiffContOnCl ℂ (G i) Ω ∧ ∃ C, ∀ z ∈ Ω, ‖G i z‖ ≤ C)
    (he : ∀ ε : ℝ, 0 < ε → ∀ᶠ i in l,
      x i ^ (-ε) ≤ ‖G i (1/2)‖ ∧
      (∀ z : ℂ, z.re = 0 → ‖G i z‖ ≤ x i ^ (b+ε) ∧
        (t i ≤ |z.im| → ‖G i z‖ ≤ x i ^ (b-a+ε))) ∧
      (∀ z : ℂ, z.re = 1 → ‖G i z‖ ≤ x i ^ ε ∧
        (t i ≤ |z.im| → ‖G i z‖ ≤ x i ^ (-1+ε)))) :
    ∀ w < MinWidth b a, ∀ᶠ i in l, w ≤ t i := by
  intro w hw
  have hgt := mul_lt_mul_of_pos_left (tail_anti hw) (show 0 < 1+a by positivity)
  rw [tail_minWidth hb ha] at hgt
  let ε := ((1+a)*tail w - b/2)/4
  have hε : 0 < ε := div_pos (sub_pos.mpr hgt) (by norm_num)
  filter_upwards [hx.eventually (eventually_gt_atTop 1),hg,he ε hε] with i hi hgi hei
  have hu := finite_width hi hgi.1 ha hgi.2.1 hgi.2.2 hei.1 hei.2.1 hei.2.2
  by_contra! h
  have ht := mul_lt_mul_of_pos_left (tail_anti h) (show 0 < 1+a by positivity)
  unfold ε at hu
  linarith


/-- Proposition 13.1. The two lower limits, with or without the additional
left tail estimate. -/
theorem necessary_half_width {b : ℝ} (hb : Admissible b) (t : ℝ → ℝ) (G : ℝ → ℂ → ℂ)
    (hg : ∀ x, 0 ≤ t x ∧ DiffContOnCl ℂ (G x) Ω ∧ ∃ C, ∀ z ∈ Ω, ‖G x z‖ ≤ C)
    (he : ∀ ε : ℝ, 0 < ε → ∀ᶠ x in atTop,
      x ^ (-ε) ≤ ‖G x (1/2)‖ ∧
      (∀ z : ℂ, z.re = 0 → ‖G x z‖ ≤ x ^ (b+ε)) ∧
      (∀ z : ℂ, z.re = 1 → ‖G x z‖ ≤ x ^ ε ∧
        (t x ≤ |z.im| → ‖G x z‖ ≤ x ^ (-1+ε)))) :
    (∀ w < Real.log (Real.cot (π*b/4)) / π, ∀ᶠ x in atTop, w ≤ t x) ∧
    ((∀ ε : ℝ, 0 < ε → ∀ᶠ x in atTop, ∀ z : ℂ, z.re = 0 →
      t x ≤ |z.im| → ‖G x z‖ ≤ x ^ (-1+ε)) →
      ∀ w < Real.log (Real.cot (π*b/(4*(b+2)))) / π, ∀ᶠ x in atTop, w ≤ t x) := by
  constructor
  · have hu := width_of_budgets hb (le_refl 0) tendsto_id (Eventually.of_forall hg)
      (by
        intro ε hε
        filter_upwards [he ε hε] with x hx
        refine ⟨hx.1,fun z hz => ⟨hx.2.1 z hz,fun _ => ?_⟩,hx.2.2⟩
        simpa using hx.2.1 z hz)
    simpa [MinWidth] using hu
  · intro hl
    have hu := width_of_budgets hb (show 0 ≤ b+1 by linarith [hb.1]) tendsto_id
      (Eventually.of_forall hg)
      (by
        intro ε hε
        filter_upwards [he ε hε,hl ε hε] with x hx hy
        refine ⟨hx.1,fun z hz => ⟨hx.2.1 z hz,fun htz => ?_⟩,hx.2.2⟩
        simpa [show b-(b+1) = -1 by ring] using hy z hz htz)
    simpa only [MinWidth,show 1+(b+1) = b+2 by ring] using hu

end
end EHWindow
