module

public import Windows.Scales
public import Mathlib.Analysis.Complex.PhragmenLindelof
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open Finset Filter
open scoped Real Classical ComplexConjugate Topology
noncomputable section
namespace EHWindow
@[expose] public section

/-! # A bounded analytic majorant of a segment of the right edge

Moving both logarithms away from the closed half-plane avoids any appeal
to boundary values of discontinuous data, including at the endpoints. -/

namespace Strip
open Complex (I)

def Ω := Complex.re ⁻¹' Set.Ioo 0 1
def K := Complex.re ⁻¹' Set.Icc 0 1

theorem closure_sub : closure Ω ⊆ K :=
  closure_minimal (Set.preimage_mono Set.Ioo_subset_Icc_self)
    (isClosed_Icc.preimage Complex.continuous_re)

def w (z : ℂ) := Complex.exp (π * z * I) * (-I)
def radius (u : ℝ) := Real.exp (-π*u)
def offset (η u : ℝ) (z : ℂ) := w z + η - radius u * I
def arc (η U : ℝ) (z : ℂ) :=
  (Complex.log (offset η U z) - Complex.log (offset η (-U) z)) * (-I) / (π:ℂ)

theorem w_re (z : ℂ) : (w z).re = radius z.im * Real.sin (π*z.re) := by
  simp [w, Complex.exp_im, radius]

theorem w_im (z : ℂ) : (w z).im = -(radius z.im * Real.cos (π*z.re)) := by
  simp [w, Complex.exp_re, radius]

variable {U T η : ℝ} {z : ℂ}

theorem w_nn (hz : z ∈ K) : 0 ≤ (w z).re := by
  rw [w_re]
  exact mul_nonneg (Real.exp_pos _).le (Real.sin_nonneg_of_nonneg_of_le_pi
    (mul_nonneg Real.pi_pos.le hz.1) (mul_le_of_le_one_right Real.pi_pos.le hz.2))

theorem offset_pos (hη : 0 < η) (u : ℝ) (hz : z ∈ K) : 0 < (offset η u z).re := by
  simpa [offset] using add_pos_of_nonneg_of_pos (w_nn hz) hη

theorem arg_eq {v : ℂ} (hv : 0 < v.re) : v.arg = Real.arctan (v.im/v.re) := by
  obtain ⟨hl,hu⟩ := abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr (.inl hv))
  rw [← Complex.tan_arg, Real.arctan_tan hl hu]

theorem arc_re (hη : 0 < η) (U : ℝ) (hz : z ∈ K) :
    (arc η U z).re = (Real.arctan (((w z).im-radius U)/((w z).re+η)) -
      Real.arctan (((w z).im-radius (-U))/((w z).re+η))) / π := by
  simp [arc,Complex.div_ofReal_re, Complex.log_im, arg_eq (offset_pos hη U hz),
    arg_eq (offset_pos hη (-U) hz)]
  simp [offset]

theorem radius_anti : StrictAnti radius := fun _ _ h =>
  Real.exp_lt_exp.mpr (mul_lt_mul_of_neg_left h (neg_lt_zero.mpr Real.pi_pos))

theorem arc_nn (hη : 0 < η) (hU : 0 ≤ U) (hz : z ∈ K) : 0 ≤ (arc η U z).re := by
  rw [arc_re hη U hz]
  exact div_nonneg (sub_nonneg.mpr (Real.arctan_mono (div_le_div_of_nonneg_right
    (sub_le_sub_left (radius_anti.antitone (neg_le_self hU)) _)
      (add_nonneg (w_nn hz) hη.le)))) Real.pi_pos.le

theorem d_arc (hη : 0 < η) (U : ℝ) (hz : z ∈ K) :
    DifferentiableAt ℂ (arc η U) z := by
  have lg (u : ℝ) : DifferentiableAt ℂ (fun a => Complex.log (offset η u a)) z :=
    (Complex.differentiableAt_log (Complex.mem_slitPlane_iff.mpr
      (.inl (offset_pos hη u hz)))).comp z (show DifferentiableAt ℂ (offset η u) z by
        unfold offset w; fun_prop)
  exact ((lg U |>.sub (lg (-U))).mul_const _).div_const _

def mid (η U : ℝ) := (Real.arctan (radius (-U)/(1+η)) - Real.arctan (radius U/(1+η))) / π

theorem arc_mid (hη : 0 < η) (U : ℝ) : (arc η U (1/2)).re = mid η U := by
  rw [arc_re hη U (show (1/2:ℂ) ∈ K by change _ ∈ Set.Icc _ _; norm_num)]
  have hw : w (1/2) = 1 := by
    rw [w,show (π:ℂ)*(1/2) = (π:ℂ)/2 by ring,Complex.exp_pi_div_two_mul_I]
    simp
  rw [hw]
  simp [mid,neg_div,sub_eq_add_neg,add_comm]

def tail (u : ℝ) := 2 / π * Real.arctan (radius u)

theorem mid_zero (U : ℝ) : mid 0 U = 1/2 - tail U := by
  have he : radius (-U) = (radius U)⁻¹ := by simp [radius, Real.exp_neg, mul_neg]
  simp only [mid,he,add_zero,div_one, Real.arctan_inv_of_pos (show 0 < radius U from Real.exp_pos _),
    tail]
  field_simp
  ring

def allowance (η D : ℝ) := 2/π * Real.arctan (η/D)

theorem allowance_nn (hη : 0 < η) {D : ℝ} (hD : 0 < D) : 0 ≤ allowance η D :=
  mul_nonneg (by positivity) (Real.arctan_nonneg.mpr (div_pos hη hD).le)

theorem arc_right (hη : 0 < η) (hz : z.re = 1) (hy : |z.im| ≤ T)
    {D : ℝ} (hD : 0 < D) (hlo : D ≤ radius T - radius U) (hhi : D ≤ radius (-U) - radius (-T)) :
    1 - allowance η D ≤ (arc η U z).re := by
  have hk : z ∈ K := by change z.re ∈ Set.Icc (0:ℝ) 1; simp [hz]
  have hw : (w z).im = radius z.im := by simp [w_im,hz]
  have hr : (w z).re = 0 := by simp [w_re,hz]
  rw [arc_re hη U hk,hw,hr,zero_add]
  have hn := radius_anti.antitone (abs_le.mp hy).1
  have hp := radius_anti.antitone (abs_le.mp hy).2
  have lo := Real.arctan_mono (div_le_div_of_nonneg_right
    (show D ≤ radius z.im - radius U by linarith) hη.le)
  have hi := Real.arctan_mono (div_le_div_of_nonneg_right
    (show radius z.im - radius (-U) ≤ -D by linarith) hη.le)
  rw [neg_div,Real.arctan_neg] at hi
  have he : Real.arctan (D/η) = π/2 - Real.arctan (η/D) := by
    rw [← Real.arctan_inv_of_pos (div_pos hη hD), inv_div]
  unfold allowance
  rw [le_div_iff₀ Real.pi_pos]
  field_simp
  linarith

theorem flip_mem (hz : z ∈ K) : 1-z ∈ K := by
  change 0 ≤ (1-z).re ∧ (1-z).re ≤ 1
  simp only [Complex.sub_re,Complex.one_re]
  constructor <;> linarith [show 0 ≤ z.re from hz.1,show z.re ≤ 1 from hz.2]

theorem max_principle {f : ℂ → ℂ} (hd : DiffContOnCl ℂ f Ω)
    (hB : ∃ C, ∀ z ∈ Ω, ‖f z‖ ≤ C)
    (hl : ∀ z : ℂ, z.re = 0 → ‖f z‖ ≤ 1)
    (hr : ∀ z : ℂ, z.re = 1 → ‖f z‖ ≤ 1) : ‖f (1/2)‖ ≤ 1 := by
  obtain ⟨C,hC⟩ := hB
  refine PhragmenLindelof.vertical_strip hd ⟨0, by simpa using Real.pi_pos, 0, ?_⟩ hl hr
    (by norm_num) (by norm_num)
  exact Asymptotics.isBigO_iff.mpr ⟨C, eventually_inf_principal.mpr
    (Eventually.of_forall fun z hz => by simpa using hC z hz)⟩

/-- Boundary majorization by the real part of an analytic function bounded below. -/
theorem analytic_majorant {G H : ℂ → ℂ} (hG : DiffContOnCl ℂ G Ω)
    (hB : ∃ C, ∀ z ∈ Ω, ‖G z‖ ≤ C)
    (hd : ∀ z ∈ K, DifferentiableAt ℂ H z)
    (hH : ∃ c, ∀ z ∈ K, c ≤ (H z).re)
    (hl : ∀ z : ℂ, z.re = 0 → ‖G z‖ ≤ Real.exp (H z).re)
    (hr : ∀ z : ℂ, z.re = 1 → ‖G z‖ ≤ Real.exp (H z).re) :
    ‖G (1/2)‖ ≤ Real.exp (H (1/2)).re := by
  let f := fun z => G z * Complex.exp (-H z)
  have eq (z : ℂ) : ‖f z‖ = ‖G z‖ / Real.exp (H z).re := by
    rw [show f z = _ from rfl,norm_mul,Complex.norm_exp,Complex.neg_re,Real.exp_neg, div_eq_mul_inv]
  have iff (z : ℂ) : ‖f z‖ ≤ 1 ↔ ‖G z‖ ≤ Real.exp (H z).re := by
    rw [eq,div_le_iff₀ (Real.exp_pos _),one_mul]
  refine (iff _).mp (max_principle ?_ ?_ (fun z hz => (iff z).mpr (hl z hz))
    (fun z hz => (iff z).mpr (hr z hz)))
  · have hc : DiffContOnCl ℂ (fun z => Complex.exp (-H z)) Ω :=
      DifferentiableOn.diffContOnCl (fun z hz =>
        (hd z (closure_sub hz)).neg.cexp.differentiableWithinAt)
    exact ⟨hG.differentiableOn.mul hc.differentiableOn,hG.continuousOn.mul hc.continuousOn⟩
  · obtain ⟨C,hC⟩ := hB
    obtain ⟨c,hc⟩ := hH
    refine ⟨C / Real.exp c, fun z hz => ?_⟩
    rw [eq]
    exact div_le_div₀ (le_trans (norm_nonneg _) (hC z hz)) (hC z hz)
      (Real.exp_pos _) (Real.exp_le_exp.mpr (hc z (closure_sub (subset_closure hz))))

def envelope (c₀ c₁ p₀ p₁ η U D : ℝ) (z : ℂ) : ℂ :=
  c₀ * (1-z) + c₁ * z + p₀ * (arc η U (1-z) + allowance η D) +
    p₁ * (arc η U z + allowance η D)

theorem re_envelope (c₀ c₁ p₀ p₁ η U D : ℝ) (z : ℂ) :
    (envelope c₀ c₁ p₀ p₁ η U D z).re =
    c₀ * (1-z.re) + c₁ * z.re + p₀ * ((arc η U (1-z)).re + allowance η D) +
    p₁ * ((arc η U z).re + allowance η D) := by
  simp [envelope]

variable {G : ℂ → ℂ} {c₀ c₁ p₀ p₁ D : ℝ}

theorem finite_strip_aux (hG : DiffContOnCl ℂ G Ω) (hB : ∃ C, ∀ z ∈ Ω, ‖G z‖ ≤ C)
    (hp₀ : 0 ≤ p₀) (hp₁ : 0 ≤ p₁)
    (h₀ : ∀ z : ℂ, z.re = 0 →
      ‖G z‖ ≤ Real.exp (c₀+p₀) ∧ (T ≤ |z.im| → ‖G z‖ ≤ Real.exp c₀))
    (h₁ : ∀ z : ℂ, z.re = 1 →
      ‖G z‖ ≤ Real.exp (c₁+p₁) ∧ (T ≤ |z.im| → ‖G z‖ ≤ Real.exp c₁))
    (hη : 0 < η) (hU : 0 ≤ U) (hD : 0 < D)
    (hlo : D ≤ radius T - radius U) (hhi : D ≤ radius (-U) - radius (-T)) :
    ‖G (1/2)‖ ≤ Real.exp ((c₀+c₁)/2 + (p₀+p₁) * (mid η U + allowance η D)) := by
  have ha (z : ℂ) (hz : z ∈ K) : 0 ≤ (arc η U z).re + allowance η D :=
    add_nonneg (arc_nn hη hU hz) (allowance_nn hη hD)
  have hk (z : ℂ) (hz : z.re = 1) (hy : |z.im| ≤ T) :
      1 ≤ (arc η U z).re + allowance η D :=
    sub_le_iff_le_add.mp (arc_right hη hz hy hD hlo hhi)
  have he : (c₀+c₁)/2 + (p₀+p₁) * (mid η U + allowance η D) =
      (envelope c₀ c₁ p₀ p₁ η U D (1/2)).re := by
    rw [re_envelope,show (1:ℂ)-1/2 = 1/2 by ring, arc_mid hη]
    norm_num
    ring
  rw [he]
  refine analytic_majorant hG hB (fun z hz => ?_) ⟨min c₀ c₁, fun z hz => ?_⟩
    (fun z hz => ?_) (fun z hz => ?_)
  · have hl := d_arc hη U (flip_mem hz)
    have hr := d_arc hη U hz
    have hl' : DifferentiableAt ℂ (fun a : ℂ => arc η U (1-a)) z :=
      hl.comp z (by fun_prop : DifferentiableAt ℂ (fun a : ℂ => 1-a) z)
    unfold envelope
    exact ((((differentiableAt_const _).sub differentiableAt_id).const_mul _).add
      (differentiableAt_id.const_mul _ ) |>.add ((hl'.add_const _).const_mul _)).add
        ((hr.add_const _).const_mul _)
  · rw [re_envelope]
    have h := mul_le_mul_of_nonneg_right (min_le_left c₀ c₁)
      (sub_nonneg.mpr (show z.re ≤ 1 from hz.2))
    have h' := mul_le_mul_of_nonneg_right (min_le_right c₀ c₁) (show 0 ≤ z.re from hz.1)
    linarith [mul_nonneg hp₀ (ha _ (flip_mem hz)),mul_nonneg hp₁ (ha _ hz)]
  · have hz' : z ∈ K := by change z.re ∈ Set.Icc (0:ℝ) 1; simp [hz]
    rw [re_envelope,hz]
    have hn := mul_nonneg hp₁ (ha _ hz')
    rcases le_total T |z.im| with hy|hy
    · exact (h₀ z hz).2 hy |>.trans (Real.exp_le_exp.mpr
        (by linarith [mul_nonneg hp₀ (ha _ (flip_mem hz'))]))
    · have h' := hk (1-z) (by simp [hz]) (by simpa using hy)
      exact (h₀ z hz).1.trans (Real.exp_le_exp.mpr
        (by linarith [mul_le_mul_of_nonneg_left h' hp₀]))
  · have hz' : z ∈ K := by change z.re ∈ Set.Icc (0:ℝ) 1; simp [hz]
    rw [re_envelope,hz]
    have hn := mul_nonneg hp₀ (ha _ (flip_mem hz'))
    rcases le_total T |z.im| with hy|hy
    · exact (h₁ z hz).2 hy |>.trans (Real.exp_le_exp.mpr
        (by linarith [mul_nonneg hp₁ (ha _ hz')]))
    · exact (h₁ z hz).1.trans (Real.exp_le_exp.mpr
        (by linarith [mul_le_mul_of_nonneg_left (hk z hz hy) hp₁]))

theorem finite_strip (hG : DiffContOnCl ℂ G Ω) (hB : ∃ C, ∀ z ∈ Ω, ‖G z‖ ≤ C)
    (hp₀ : 0 ≤ p₀) (hp₁ : 0 ≤ p₁)
    (h₀ : ∀ z : ℂ, z.re = 0 →
      ‖G z‖ ≤ Real.exp (c₀+p₀) ∧ (T ≤ |z.im| → ‖G z‖ ≤ Real.exp c₀))
    (h₁ : ∀ z : ℂ, z.re = 1 →
      ‖G z‖ ≤ Real.exp (c₁+p₁) ∧ (T ≤ |z.im| → ‖G z‖ ≤ Real.exp c₁))
    (hT : 0 ≤ T) :
    ‖G (1/2)‖ ≤ Real.exp ((c₀+c₁+p₀+p₁)/2 - (p₀+p₁) * tail T) := by
  let f (u : ℝ) := Real.exp ((c₀+c₁+p₀+p₁)/2 - (p₀+p₁) * tail u)
  have hf : Continuous f := by unfold f tail radius; fun_prop
  refine ge_of_tendsto (tendsto_nhdsWithin_of_tendsto_nhds (s := Set.Ioi T) (hf.tendsto T)) ?_
  filter_upwards [self_mem_nhdsWithin] with U hU
  change T < U at hU
  let D := min (radius T - radius U) (radius (-U) - radius (-T))
  have hD : 0 < D := lt_min (sub_pos.mpr (radius_anti hU))
    (sub_pos.mpr (radius_anti (neg_lt_neg hU)))
  let g (η : ℝ) := Real.exp ((c₀+c₁)/2 + (p₀+p₁) * (mid η U + allowance η D))
  have hg : ContinuousAt g 0 := by
    unfold g mid allowance
    fun_prop (disch := norm_num)
  have he : f U = g 0 := by
    unfold f g
    rw [mid_zero]
    simp only [allowance,zero_div,Real.arctan_zero,mul_zero,add_zero]
    congr 1
    ring
  rw [he]
  refine ge_of_tendsto (tendsto_nhdsWithin_of_tendsto_nhds (s := Set.Ioi (0 : ℝ)) hg.tendsto) ?_
  filter_upwards [self_mem_nhdsWithin] with η hη
  exact finite_strip_aux hG hB hp₀ hp₁ h₀ h₁ hη (hT.trans hU.le) hD
    (min_le_left _ _) (min_le_right _ _)
end Strip
end
end EHWindow
