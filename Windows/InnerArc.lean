module

public import Windows.Width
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

/-! # A lower approximation to the boundary interval

Shrink the interval before moving the two logarithms. A constant
subtraction now compensates for leakage on both edges.
-/

theorem arc_le (hη : 0 < η) (U : ℝ) (hz : z ∈ K) : (arc η U z).re ≤ 1 := by
  rw [arc_re hη U hz,div_le_iff₀ Real.pi_pos]
  exact (sub_le_sub (Real.arctan_lt_pi_div_two _).le
    (Real.neg_pi_div_two_lt_arctan _).le).trans (by linarith)

theorem arc_away (hη : 0 < η) (hD : 0 < D) (hz : z ∈ K) (hr : (w z).re = 0)
    (hy : (w z).im ≤ radius U - D ∨ radius (-U) + D ≤ (w z).im) :
    (arc η U z).re ≤ allowance η D := by
  have he : Real.arctan (D/η) = π/2 - Real.arctan (η/D) := by
    rw [← Real.arctan_inv_of_pos (div_pos hη hD),inv_div]
  have ha := Real.arctan_nonneg.mpr (div_pos hη hD).le
  rw [arc_re hη U hz,hr,zero_add,div_le_iff₀ Real.pi_pos,allowance]
  rw [div_mul_eq_mul_div,div_mul_cancel₀ _ Real.pi_ne_zero]
  rcases hy with hy|hy
  · have hl := Real.arctan_mono (div_le_div_of_nonneg_right
      (show (w z).im - radius U ≤ -D by linarith) hη.le)
    rw [neg_div,Real.arctan_neg,he] at hl
    linarith [Real.neg_pi_div_two_lt_arctan (((w z).im-radius (-U))/η)]
  · have hh := Real.arctan_mono (div_le_div_of_nonneg_right
      (show D ≤ (w z).im - radius (-U) by linarith) hη.le)
    rw [he] at hh
    linarith [Real.arctan_lt_pi_div_two (((w z).im-radius U)/η)]

theorem arc_left (hη : 0 < η) (hD : 0 < D) (hlo : D ≤ radius U - radius T)
    (hz : z.re = 0) : (arc η U z).re ≤ allowance η D := by
  have hk : z ∈ K := by change z.re ∈ Set.Icc (0:ℝ) 1; simp [hz]
  apply arc_away hη hD hk (by simp [w_re,hz])
  left
  rw [w_im,hz]
  simp only [mul_zero,Real.cos_zero,mul_one]
  linarith [show 0 < radius T from Real.exp_pos _,show 0 < radius z.im from Real.exp_pos _]

theorem arc_tail (hη : 0 < η) (hD : 0 < D) (hlo : D ≤ radius U - radius T)
    (hhi : D ≤ radius (-T) - radius (-U)) (hz : z.re = 1) (hy : T ≤ |z.im|) :
    (arc η U z).re ≤ allowance η D := by
  have hk : z ∈ K := by change z.re ∈ Set.Icc (0:ℝ) 1; simp [hz]
  apply arc_away hη hD hk (by simp [w_re,hz])
  rw [show (w z).im = radius z.im by simp [w_im,hz]]
  rcases le_abs.mp hy with ht|ht
  · left; linarith [radius_anti.antitone ht]
  · right; linarith [radius_anti.antitone (show z.im ≤ -T by linarith)]

/-- Admissibility for the finite two-edge problem, in logarithmic units. -/
def Fits (T c₀ c₁ p₀ p₁ : ℝ) (G : ℂ → ℂ) : Prop :=
  DiffContOnCl ℂ G Ω ∧ (∃ C, ∀ z ∈ Ω, ‖G z‖ ≤ C) ∧
  (∀ z : ℂ, z.re = 0 →
    ‖G z‖ ≤ Real.exp (c₀+p₀) ∧ (T ≤ |z.im| → ‖G z‖ ≤ Real.exp c₀)) ∧
  (∀ z : ℂ, z.re = 1 →
    ‖G z‖ ≤ Real.exp (c₁+p₁) ∧ (T ≤ |z.im| → ‖G z‖ ≤ Real.exp c₁))

def inner (c₀ c₁ p₀ p₁ η U D : ℝ) (z : ℂ) : ℂ :=
  c₀ * (1-z) + c₁ * z + p₀ * (arc η U (1-z) - allowance η D) +
    p₁ * (arc η U z - allowance η D)

theorem re_inner (c₀ c₁ p₀ p₁ η U D : ℝ) (z : ℂ) :
    (inner c₀ c₁ p₀ p₁ η U D z).re =
    c₀ * (1-z.re) + c₁ * z.re + p₀ * ((arc η U (1-z)).re - allowance η D) +
    p₁ * ((arc η U z).re - allowance η D) := by
  simp [inner]

theorem inner_test (hp₀ : 0 ≤ p₀) (hp₁ : 0 ≤ p₁)
    (hη : 0 < η) (hD : 0 < D) (hlo : D ≤ radius U - radius T)
    (hhi : D ≤ radius (-T) - radius (-U)) (c₀ c₁ : ℝ) :
    ∃ G : ℂ → ℂ, Fits T c₀ c₁ p₀ p₁ G ∧
      ‖G (1/2)‖ = Real.exp ((c₀+c₁)/2 + (p₀+p₁)*(mid η U - allowance η D)) := by
  let G := fun z => Complex.exp (inner c₀ c₁ p₀ p₁ η U D z)
  have he (z) : ‖G z‖ = Real.exp
      (c₀*(1-z.re) + c₁*z.re + p₀*((arc η U (1-z)).re - allowance η D) +
       p₁*((arc η U z).re - allowance η D)) := by unfold G; rw [Complex.norm_exp,re_inner]
  have hbase (z : ℂ) (hz : z ∈ K) : (arc η U z).re - allowance η D ≤ 1 :=
    (sub_le_self _ (allowance_nn hη hD)).trans (arc_le hη U hz)
  have he' : ‖G (1/2)‖ = Real.exp ((c₀+c₁)/2 + (p₀+p₁)*(mid η U - allowance η D)) := by
    rw [he,show (1:ℂ)-1/2 = 1/2 by ring,arc_mid hη]
    norm_num
    ring
  refine ⟨G,⟨?_,⟨Real.exp (max c₀ c₁+p₀+p₁),?_⟩,?_,?_⟩,he'⟩
  · apply DifferentiableOn.diffContOnCl
    intro z hz
    have hl := d_arc hη U (flip_mem (closure_sub hz))
    have hr := d_arc hη U (closure_sub hz)
    have hl' : DifferentiableAt ℂ (fun a : ℂ => arc η U (1-a)) z :=
      hl.comp z (by fun_prop : DifferentiableAt ℂ (fun a : ℂ => 1-a) z)
    exact (((((differentiableAt_const _).sub differentiableAt_id).const_mul _).add
      (differentiableAt_id.const_mul _ ) |>.add ((hl'.sub_const _).const_mul _)).add
        ((hr.sub_const _).const_mul _)).cexp.differentiableWithinAt
  · intro z hz
    have hk := closure_sub (subset_closure hz)
    rw [he,Real.exp_le_exp]
    have h := mul_le_mul_of_nonneg_right (le_max_left c₀ c₁)
      (sub_nonneg.mpr (show z.re ≤ 1 from hk.2))
    have h' := mul_le_mul_of_nonneg_right (le_max_right c₀ c₁) (show 0 ≤ z.re from hk.1)
    linarith [mul_le_mul_of_nonneg_left (hbase _ hk) hp₁,
      mul_le_mul_of_nonneg_left (hbase _ (flip_mem hk)) hp₀]
  · intro z hz
    have hk : z ∈ K := by change z.re ∈ Set.Icc (0:ℝ) 1; simp [hz]
    have hr := mul_nonpos_of_nonneg_of_nonpos hp₁ (sub_nonpos.mpr (arc_left hη hD hlo hz))
    rw [he,hz]
    refine ⟨Real.exp_le_exp.mpr ?_,fun hy => Real.exp_le_exp.mpr ?_⟩
    · linarith [mul_le_mul_of_nonneg_left (hbase _ (flip_mem hk)) hp₀]
    · have h := arc_tail hη hD hlo hhi (z:=1-z) (by simp [hz]) (by simpa using hy)
      linarith [mul_nonpos_of_nonneg_of_nonpos hp₀ (sub_nonpos.mpr h)]
  · intro z hz
    have hk : z ∈ K := by change z.re ∈ Set.Icc (0:ℝ) 1; simp [hz]
    have hl := mul_nonpos_of_nonneg_of_nonpos hp₀ (sub_nonpos.mpr
      (arc_left hη hD hlo (z:=1-z) (by simp [hz])))
    rw [he,hz]
    refine ⟨Real.exp_le_exp.mpr ?_,fun hy => Real.exp_le_exp.mpr ?_⟩
    · linarith [mul_le_mul_of_nonneg_left (hbase _ hk) hp₁]
    · have h := arc_tail hη hD hlo hhi hz hy
      linarith [mul_nonpos_of_nonneg_of_nonpos hp₁ (sub_nonpos.mpr h)]

end Strip

end
end EHWindow
