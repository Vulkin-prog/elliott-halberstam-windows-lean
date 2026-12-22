module

public import Windows.Reflection
import Zeta23.ThmE.FullLineChi
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open Finset Filter
open scoped Real Classical ComplexConjugate Topology
noncomputable section
namespace EHWindow
@[expose] public section

open MeasureTheory
open Complex (I)
open scoped ArithmeticFunction
variable {b t a u : ℝ} {q n L : ℕ} {χ : DC q} {s : ℂ}

variable [NeZero q] {R C : ℝ}

/-! # A common sequence of heights for both horizontal sides

Conductor, scale and twist are fixed while sending the height to infinity.
The constant controlling the horizontal sides need not be uniform in the
conductor. Only the vertical estimates survive this limit. -/

theorem half_heights (hχ : χ.IsPrimitive) :
    ∃ C : ℝ, 0 < C ∧ ∀ j : ℕ, 7 ≤ j → ∃ R : ℝ, j ≤ R ∧
      ∀ s : ℂ, |s.im| = R → 1/2 ≤ s.re → s.re ≤ 2 →
        χ.LFunction s ≠ 0 ∧ ‖logDeriv χ.LFunction s‖ ≤ C * Real.log (q*((j:ℝ)+3))^2 := by
  by_cases hq : q = 1
  · subst q
    obtain ⟨C,hC,h⟩ := Zeta23.WeilEF.good_heights_at
    refine ⟨C,hC,fun j hj => ?_⟩
    obtain ⟨R,hr,_,hR⟩ := h j hj
    refine ⟨R,hr,fun s hs hl hu => ?_⟩
    simpa only [DirichletCharacter.LFunction_modOne_eq,Nat.cast_one,one_mul] using
      hR s ((abs_eq ((Nat.cast_nonneg _).trans hr)).mp hs) hl hu
  obtain ⟨C,hC,h⟩ := Zeta23.ThmE.good_heights_chi
    (lt_of_le_of_ne NeZero.one_le (Ne.symm hq)) hχ
  refine ⟨C,hC,fun j hj => ?_⟩
  obtain ⟨R,hr,_,hR⟩ := h j hj
  exact ⟨R,hr,fun s hs => hR s ((abs_eq ((Nat.cast_nonneg _).trans hr)).mp hs)⟩

theorem poly_log (q j : ℕ) [NeZero q] (hr : (j:ℝ) ≤ R) :
    Real.log (q*((j:ℝ)+3))^2 ≤ (3*(q:ℝ))^2 * (1+R)^2 := by
  have hq : 1 ≤ (q:ℝ) := by exact_mod_cast (NeZero.one_le : 1 ≤ q)
  have hj : 0 ≤ (j:ℝ) := Nat.cast_nonneg _
  rw [← mul_pow]
  apply pow_le_pow_left₀ (Real.log_nonneg
    (one_le_mul_of_one_le_of_one_le hq (by linarith)))
  apply (Real.log_le_self (by positivity)).trans
  rw [mul_comm 3 (q:ℝ),mul_assoc]
  exact mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)

theorem arch_h (q L : ℕ) [NeZero q] (hC : 0 < C) (hR : 0 ≤ R) :
    archBudget C q L R ≤ archBudget C q L 0 * (1+R)^2 := by
  have h : C ≤ archBudget C q L 0 := by
    unfold archBudget
    linarith [log_q_nonneg q,abs_nonneg (Real.log π),Nat.cast_nonneg (α:=ℝ) L]
  rw [show archBudget C q L R = archBudget C q L 0 + C*R by unfold archBudget; ring]
  nlinarith [mul_nonneg (hC.le.trans h) (sq_nonneg R)]

theorem full_heights (hχ : χ.IsPrimitive) (L : ℕ) :
    ∃ D : ℝ, 0 < D ∧ ∃ r : ℕ → ℝ, Tendsto r atTop atTop ∧ ∀ j,
      0 < r j ∧ clearHeight χ (r j) ∧ ∀ s : ℂ, |s.im| = r j → edge L ≤ s.re →
        s.re ≤ cLine → ‖logDeriv χ.LFunction s‖ ≤ D * (1+r j)^2 := by
  obtain ⟨C,hC,h⟩ := half_heights hχ
  obtain ⟨V,hV,hv⟩ := gamma_bound
  have ha : 0 ≤ archBudget V q L 0 := by
    unfold archBudget
    have := log_q_nonneg q
    positivity
  have hq : 0 < (q:ℝ) := by exact_mod_cast NeZero.pos q
  choose r hr hh using fun j => h (j+7) (by omega)
  refine ⟨C*(3*q)^2 + 2*archBudget V q L 0,by positivity,r,
    tendsto_atTop_mono (fun j => le_trans (Nat.cast_le.mpr (by omega)) (hr j))
      tendsto_natCast_atTop_atTop,fun j => ?_⟩
  have hp := lt_of_lt_of_le (by positivity) (hr j)
  refine ⟨hp,fun z hz e => (hh j z hz e.ge (by linarith)).1,fun s hs hl hu => ?_⟩
  rw [add_mul,mul_assoc C,mul_assoc 2]
  have h' (z : ℂ) (hz : |z.im| = r j) (hl' : 1/2 ≤ z.re) (hu' : z.re ≤ 2) :
      ‖logDeriv χ.LFunction z‖ ≤ C*((3*q:ℝ)^2 * (1+r j)^2) :=
    (hh j z hz hl' hu').2.trans (mul_le_mul_of_nonneg_left (poly_log q _ (hr j)) hC.le)
  rcases le_or_gt (1/2) s.re with h1|h1
  · exact (h' s hs h1 (by linarith [cLine_le])).trans (le_add_of_nonneg_right (by positivity))
  · obtain ⟨z,hz,hi,hb⟩ := reflection hV hv hχ hl h1
    rw [hs] at hi hb
    exact hb.trans (add_le_add (h' z hi (by linarith) (by linarith [edge_pos L]))
      (mul_le_mul_of_nonneg_left (arch_h _ _ hV hp.le) (by norm_num)))

end
end EHWindow
