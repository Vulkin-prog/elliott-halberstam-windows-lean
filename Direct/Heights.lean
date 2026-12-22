module

public import Direct.Integral
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open Finset Filter
open scoped Real Classical ComplexConjugate Topology
noncomputable section
namespace EHWindow.Direct
@[expose] public section

open MeasureTheory
open Complex (I)
open scoped ArithmeticFunction
open Zeta23 ThmE DirichletCharacter
variable {b t a u R C : ℝ} {q n L : ℕ} {χ : DC q} {s z : ℂ}
variable [NeZero q]


/-! # Heights avoiding every zero, without prescribing its real part -/

def Clear (χ : DC q) (R : ℝ) :=
  ∀ s : ℂ, |s.im| = R → left ≤ s.re → s.re ≤ cLine → χ.LFunction s ≠ 0

theorem left_lt : left < cLine := by unfold left; linarith [cLine_gt]

theorem full_heights (hχ : χ.IsPrimitive) :
    ∃ D : ℝ, 0 < D ∧ ∃ r : ℕ → ℝ, Tendsto r atTop atTop ∧ ∀ j,
      0 < r j ∧ Clear χ (r j) ∧ ∀ s : ℂ, |s.im| = r j → left ≤ s.re →
        s.re ≤ cLine → ‖logDeriv χ.LFunction s‖ ≤ D * (1+r j)^2 := by
  obtain ⟨C,hC,h⟩ := half_heights hχ
  obtain ⟨V,hV,hv⟩ := gamma_bound
  have ha : 0 ≤ archBudget V q 12 0 := by
    unfold archBudget
    have := log_q_nonneg q
    positivity
  have hq : 0 < (q:ℝ) := by exact_mod_cast NeZero.pos q
  choose r hr hh using fun j => h (j+7) (by omega)
  refine ⟨C*(3*q)^2 + 2*archBudget V q 12 0,by positivity,r,
    tendsto_atTop_mono (fun j => le_trans (Nat.cast_le.mpr (by omega)) (hr j))
      tendsto_natCast_atTop_atTop,fun j => ?_⟩
  have hp := lt_of_lt_of_le (by positivity) (hr j)
  have he : 1 ≤ r j := (show (1:ℝ) ≤ ((j+7:ℕ):ℝ) by exact_mod_cast
    (show 1 ≤ j+7 by omega)).trans (hr j)
  have hsides (s : ℂ) (hs : |s.im| = r j) (hl : left ≤ s.re) (hu : s.re < 1/2) :=
    sides hV hv hχ hl hu (.inr (hs.symm ▸ he)) (fun z hz hi =>
      (hh j z (hi.trans hs) (by linarith) (by unfold left at hl; linarith)).1)
  refine ⟨hp,?_,?_⟩
  · intro s hs hl hu
    rcases le_or_gt (1/2) s.re with h1|h1
    · exact (hh j s hs h1 (by linarith [cLine_le])).1
    · exact (hsides s hs hl h1).1
  intro s hs hl hu
  rw [add_mul,mul_assoc C,mul_assoc 2]
  have h' (z : ℂ) (hz : |z.im| = r j) (hl' : 1/2 ≤ z.re) (hu' : z.re ≤ 2) :
      ‖logDeriv χ.LFunction z‖ ≤ C*((3*q:ℝ)^2 * (1+r j)^2) :=
    (hh j z hz hl' hu').2.trans (mul_le_mul_of_nonneg_left (poly_log q _ (hr j)) hC.le)
  rcases le_or_gt (1/2) s.re with h1|h1
  · exact (h' s hs h1 (by linarith [cLine_le])).trans (le_add_of_nonneg_right (by positivity))
  · obtain ⟨_,z,hz,hi,hb⟩ := hsides s hs hl h1
    rw [hs] at hi hb
    exact hb.trans (add_le_add (h' z hi (by linarith) (by unfold left at hl; linarith))
      (mul_le_mul_of_nonneg_left (arch_h _ _ hV hp.le) (by norm_num)))


end
end EHWindow.Direct
