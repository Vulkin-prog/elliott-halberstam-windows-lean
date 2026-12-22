module

public import Windows.Explicit
public import Zeta23.ThmE.FullLineChiProof
public import Zeta23.ThmE.FoldChi
public import Zeta23.WeilEF.XiLogDeriv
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


/-! # Reflection without a zero-location input

Use the symmetrically completed function. For a character distinct from
the one of conductor one, conjugate before reflecting so that the
character on the right is the same one as on the left. -/

/-- The new edge in the proof of Lemma 6.1 in the paper. -/
def left : ℝ := -(1/25)

theorem left_safe : Safe left := by norm_num [Safe,left]

theorem sym_one (χ : DC 1) : completedLSym χ = completedRiemannZeta := by
  ext w
  simp [completedLSym,completedLFunction_modOne_eq]

theorem reflect_info (hχ : χ.IsPrimitive) (h0 : s ≠ 0) (h1 : s ≠ 1) :
    ∃ z : ℂ, z.re = 1-s.re ∧ |z.im| = |s.im| ∧
      (completedLSym χ s = 0 → completedLSym χ z = 0) ∧
      ‖logDeriv (completedLSym χ) s‖ = ‖logDeriv (completedLSym χ) z‖ := by
  by_cases hq : q = 1
  · subst q
    refine ⟨1-s,by simp,by simp,?_⟩
    rw [sym_one,completedRiemannZeta_one_sub,WeilEF.logDeriv_completedZeta_one_sub s h0 h1,
      norm_neg]
    exact ⟨id,rfl⟩
  have hn := lt_of_le_of_ne NeZero.one_le (Ne.symm hq)
  refine ⟨1-conj s,by simp,by simp,?_,?_⟩
  · intro h
    rw [completedLSym_one_sub hχ,completedLSym_inv_eq_conj hn (ne_one_of_primitive hn hχ),
      starRingEnd_self_apply,h,map_zero,mul_zero]
  · rw [logDeriv_completedLSym_one_sub_conj hn hχ,norm_neg,Complex.norm_conj]

omit [NeZero q] in
theorem not_exceptional (κ : ℕ) (hl : left ≤ s.re) (h0 : s ≠ 0) :
    s + κ ≠ 0 ∧ Complex.Gammaℝ (s+κ) ≠ 0 := by
  suffices hh : ∀ k : ℕ, s + κ ≠ -(2*(k:ℂ)) by
    exact ⟨by simpa using hh 0, fun he => by
      obtain ⟨k,hk⟩ := Complex.Gammaℝ_eq_zero_iff.mp he
      exact hh k hk⟩
  intro k hk
  by_cases h : κ + k = 0
  · have hκ : κ = 0 := by omega
    have hk' : k = 0 := by omega
    exact h0 (by simpa [hκ,hk'] using hk)
  have he := congrArg Complex.re hk
  have h' : (1:ℝ) ≤ κ + (k:ℝ) := by exact_mod_cast (show 1 ≤ κ + k by omega)
  simp at he
  unfold left at hl
  linarith [Nat.cast_nonneg (α:=ℝ) k]

theorem L_sym_iff (χ : DC q) (hl : left ≤ s.re) (h0 : s ≠ 0) :
    χ.LFunction s = 0 ↔ completedLSym χ s = 0 := by
  rw [LFunction_eq_completed_div_gammaFactor χ s (.inl h0),gammaFactor_eq_parity,
    completedLSym_eq_zero_iff',div_eq_zero_iff]
  exact or_iff_left (not_exceptional _ hl h0).2

theorem outside (hχ : χ.IsPrimitive) (hl : left ≤ s.re) (hu : s.re ≤ 0) (h0 : s ≠ 0) :
    χ.LFunction s ≠ 0 := by
  have h1 : s ≠ 1 := by intro e; rw [e,Complex.one_re] at hu; linarith
  obtain ⟨z,hr,hi,hz,_⟩ := reflect_info hχ h0 h1
  have hz0 : z ≠ 0 := by intro e; rw [e,Complex.zero_re] at hr; linarith
  have hz1 : z ≠ 1 := by
    intro e
    rw [e,Complex.one_re] at hr
    rw [e,Complex.one_im,abs_zero,eq_comm,abs_eq_zero] at hi
    exact h0 (Complex.ext (by rw [Complex.zero_re]; linarith) (by rw [Complex.zero_im,hi]))
  intro he
  exact χ.LFunction_ne_zero_of_one_le_re (.inr hz1) (by linarith)
    ((L_sym_iff χ (by linarith) hz0).mpr (hz ((L_sym_iff χ hl h0).mp he)))


end
end EHWindow.Direct
