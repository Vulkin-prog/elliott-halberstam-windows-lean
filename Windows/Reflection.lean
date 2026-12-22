module

public import Windows.Residues
public import Mathlib.Analysis.SpecialFunctions.Gamma.Digamma
public import Zeta23.ThmE.GammaSideChi
import Zeta23.ThmE.FullLineChiProof
import Zeta23.ThmE.FoldChi
import Zeta23.WeilEF.XiLogDeriv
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

open Zeta23 ThmE

/-! # Reflecting a logarithmic derivative

The line on the left has real part `1/(L+4)`. The recurrence for the
digamma function makes the cost of approaching zero explicit. -/

variable {C : ℝ} [NeZero q]

def gammaBound (C : ℝ) : Prop :=
  ∀ s : ℂ, 1/4 ≤ s.re → s.re ≤ 2 → ‖s.digamma‖ ≤ C * Real.log (2+|s.im|)

theorem gamma_bound : ∃ C, 0 < C ∧ gammaBound C := digamma_growth_wide

def archBudget (C : ℝ) (q L : ℕ) (u : ℝ) : ℝ :=
  Real.log q + |Real.log π| + C*(2+u) + 2*(L+4)

theorem log_q_nonneg (q : ℕ) [NeZero q] : 0 ≤ Real.log (q : ℝ) :=
  Real.log_nonneg (by exact_mod_cast (NeZero.one_le : 1 ≤ q))

omit [NeZero q] in
theorem digamma_left (hC : 0 < C) (hc : gammaBound C)
    (hs : edge L ≤ s.re) (hu : s.re ≤ 1) {κ : ℕ} (hk : κ ≤ 1) :
    ‖((s+κ)/2).digamma‖ ≤ C*(2+|s.im|) + 2*(L+4) := by
  let z : ℂ := (s+κ)/2
  have hr : z.re = (s.re + κ)/2 := by simp [z]
  have hi : z.im = s.im/2 := by simp [z]
  have hl : edge L / 2 ≤ z.re := by rw [hr]; linarith [(Nat.cast_nonneg (α := ℝ) κ)]
  have he := edge_pos L
  have hm : (κ:ℝ) ≤ 1 := by exact_mod_cast hk
  have hn : ∀ m : ℕ, z ≠ -↑m := by
    intro m e
    rw [e,Complex.neg_re,Complex.natCast_re] at hl
    linarith [(Nat.cast_nonneg (α := ℝ) m)]
  have hd : z.digamma = (z+1).digamma - z⁻¹ := by
    rw [Complex.digamma_apply_add_one z hn, add_sub_cancel_right]
  change ‖z.digamma‖ ≤ _
  rw [hd]
  apply (norm_sub_le _ _).trans
  apply add_le_add
  · apply (hc (z+1) (by simp only [Complex.add_re,Complex.one_re]; linarith)
      (by simp only [Complex.add_re,Complex.one_re]; linarith)).trans
    apply mul_le_mul_of_nonneg_left _ hC.le
    rw [Complex.add_im,Complex.one_im,add_zero,hi,abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
    linarith [Real.log_le_sub_one_of_pos (show 0 < 2+|s.im|/2 by positivity),abs_nonneg s.im]
  · have hnorm := hl.trans (Complex.re_le_norm z)
    rw [norm_inv]
    apply (inv_anti₀ (by positivity) hnorm).trans
    rw [inv_div,div_eq_mul_inv,inv_edge]

theorem arch_left (hC : 0 < C) (hc : gammaBound C)
    (hs : edge L ≤ s.re) (hu : s.re ≤ 1) {κ : ℕ} (hk : κ ≤ 1) :
    ‖logDeriv (archChi q κ) s‖ ≤ archBudget C q L |s.im| := by
  rw [logDeriv_archChi q κ ((edge_pos L).trans_le hs)]
  apply (norm_add_le _ _).trans
  apply (add_le_add le_rfl (norm_add_le _ _)).trans
  have hg := digamma_left hC hc hs hu hk
  rw [norm_div,norm_div,norm_neg,norm_mul,norm_div,norm_one,
    Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (log_q_nonneg q),
    Complex.norm_real,Real.norm_eq_abs]
  norm_num [archBudget]
  linarith [log_q_nonneg q,abs_nonneg (Real.log π),norm_nonneg ((s+κ)/2).digamma]

omit [NeZero q] in
theorem arch_zeta (hC : 0 < C) (hc : gammaBound C)
    (hs : edge L ≤ s.re) (hu : s.re ≤ 1) :
    ‖logDeriv Complex.Gammaℝ s‖ ≤ archBudget C 1 L |s.im| := by
  have h := arch_left (q:=1) (κ:=0) hC hc hs hu (by decide)
  rw [WeilEF.logDeriv_Gammaℝ ((edge_pos L).trans_le hs)]
  simpa [logDeriv_archChi 1 0 ((edge_pos L).trans_le hs)] using h

theorem reflection (hC : 0 < C) (hc : gammaBound C) (hχ : χ.IsPrimitive)
    (hs : edge L ≤ s.re) (hu : s.re < 1/2) :
    ∃ z : ℂ, z.re = 1 - s.re ∧ |z.im| = |s.im| ∧
      ‖logDeriv χ.LFunction s‖ ≤ ‖logDeriv χ.LFunction z‖ + 2 * archBudget C q L |s.im| := by
  have he := edge_pos L
  have hp := he.trans_le hs
  have h1 : s ≠ 1 := by intro e; rw [e,Complex.one_re] at hu; linarith
  have h0 : s ≠ 0 := by intro e; rw [e,Complex.zero_re] at hp; linarith
  have ha := off_line_nonzero hχ hp (fun h => h1 (mem_poles.mp h).2) hu.ne
  have hz : ∀ z : ℂ, z.re = 1-s.re → z ≠ 1 ∧ χ.LFunction z ≠ 0 := by
    intro z e
    have hn : z ≠ 1 := by intro h; rw [h,Complex.one_re] at e; linarith
    exact ⟨hn,off_line_nonzero hχ (by linarith) (fun h => hn (mem_poles.mp h).2)
      (by linarith)⟩
  suffices hh : ∃ z : ℂ, z.re = 1 - s.re ∧ |z.im| = |s.im| ∧
      ∃ v w : ℂ, ‖v‖ = ‖w‖ ∧ ‖v - logDeriv χ.LFunction s‖ ≤ archBudget C q L |s.im| ∧
        ‖w - logDeriv χ.LFunction z‖ ≤ archBudget C q L |s.im| by
    obtain ⟨z,hz',hi,v,w,hvw,hv,hw⟩ := hh
    exact ⟨z,hz',hi,by linarith [norm_le_norm_add_norm_sub v (logDeriv χ.LFunction s),
      norm_le_norm_sub_add w (logDeriv χ.LFunction z)]⟩
  by_cases hq : q = 1
  · subst q
    let z := 1-s
    have hr : z.re = 1-s.re := by simp [z]
    have hi : |z.im| = |s.im| := by simp [z]
    obtain ⟨hz1,hz'⟩ := hz z hr
    rw [DirichletCharacter.LFunction_modOne_eq] at ha hz' ⊢
    refine ⟨z,hr,hi,logDeriv completedRiemannZeta s,logDeriv completedRiemannZeta z,?_,?_,?_⟩
    · rw [show z = 1-s from rfl,WeilEF.logDeriv_completedZeta_one_sub s h0 h1,norm_neg]
    · rw [WeilEF.logDeriv_completedZeta s h1 ha hp, add_sub_cancel_right]
      exact arch_zeta hC hc hs (by linarith)
    · rw [WeilEF.logDeriv_completedZeta z hz1 hz' (by linarith),add_sub_cancel_right,← hi]
      exact arch_zeta hC hc (by linarith) (by linarith)
  · have hq' := lt_of_le_of_ne NeZero.one_le (Ne.symm hq)
    have hχ1 := ne_one_of_primitive hq' hχ
    let z := 1-conj s
    have hr : z.re = 1-s.re := by simp [z]
    have hi : |z.im| = |s.im| := by simp [z]
    obtain ⟨_,hz'⟩ := hz z hr
    refine ⟨z,hr,hi,logDeriv (completedLSym χ) s,logDeriv (completedLSym χ) z,?_,?_,?_⟩
    · rw [show z = 1-conj s from rfl,logDeriv_completedLSym_one_sub_conj hq' hχ s,
        norm_neg,Complex.norm_conj]
    · rw [logDeriv_completedLSym_sub_L hq' hχ1 hp ha]
      exact arch_left hC hc hs (by linarith) (parity_le_one' χ)
    · rw [logDeriv_completedLSym_sub_L hq' hχ1 (by linarith) hz',← hi]
      exact arch_left hC hc (by linarith) (by linarith) (parity_le_one' χ)

end
end EHWindow
