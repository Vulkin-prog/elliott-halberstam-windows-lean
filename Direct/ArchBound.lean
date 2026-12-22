module

public import Direct.Arch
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


/-! # A bound for the logarithmic derivative on all three new sides -/
variable {κ : ℕ}

theorem right_arch (q : ℕ) [NeZero q] (hC : 0 < C) (hc : gammaBound C)
    (hs : 1/2 ≤ s.re) (hu : s.re ≤ 3) (hk : κ ≤ 1) :
    ‖logDeriv (archChi q κ) s‖ ≤ Real.log q + |Real.log π| + C*(2+|s.im|) := by
  let z := (s+κ)/2
  have hr : z.re = (s.re + κ)/2 := by simp [z]
  have hi : z.im = s.im/2 := by simp [z]
  have hκ : (κ:ℝ) ≤ 1 := by exact_mod_cast hk
  have h := hc z (by linarith [Nat.cast_nonneg (α:=ℝ) κ]) (by linarith)
  have he : Real.log (2+|z.im|) ≤ 2+|s.im| := by
    rw [hi,abs_div,abs_of_pos (show (0:ℝ)<2 by norm_num)]
    linarith [Real.log_le_sub_one_of_pos (show 0<2+|s.im|/2 by positivity),abs_nonneg s.im]
  have hh := h.trans (mul_le_mul_of_nonneg_left he hC.le)
  rw [logDeriv_archChi _ _ (by linarith)]
  apply (norm_add_le _ _).trans
  apply (add_le_add le_rfl (norm_add_le _ _)).trans
  rw [norm_div,norm_div,norm_neg,norm_mul,norm_div,norm_one,
    Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (log_q_nonneg q),
    Complex.norm_real,Real.norm_eq_abs]
  norm_num
  change _ + (_ + _ * ‖z.digamma‖) ≤ _
  linarith [log_q_nonneg q,abs_nonneg (Real.log π),norm_nonneg z.digamma]

theorem far_at_left (hl : s.re = left ∨ 1 ≤ |s.im|) (κ : ℕ) :
    (1:ℝ)/25 ≤ ‖s+κ‖ := by
  rcases hl with h|h
  · apply le_trans _ (Complex.abs_re_le_norm _)
    rw [Complex.add_re,Complex.natCast_re,h,left]
    rcases Nat.eq_zero_or_pos κ with rfl|hκ
    · norm_num
    have hu : (1:ℝ) ≤ κ := by exact_mod_cast hκ
    exact le_trans (by linarith) (le_abs_self _)
  · apply le_trans _ (Complex.abs_im_le_norm _)
    rw [Complex.add_im,Complex.natCast_im,add_zero]
    linarith

theorem upper_arch (q : ℕ) [NeZero q] (hC : 0 < C) (hc : gammaBound C)
    (hs : left ≤ s.re) (hu : s.re < 1/2) (hk : κ ≤ 1)
    (hl : s.re = left ∨ 1 ≤ |s.im|) :
    ‖logDeriv (archChi q κ) s‖ ≤ archBudget C q 12 |s.im| := by
  have hh := far_at_left hl 0
  have h0 : s ≠ 0 := by intro e; norm_num [e] at hh
  have ham := right_arch (s:=s+2) q hC hc
    (by simp; unfold left at hs; linarith) (by simp;linarith) hk
  rw [show (s+2).im = s.im by simp] at ham
  rw [(arch_shift q κ hs h0).2]
  apply (norm_sub_le _ _).trans
  have hinv : ‖1/(s+κ)‖ ≤ 25 := by
    rw [one_div,norm_inv]
    exact (inv_anti₀ (by norm_num) (far_at_left hl κ)).trans (by norm_num)
  unfold archBudget
  push_cast
  linarith

theorem sides (hC : 0 < C) (hc : gammaBound C) (hχ : χ.IsPrimitive)
    (hs : left ≤ s.re) (hu : s.re < 1/2) (hl : s.re = left ∨ 1 ≤ |s.im|)
    (hn : ∀ z : ℂ, z.re = 1-s.re → |z.im| = |s.im| → χ.LFunction z ≠ 0) :
    χ.LFunction s ≠ 0 ∧ ∃ z : ℂ, z.re = 1-s.re ∧ |z.im| = |s.im| ∧
      ‖logDeriv χ.LFunction s‖ ≤ ‖logDeriv χ.LFunction z‖ + 2 * archBudget C q 12 |s.im| := by
  have hh := far_at_left hl 0
  have h0 : s ≠ 0 := by intro e; norm_num [e] at hh
  have h1 : s ≠ 1 := by intro e; rw [e,Complex.one_re] at hu; linarith
  obtain ⟨z,hr,hi,hz,he⟩ := reflect_info hχ h0 h1
  have hz0 : z ≠ 0 := by intro e; rw [e,Complex.zero_re] at hr; linarith
  have hz1 : z ≠ 1 := by
    intro e
    rw [e,Complex.one_re] at hr
    rw [e,Complex.one_im,abs_zero,eq_comm,abs_eq_zero] at hi
    exact h0 (Complex.ext (by rw [Complex.zero_re]; linarith) (by rw [Complex.zero_im,hi]))
  have hzl : left ≤ z.re := by unfold left; linarith
  have ha := hn z hr hi
  have hn' : χ.LFunction s ≠ 0 := fun h =>
    ha ((L_sym_iff χ hzl hz0).mpr (hz ((L_sym_iff χ hs h0).mp h)))
  refine ⟨hn',z,hr,hi,?_⟩
  have h₂ := right_arch (s:=z) q hC hc (by linarith) (by unfold left at hs; linarith)
    (parity_le_one' χ)
  rw [← split_sym χ hzl hz0 hz1 ha,hi] at h₂
  have h₃ := upper_arch q hC hc hs hu (parity_le_one' χ) hl
  rw [← split_sym χ hs h0 h1 hn'] at h₃
  unfold archBudget at h₃ ⊢
  linarith [norm_le_norm_add_norm_sub (logDeriv (completedLSym χ) s) (logDeriv χ.LFunction s),
    norm_le_norm_sub_add (logDeriv (completedLSym χ) z) (logDeriv χ.LFunction z),
    Nat.cast_nonneg (α:=ℝ) 12]


end
end EHWindow.Direct
