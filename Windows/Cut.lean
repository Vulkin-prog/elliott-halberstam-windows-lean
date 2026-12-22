module

public import Windows.Explicit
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


/-! # A convenient common finite cutoff

The right contour is at 1 + 1/100. Sacrificing half of that margin
allows a single truncation, independent of the twist and of the modulus.
The large numerical exponent has no effect on a logarithmic saving. -/

def ceilingX (L : ℕ) := X L ^ (1000:ℝ)
def cut (L : ℕ) := moduli (ceilingX L)

theorem ceilingX_pos (L : ℕ) : 0 < ceilingX L := Real.rpow_pos_of_pos (X_pos _) _

theorem X_one (L : ℕ) : 1 ≤ X L := Real.one_le_exp_iff.mpr (Nat.cast_nonneg _)
theorem X_le_ceiling (L : ℕ) : X L ≤ ceilingX L :=
  Real.self_le_rpow_of_one_le (X_one _) (by norm_num)

theorem log_ceiling (L : ℕ) : Real.log (ceilingX L) = 1000*L := by
  rw [ceilingX,Real.log_rpow (X_pos _),log_X]

theorem cut_log (hn : n ∈ cut L) : Real.log (n:ℝ) ≤ 1000*L :=
  (Real.log_le_log (Nat.cast_pos.mpr (mem_moduli.mp hn).1) (mem_moduli.mp hn).2).trans_eq
    (log_ceiling L)

theorem cut_Λ (hn : n ∈ cut L) : Λ n ≤ 1000*L :=
  ArithmeticFunction.vonMangoldt_le_log.trans (cut_log hn)

def dirMass (a : ℝ) (n : ℕ) :=
  ‖LSeries.term (fun m => (Λ m : ℂ)) (a : ℂ) n‖

theorem mass_summable (ha : 1 < a) : Summable (dirMass a) := by
  have h : Summable (LSeries.term (fun m => (Λ m : ℂ)) (a:ℂ)) :=
    ArithmeticFunction.LSeriesSummable_vonMangoldt (by simpa)
  exact h.norm

theorem six_pow (L : ℕ) : (6:ℝ)^L ≤ Real.exp (L*2) := by
  rw [Real.exp_natCast_mul]
  have h : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
  apply pow_le_pow_left₀ (by norm_num)
  rw [h]
  nlinarith [Real.exp_one_gt_d9]

theorem real_majorant (hb : Admissible b) :
    ∃ C : ℝ, 0 < C ∧ ∀ {L : ℕ}, 0 < L → ∀ t : ℝ, ∀ n : ℕ,
      ‖primeTerm b L t n‖ ≤ C * X L^(4:ℝ) * dirMass cLine n := by
  let f := fun u : ℝ => Real.exp (-|u|)
  let M := Real.exp (T b) * (|(∫ u, f u)|+1) / (2*π)
  have hm : 0 < M := by unfold M; positivity
  refine ⟨M,hm,?_⟩
  intro L hL t n
  have hn : 0 ≤ dirMass cLine n := norm_nonneg _
  let K := Real.exp (L*2) * (6^L * Real.exp (T b))
  have hk : 0 < K := by unfold K; positivity
  let a := fun n : ℕ => (Λ n : ℂ)
  have he : ‖primeTerm b L t n‖ =
      ‖(∫ u, test b L 0 (line cLine u) * LSeries.term a (line cLine u) n) / twoπ‖ := by
    rw [term_vertical (f:=a) hb hL (show Safe cLine from safe_c) 0 (by simp [a]),primeTerm_norm]
    exact (primeTerm_norm b L 0 n).symm
  have hf : Integrable f := exp_abs_integrable
  rw [he,norm_div,twoπ_norm]
  have hu : ∀ᵐ u : ℝ, ‖test b L 0 (line cLine u) * LSeries.term a (line cLine u) n‖ ≤
      K * dirMass cLine n * f u := by
    refine Eventually.of_forall fun u => ?_
    have h := test_decay hb hL 0 (s := line cLine u) (by rw [line_re]; exact safe_c)
    rw [line_im,abs_zero,Real.exp_zero,mul_one] at h
    rw [norm_mul,term_norm,mul_right_comm K]
    exact mul_le_mul_of_nonneg_right h hn
  have hi := norm_integral_le_of_norm_le (hf.const_mul (K * dirMass cLine n)) hu
  rw [integral_const_mul] at hi
  refine (div_le_div_of_nonneg_right (hi.trans (mul_le_mul_of_nonneg_left
    (show (∫ u, f u) ≤ |(∫ u, f u)|+1 by linarith [le_abs_self (∫ u, f u)]) (by positivity)))
    (by positivity)).trans ?_
  have hK : K ≤ X L^(4:ℝ)*Real.exp (T b) := by
    unfold K
    rw [exp_scale,show 4*(L:ℝ) = L*2+L*2 by ring,Real.exp_add,mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (six_pow L)
      (Real.exp_pos _).le) (Real.exp_pos _).le
  apply (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hK hn) (by positivity)) (by positivity)).trans_eq
  unfold M
  ring

theorem large_mass (hn : n ∉ cut L) :
    X L^(4:ℝ) * dirMass cLine n ≤ (X L)⁻¹ * dirMass (1+1/200) n := by
  rcases eq_or_ne n 0 with rfl|hne
  · simp [dirMass]
  have hp := X_pos L
  have hp' : 0 < (n:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hne
  have h : ceilingX L ≤ (n:ℝ) := le_of_not_ge fun h =>
    hn (mem_moduli.mpr ⟨Nat.pos_of_ne_zero hne,h⟩)
  have h' := Real.rpow_le_rpow (ceilingX_pos L).le h (by norm_num : (0:ℝ) ≤ 1/200)
  rw [ceilingX,← Real.rpow_mul hp.le,show (1000:ℝ)*(1/200) = 4+1 by norm_num,
    Real.rpow_add_one hp.ne'] at h'
  simp only [dirMass,LSeries.norm_term_eq,ite_eq_right hne,Complex.ofReal_re]
  rw [show cLine = (1+1/200:ℝ)+1/200 by unfold cLine; norm_num,
    Real.rpow_add hp',div_mul_eq_div_div]
  rw [← mul_div_assoc,div_le_iff₀ (by positivity),← div_eq_inv_mul,div_mul_eq_mul_div,
    le_div_iff₀ hp,mul_right_comm]
  exact (mul_le_mul_of_nonneg_right h' (by positivity)).trans_eq (mul_comm ..)

theorem cut_tail (hb : Admissible b) :
    ∀ᶠ L : ℕ in atTop, ∀ t : ℝ, ∀ f : ℕ → ℂ, (∀ n, ‖f n‖ ≤ ‖primeTerm b L t n‖) →
      ‖(∑' n, f n) - ∑ n ∈ cut L, f n‖ ≤ 1 := by
  obtain ⟨C,hC,h⟩ := real_majorant hb
  let g := dirMass (1+1/200)
  have hg : Summable g := mass_summable (by norm_num)
  filter_upwards [eventually_gt_atTop 0,tends_X.eventually
    (eventually_ge_atTop (C*∑' n, g n))] with L hL hx t f hf
  have hs := (prime_summable hb hL t).norm.of_norm_bounded hf
  rw [← hs.sum_add_tsum_compl (s:=cut L), add_sub_cancel_left]
  let S : Set ℕ := (cut L : Set ℕ)ᶜ
  have ht : Summable (fun n : S => ‖f n‖) := hs.norm.subtype _
  have hp := X_pos L
  have hu : ∀ n : S, ‖f n‖ ≤ C*(X L)⁻¹*g n := by
    intro n
    apply ((hf n).trans (h hL t n)).trans
    rw [mul_assoc,mul_assoc]
    exact mul_le_mul_of_nonneg_left (large_mass n.property) hC.le
  apply (norm_tsum_le_tsum_norm ht).trans
  apply (ht.tsum_le_tsum_of_inj Subtype.val Subtype.val_injective
    (fun n _ => mul_nonneg (by positivity) (norm_nonneg _)) hu
    (hg.mul_left (C*(X L)⁻¹))).trans
  rw [tsum_mul_left,mul_right_comm,← div_eq_mul_inv,div_le_one hp]
  exact hx

end
end EHWindow
