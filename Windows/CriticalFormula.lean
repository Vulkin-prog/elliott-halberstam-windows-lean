module

public import Windows.ZeroBudget
import Zeta23.ThmE.SeamL
import Zeta23.RvM.LocalCount
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open Finset Filter
open scoped Real Classical ComplexConjugate Topology
noncomputable section
namespace EHWindow
@[expose] public section

open Complex (I)
variable {b t : ℝ} {q L : ℕ} {χ : DC q} {ρ : ℂ}

/-! # Closed windows and the phase of a single zero in §1 -/

theorem mult_pos [NeZero q] (hχ : χ.IsPrimitive) (hρ : NontrivialZero χ ρ) :
    1 ≤ mult χ ρ := by
  rw [NontrivialZero,dirL_eq] at hρ
  rw [mult,dirL_eq]
  rcases eq_or_lt_of_le (show 1 ≤ q from NeZero.one_le) with hq|hq
  · subst q
    rw [DirichletCharacter.LFunction_modOne_eq] at hρ ⊢
    exact Zeta23.zetaSeam.one_le_mult ρ hρ
  · exact Zeta23.ThmE.LSeam_one_le_mult hq hχ ρ hρ

theorem finite_test (hb : Admissible b) (B : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ L : ℕ in atTop, ∀ {q : ℕ} [NeZero q], (q:ℝ) ≤ Q b L →
      ∀ χ ∈ prim q, ∀ t : ℝ, |t| ≤ (L:ℝ)^B →
        (window b t χ).Finite ∧ (∀ ρ ∈ window b t χ, 1 ≤ mult χ ρ) ∧ (count b t χ : ℝ) ≤ C*L := by
  obtain ⟨C,hC,h⟩ := count_uniform b
  refine ⟨C,zero_lt_one.trans_le hC,?_⟩
  filter_upwards [h,height_room B] with L hL he
  intro q _ hq χ hχ t ht
  have hp := mem_prim.mp hχ
  exact ⟨finite_window hp b t,fun _ hz => mult_pos hp hz.1,
    hL (hq.trans (Q_le_X hb L)) χ hp t (ht.trans he)⟩

theorem kernel_on_line (b : ℝ) (L : ℕ) (t : ℝ) (hz : ρ.re = 1/2) :
    kernel b L t ρ = Complex.exp (I*b*L*t) * (R b L:ℂ)^(I*ρ.im) *
      (↑((1+h b)/(1+h b*Real.cosh (π*(ρ.im-t)))):ℂ)^L := by
  have hs : Complex.sin (π*(ρ-t*I)) = ↑(Real.cosh (π*(ρ.im-t))) := by
    rw [Complex.sin_eq]
    simp [hz,show π * (2:ℝ)⁻¹ = π/2 by ring,Complex.sin_pi_div_two,Complex.cos_pi_div_two]
  have hc : (1:ℝ)+h b = Real.exp (b/2) := by unfold h; ring
  have he : ρ = 1/2 + ρ.im * I := by
    nth_rw 1 [← Complex.re_add_im ρ]
    rw [hz]
    push_cast
    rfl
  rw [kernel,F,hs,hc,Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (X_pos L).ne'),
    Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (R_pos b L).ne'),
    ← Complex.ofReal_log (X_pos L).le,← Complex.ofReal_log (R_pos b L).le,log_X,log_R,
    Complex.ofReal_div,Complex.ofReal_exp,div_pow,div_pow,← Complex.exp_natCast_mul,
    ← Complex.exp_natCast_mul,mul_div_assoc',mul_div_assoc',← Complex.exp_add,← Complex.exp_add,
    ← Complex.exp_add]
  push_cast
  congr 2
  rw [he]
  simp
  ring

end
end EHWindow
