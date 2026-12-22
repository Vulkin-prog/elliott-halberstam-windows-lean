module

public import Windows.ShortBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open Finset Filter
open scoped Real Classical ComplexConjugate Topology
noncomputable section
namespace EHWindow
@[expose] public section

open PrimeVariance (phase phase_add phase_norm phase_sub phase_neg phase_eq_one phase_sum)

namespace Sieve

variable {c d k n m H D N M : ℕ} {x y : ℚ} {B Q : ℝ}
variable {P r j ℓ : ℕ} {a U V : ℝ}
variable {q K : ℕ} {S T : Finset ℕ}
variable {A U₀ : Kernel} {f g : ℕ → ℂ} {C : ℝ}

/-! # Compression on both sides of the sharp off-diagonal form -/

theorem residual_bound (h : Level Q M P H) (hf : BlockZero (cap P) H f) (g : ℕ → ℂ) :
    ‖form M (bigK Q) f g‖ ≤ 265*Q^2/P * len M f * len M g := by
  have he : bigK Q = off (arith Q (tailK Q (P^3))) + off (arith Q (firstK (P^3))) :=
    funext fun _ => funext fun _ => bigK_split h.cube _ _
  rw [he,form_add]
  apply (norm_add_le _ _).trans
  have hn := norm_le_norm_sub_add (form M (off (arith Q (firstK (P^3)))) f g)
    (form M (shortK Q (P^3)) f g)
  exact (add_le_add (h.high_off hf g) (hn.trans (add_le_add (h.short_form f g)
    (h.approx_off hf g)))).trans_eq (by ring)

theorem compression_diff (h : Level Q M P H) {u v : ℕ → ℂ}
    (hf : BlockZero (cap P) H (f-u)) (hg : BlockZero (cap P) H (g-v))
    {X Y : ℝ} (hf' : len M f ≤ X) (hu' : len M u ≤ X)
    (hg' : len M g ≤ Y) (hv' : len M v ≤ Y) :
    ‖form M (bigK Q) f g - form M (bigK Q) u v‖ ≤ 1060*Q^2/P * X * Y := by
  have hx := (len_nn ..).trans hf'
  have hy := (len_nn ..).trans hg'
  have hl : len M (f-u) ≤ 2*X := (len_sub M _ _).trans (by linarith)
  have hr : len M (g-v) ≤ 2*Y := (len_sub M _ _).trans (by linarith)
  have hl' : 0 ≤ len M g := len_nn ..
  have hr' : 0 ≤ len M u := len_nn ..
  rw [form_change]
  apply (norm_add_le _ _).trans
  rw [form_swap (bigK_symm Q) M u]
  refine (add_le_add (residual_bound h hf g) (residual_bound h hg u)).trans ?_
  calc
    _ ≤ 265*Q^2/P * (2*X) * Y + 265*Q^2/P * (2*Y) * X := by gcongr
    _ = _ := by ring

/-- Lemma 11.1, in induced operator norm, tested against arbitrary vectors. -/
theorem lemma_11_1 (h : Level Q M P H) (f g : ℕ → ℂ) :
    ‖form M (bigK Q) f g -
        form M (bigK Q) (projectP P H f) (projectP P H g)‖ ≤
      1060*Q^2/P * len M f * len M g :=
  compression_diff h (residual_zero _ _ _) (residual_zero _ _ _) le_rfl
    (project_len h.dvd _ _) le_rfl (project_len h.dvd _ _)

end Sieve

end
end EHWindow
