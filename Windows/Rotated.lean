module

public import Windows.LongSlabs
public import Windows.Lift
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

namespace Mix

open Sieve
variable {b t s w x y u v a c C D B U V : ℝ} {L j n M m p q N r : ℕ}
variable {S T : Finset ℕ}
variable {f g : ℕ → ℂ} {F G : Family}

/-! # The finite Dirichlet polynomial for minus the rephased zero sum -/

def rotated (b : ℝ) (L : ℕ) (t : ℝ) : Family :=
  fun _ χ => rotation b L t * Z b L t χ

def negZ (b : ℝ) (L : ℕ) (t : ℝ) : Family := -rotated b L t

def cutPoly (b : ℝ) (L : ℕ) (t : ℝ) := poly (cut L) (exactCoeff b L t)

theorem rotated_norm (b : ℝ) (L : ℕ) (t : ℝ) (χ : DC q) :
    ‖rotated b L t q χ‖ = ‖Z b L t χ‖ := by rw [rotated,norm_mul,rotation,cis_norm,one_mul]

theorem negZ_norm (b : ℝ) (L : ℕ) (t : ℝ) (χ : DC q) :
    ‖negZ b L t q χ‖ = ‖Z b L t χ‖ := by
  rw [negZ,Pi.neg_apply,Pi.neg_apply,norm_neg,rotated_norm]

theorem cutPoly_eq (b : ℝ) (L : ℕ) (t : ℝ) (χ : DC q) :
    cutPoly b L t q χ = rotation b L t * partialTwist b L t χ / (root L:ℂ) := by
  rw [cutPoly,poly,partialTwist,mul_sum,sum_div]
  exact sum_congr rfl fun n _ => by rw [exactCoeff]; ring

theorem cutPoly_norm (b : ℝ) (L : ℕ) (t : ℝ) (χ : DC q) :
    ‖negZ b L t q χ - cutPoly b L t q χ‖ =
      ‖partialTwist b L t χ - (-(root L:ℂ) * Z b L t χ)‖ / root L := by
  have hp := root_pos L
  have hr : (root L:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hp.ne'
  rw [norm_sub_rev,cutPoly_eq,negZ,Pi.neg_apply,Pi.neg_apply,rotated,
    show rotation b L t * partialTwist b L t χ / (root L:ℂ) - -(rotation b L t*Z b L t χ) =
      rotation b L t * (partialTwist b L t χ - (-(root L:ℂ)*Z b L t χ))/(root L:ℂ) by
        field_simp,
    norm_div,norm_mul,rotation,cis_norm,one_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hp]

theorem cutPoly_saving (hb : Admissible b) (B : ℝ) :
    ∀ᶠ L : ℕ in atTop, (1+X L^b*(L:ℝ)^(max 1 B+1))/root L ≤ 1/(L:ℝ) := by
  let k := max 1 B+1
  filter_upwards [le_Xpow (by linarith [hb.2] : 0 < 1/2-b) 2 (k+1),eventually_gt_atTop 0]
    with L he hL
  have hx := X_pos L
  have hp := root_pos L
  have hh : 1 ≤ X L^b*(L:ℝ)^k :=
    one_le_mul_of_one_le_of_one_le (Xb_one hb L)
      (Real.one_le_rpow (by exact_mod_cast hL) (by unfold k; linarith [le_max_left 1 B]))
  have h := mul_le_mul_of_nonneg_left he (Real.rpow_nonneg hx.le b)
  rw [← Real.rpow_add hx,add_sub_cancel,← Real.sqrt_eq_rpow,Real.rpow_add_one (by positivity)] at h
  rw [div_le_div_iff₀ hp (by positivity)]
  change (1+X L^b*(L:ℝ)^k)*L ≤ 1*Real.sqrt (X L)
  nlinarith [mul_le_mul_of_nonneg_right hh (Nat.cast_nonneg (α:=ℝ) L)]

theorem zero_energy (hb : Admissible b) (B : ℝ) :
    ∀ᶠ L : ℕ in atTop, ∀ t : ℝ, |t| ≤ (L:ℝ)^B →
      energy (Q b L) (negZ b L t - cutPoly b L t) ≤ Q b L^2/L := by
  filter_upwards [cutPoly_saving hb B,(tends_Q hb).eventually (eventually_ge_atTop 2),
    lemma_6_1 hb B,twist_tail hb,eventually_gt_atTop 0] with L hs hq he ht hL t h
  have hu : (1/(L:ℝ))^2 ≤ 1/L := pow_le_of_le_one (by positivity)
    (div_le_one_of_le₀ (by exact_mod_cast hL) (by positivity)) (by decide)
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left hu (sq_nonneg (Q b L))).trans_eq (by ring))
  apply energy_uniform (Q_pos b L).le
  intro q hq' χ hχ
  let : NeZero q := ⟨(band_pos hq').ne'⟩
  have hq₁ : q ≠ 1 := by
    intro hh
    have h₁ := (Sieve.mem_band.mp hq').2
    rw [hh,Nat.cast_one] at h₁
    linarith
  have hh := he (Sieve.mem_band.mp hq').1.2 (mem_prim.mp hχ) t h
  rw [ite_eq_right hq₁,zero_sub,← neg_mul] at hh
  have h₀ := ht t χ
  rw [norm_sub_rev] at h₀
  rw [Pi.sub_apply,Pi.sub_apply,cutPoly_norm]
  exact (div_le_div_of_nonneg_right (norm_approx h₀ hh) (root_pos L).le).trans hs


end Mix

end
end EHWindow
