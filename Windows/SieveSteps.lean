module

public import Windows.Controlled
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

/-! # Bilinear increments in one index -/

def remainder (U : ℝ) (S : Finset ℕ) (f g : ℕ → ℂ) :=
  corr U (poly S f) (poly S g) - Sieve.diag U S f g

theorem poly_mask (hs : S ⊆ T) (f : ℕ → ℂ) :
    poly T (mask S f) = poly S f := by
  funext q χ
  exact mask_sum hs (fun n z => z*χ n) (fun _ => by simp) f

theorem diag_mask (hs : S ⊆ T) (U : ℝ) (f g : ℕ → ℂ) :
    Sieve.diag U T (mask S f) (mask S g) = Sieve.diag U S f g := by
  rw [Sieve.diag,Sieve.diag, mask_sum hs (fun n z => (Sieve.count U n:ℂ)*z*conj (mask S g n))
      (fun _ => by simp)]
  exact sum_congr rfl fun n hn => by rw [mask,ite_eq_left hn]

theorem poly_sub (S : Finset ℕ) (f g : ℕ → ℂ) :
    poly S (f-g) = poly S f - poly S g := by
  funext q χ
  simp only [poly,Pi.sub_apply,sub_mul,sum_sub_distrib]

theorem remainder_change (U : ℝ) (T : Finset ℕ) (f g u v : ℕ → ℂ) :
    remainder U T f g - remainder U T u v =
      remainder U T (f-u) g + remainder U T u (g-v) := by
  simp only [remainder,poly_sub,corr,Sieve.diag,Pi.sub_apply,map_sub,sub_mul,mul_sub,sum_sub_distrib]
  ring

theorem remainder_diff (U : ℝ) (hs : S ⊆ T) (f g : ℕ → ℂ) :
    remainder U T f g - remainder U S f g =
      remainder U T (f-mask S f) g + remainder U T (mask S f) (g-mask S g) := by
  rw [← remainder_change]
  simp only [remainder,poly_mask hs,diag_mask hs]

theorem new_mass (hf : Controlled b L f) (hb : Admissible b) (h : GoodMass b L) (j : ℕ) :
    mass (cutAt b L (j+1)) (f-mask (cutAt b L j) f) ≤
      Real.exp (-(j:ℝ))^2*(coefficientCost b * width L) := by
  have he := (sum_le_sum_of_subset_of_nonneg (cutAt_core b L (j+1))
    (fun p _ _ => envelope_nn hb L p)).trans h
  refine le_trans ?_ (mul_le_mul_of_nonneg_left he (sq_nonneg _))
  rw [mul_sum]
  refine sum_le_sum fun p hp => ?_
  rw [Pi.sub_apply,mask]
  split
  · rw [sub_self,norm_zero,zero_pow (by decide : 2 ≠ 0)]
    exact mul_nonneg (sq_nonneg _) (envelope_nn hb ..)
  · next hn =>
      have hh : (j:ℝ) < z b L p := lt_of_not_ge
        (fun h => hn (mem_filter.mpr ⟨cutAt_core _ _ _ hp,h⟩))
      rw [sub_zero]
      exact hf p _ (hh.le.trans (le_abs_self _))

theorem sqrt_product {x y d K : ℝ} (hd : 0 ≤ d) (hk : 0 ≤ K)
    (hx : x ≤ d^2*K) (hy : y ≤ K) :
    √x * √y ≤ d*K := by
  refine (mul_le_mul (Real.sqrt_le_sqrt hx) (Real.sqrt_le_sqrt hy)
    (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)).trans_eq ?_
  rw [Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq hd,mul_assoc,Real.mul_self_sqrt hk]


end Mix

end
end EHWindow
