module

public import Windows.RationalSieve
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

/-! # Partial summation over the additive denominators

The weight of a frequency above D and up to N is the reciprocal of
its denominator. The prefix estimate has a constant and a quadratic
term. We sum the two contributions separately in the induction.
-/

theorem spectrum_mono (h : d ≤ N) : spectrum d ⊆ spectrum N :=
  fun _ hx => mem_spectrum.mpr ⟨(mem_spectrum.mp hx).1,(mem_spectrum.mp hx).2.trans h⟩

theorem denom_remainder {a b : ℝ} (hb : 0 ≤ b) (hD : 0 < D)
    {w : ℚ → ℝ} (he : ∀ n : ℕ, ∑ x ∈ spectrum n, w x ≤ a+b*(n:ℝ)^2)
    (hz : ∀ x ∈ spectrum D, w x = 0) (hn : D ≤ N) :
    ∑ x ∈ spectrum N, (1/(x.den:ℝ)-1/(N:ℝ))*w x ≤
      a/D - a/N + b*(N:ℝ) := by
  induction N,hn using Nat.le_induction with
  | base =>
    rw [sum_eq_zero (fun x hx => by rw [hz x hx,mul_zero]),sub_self,zero_add]
    positivity
  | succ n hn ih =>
    have h : 0 < n := hD.trans_le hn
    have hp : (0:ℝ) < n := by positivity
    rw [← sum_subset (s₁:=spectrum n) (s₂:=spectrum (n+1)) (spectrum_mono (Nat.le_succ n)) _]
    · have eq (x : ℚ) : (1/(x.den:ℝ)-1/((n+1:ℕ):ℝ))*w x =
          (1/(x.den:ℝ)-1/(n:ℝ))*w x + (1/n-1/((n+1:ℕ):ℝ))*w x := by ring
      rw [sum_congr rfl fun x _ => eq x,sum_add_distrib,← mul_sum]
      have ht : (0:ℝ) ≤ 1/n-1/((n+1:ℕ):ℝ) := by
        exact sub_nonneg.mpr (one_div_le_one_div_of_le hp (by simp))
      apply (add_le_add ih (mul_le_mul_of_nonneg_left (he n) ht)).trans
      push_cast
      have hh : b*n/((n:ℝ)+1) ≤ b := (div_le_iff₀ (by positivity)).mpr (by linarith)
      calc
        _ = a/D - a/((n:ℝ)+1) + b*n + b*n/((n:ℝ)+1) := by
          field_simp
          ring
        _ ≤ _ := by linarith
    · intro x hx hxn
      obtain ⟨hr,hd⟩ := mem_spectrum.mp hx
      have hh : ¬ x.den ≤ n := fun h => hxn (mem_spectrum.mpr ⟨hr,h⟩)
      rw [show x.den = n+1 by omega,sub_self,zero_mul]

theorem denom_sum {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hD : 0 < D)
    {w : ℚ → ℝ} (he : ∀ n : ℕ, ∑ x ∈ spectrum n, w x ≤ a+b*(n:ℝ)^2)
    (hz : ∀ x ∈ spectrum D, w x = 0) (N : ℕ) :
    ∑ x ∈ spectrum N, w x/(x.den:ℝ) ≤ a/D + 2*b*N := by
  rcases le_total N D with h|h
  · rw [sum_eq_zero (fun x hx => by rw [hz x (spectrum_mono h hx),zero_div])]
    positivity
  have hn := hD.trans_le h
  have hh := denom_remainder hb hD he hz h
  simp only [sub_mul,one_div,inv_mul_eq_div,sum_sub_distrib,← sum_div] at hh
  have hs := div_le_div_of_nonneg_right (he N) (Nat.cast_nonneg N : (0:ℝ) ≤ N)
  have he' : (a+b*(N:ℝ)^2)/N = a/N + b*N := by field_simp
  linarith

theorem weighted_samples (hM : 0 < M) (hD : 0 < D)
    (hm : H ∣ M) (hf : BlockZero D H f) (g : ℕ → ℂ) (N : ℕ) :
    ∑ x ∈ spectrum N, sampProd M f g x / x.den ≤
      (28*(M:ℝ)/D + 8*N)*len M f * len M g := by
  have hp := len_nn M f
  have hq := len_nn M g
  have he (n : ℕ) : ∑ x ∈ spectrum n, sampProd M f g x ≤
      28*(M:ℝ)*len M f *len M g + (4*len M f *len M g)*(n:ℝ)^2 :=
    (sample_product hM f g n).trans_eq (by ring)
  have hz (x : ℚ) (hx : x ∈ spectrum D) : sampProd M f g x = 0 := by
    rw [sampProd,sample,hf.freq hm hx,norm_zero,zero_mul]
  exact (denom_sum (by positivity) (by positivity) hD he hz N).trans_eq (by ring)

end Sieve

end
end EHWindow
