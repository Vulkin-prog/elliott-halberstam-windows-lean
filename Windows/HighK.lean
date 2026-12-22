module

public import Windows.DenominatorSum
public import Windows.SieveLevel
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

/-! # The part of the kernel with large Möbius index -/

theorem reciprocal_square_Ioc (hK : 0 < K) (hn : K ≤ N) :
    ∑ k ∈ Ioc K N, 1/(k:ℝ)^2 ≤ 1/(K:ℝ) - 1/(N:ℝ) := by
  induction N,hn using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    have h : 0 < (n:ℝ) := by exact_mod_cast hK.trans_le hn
    have he : Ioc K (n+1) = insert (n+1) (Ioc K n) := by ext; simp; omega
    rw [he,sum_insert (by simp)]
    have hh : 1/((n:ℝ)+1)^2 ≤ 1/n-1/((n:ℝ)+1) := by
      field_simp
      linarith
    push_cast
    linarith

theorem reciprocal_square_tail (hK : 0 < K) (hS : ∀ k ∈ S, K < k) :
    ∑ k ∈ S, 1/(k:ℝ)^2 ≤ 1/(K:ℝ) := by
  let N := K + S.sup id
  have hn : K ≤ N := Nat.le_add_right _ _
  have hs : S ⊆ Ioc K N := fun k hk =>
    mem_Ioc.mpr ⟨hS k hk,(le_sup (f:=id) hk).trans (Nat.le_add_left _ _)⟩
  exact (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => by positivity)).trans
    ((reciprocal_square_Ioc hK hn).trans (sub_le_self _ (by positivity)))

theorem high_diagonal (hQ : 0 < Q) (hK : 0 < K) (m : ℕ) :
    |arith Q (tailK Q K) m m| ≤ Q^2/K := by
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have h := reciprocal_square_tail hK (S:=tailK Q K) fun k hk => (mem_tailK.mp hk).2
  rw [← mul_one_div (Q^2)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h (sq_nonneg _))
  rw [mul_sum]
  refine sum_le_sum fun k _ => (abs_sum_le_sum_abs _ _).trans ?_
  have hs := active_subset Q k
  have hq : 0 ≤ Q/k := by positivity
  calc
    _ ≤ ∑ _d ∈ active Q k, Q/(k:ℝ) := by
      refine sum_le_sum fun d hd => ?_
      rw [divTerm,delta_self,ite_eq_left (dvd_zero _),abs_mul,abs_of_nonneg (φ_nn _)]
      exact (mul_le_mul_of_nonneg_right (mu_le _) (φ_nn _)).trans
        ((one_mul _).le.trans ((φ_le d).trans (mem_moduli.mp (hs hd)).2))
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul]
      exact (mul_le_mul_of_nonneg_right (moduli_size hq hs) hq).trans_eq (by ring)

theorem high_form (hQ : 0 < Q) (hK : 0 < K) (hk : (K:ℝ) ≤ Q)
    (hM : 0 < M) (hD : 0 < D) (hm : H ∣ M) (hf : BlockZero D H f) (g : ℕ → ℂ) :
    ‖form M (arith Q (tailK Q K)) f g‖ ≤
      ((3+Real.log K)*Q*(28*M/D+8*(Q/K))) * len M f * len M g := by
  let N := ⌊Q/K⌋₊
  have hlog := Real.log_nonneg (show (1:ℝ) ≤ K by exact_mod_cast hK)
  have hc : 0 ≤ (3+Real.log K)*Q := by positivity
  have hn : N ≤ ⌊Q⌋₊ := Nat.floor_mono
    (div_le_self hQ.le (by exact_mod_cast hK))
  have hl := len_nn M f
  have hg := len_nn M g
  refine (spectral_abs ..).trans ?_
  rw [← sum_subset (spectrum_mono hn) _]
  · calc
      _ ≤ ∑ x ∈ spectrum N, ((3+Real.log K)*Q)*(sampProd M f g x / x.den) := by
        refine sum_le_sum fun x hx => ?_
        have hu := (mem_spectrum.mp (spectrum_mono hn hx)).2
        have hh := tail_mode_le hQ hK hk x.den_pos ((Nat.cast_le.mpr hu).trans (Nat.floor_le hQ.le))
        exact (mul_le_mul_of_nonneg_right hh (samp_nn ..)).trans_eq (by ring)
      _ ≤ _ := by
        rw [← mul_sum]
        refine (mul_le_mul_of_nonneg_left (weighted_samples hM hD hm hf g N) hc).trans ?_
        rw [← mul_assoc,← mul_assoc]
        have hN : (N:ℝ) ≤ Q/K := Nat.floor_le (by positivity)
        gcongr
  · intro x hx hxn
    have hx' : Q/K < (x.den:ℝ) := lt_of_not_ge fun h =>
      hxn (mem_spectrum.mpr ⟨(mem_spectrum.mp hx).1,Nat.le_floor h⟩)
    rw [tail_mode_zero hK hx',abs_zero,zero_mul]

namespace Level
variable (h : Level Q M P H)
include h

theorem cube : ((P^3:ℕ):ℝ) ≤ Q := by
  rw [Nat.cast_pow]
  exact (pow_le_pow_right₀ h.one.le (by decide : 3 ≤ 100)).trans h.small

theorem M_le : (M:ℝ) ≤ Q^2 := by
  rw [sq]
  exact h.short.trans (mul_le_mul_of_nonneg_left
    ((le_self_pow₀ h.one.le (by decide : 100≠0)).trans h.small) h.qp.le)

theorem log_cube : 3 + Real.log ((P^3:ℕ):ℝ) ≤ 3*(P:ℝ) := by
  rw [Nat.cast_pow,Real.log_pow]
  push_cast
  linarith [Real.log_le_sub_one_of_pos h.pp]

theorem cover : (M:ℝ)/cap P ≤ Q/(P:ℝ)^3 := by
  have hp := h.pp
  have hq := h.qp
  unfold cap
  push_cast
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  calc
    _ ≤ Q*(P:ℝ) * (P:ℝ)^3 := mul_le_mul_of_nonneg_right h.short (by positivity)
    _ = Q * (P:ℝ)^4 := by ring
    _ ≤ _ := by
      exact mul_le_mul_of_nonneg_left ((pow_le_pow_right₀ h.one.le (by decide : 4 ≤ 7)).trans
        (le_mul_of_one_le_left (by positivity) (by norm_num))) hq.le

theorem high_price :
    (3+Real.log ((P^3:ℕ):ℝ))*Q*(28*M/cap P+8*(Q/((P^3:ℕ):ℝ))) +
      Q^2/((P^3:ℕ):ℝ) ≤ 109*Q^2/P := by
  have hp := h.pp
  have hq := h.qp
  have he := h.log_cube
  rw [Nat.cast_pow] at he ⊢
  rw [mul_div_assoc (28:ℝ)]
  calc
    _ ≤ 3*(P:ℝ)*Q*(28*(Q/(P:ℝ)^3)+8*(Q/(P:ℝ)^3)) + Q^2/(P:ℝ)^3 := by
      gcongr ?_ * Q * (28*?_+_) + _
      exact h.cover
    _ = 108*Q^2/(P:ℝ)^2 + Q^2/(P:ℝ)^3 := by field_simp; ring
    _ ≤ 108*Q^2/P + Q^2/P := by
      gcongr
      · exact le_self_pow₀ h.one.le (by decide)
      · exact le_self_pow₀ h.one.le (by decide)
    _ = _ := by ring

theorem high_off (hf : BlockZero (cap P) H f) (g : ℕ → ℂ) :
    ‖form M (off (arith Q (tailK Q (P^3)))) f g‖ ≤ (109*Q^2/P)*len M f *len M g := by
  have hp := Nat.pow_pos h.p (n:=3)
  refine (form_off (by positivity) (fun m _ => high_diagonal h.qp hp m) f g).trans ?_
  apply (add_le_add (high_form h.qp hp h.cube h.mp (by have := h.cap_pos; omega)
    h.dvd hf g) le_rfl).trans
  rw [← add_mul,← add_mul]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h.high_price (len_nn ..)) (len_nn ..)

end Level

end Sieve

end
end EHWindow
