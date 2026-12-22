module

public import Windows.Band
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

/-! # The bound at one reduced frequency, before and after the k cutoff -/

def modeCoeff (Q : ℝ) (S : Finset ℕ) (c : ℕ) :=
  ∑ k ∈ S, ∑ d ∈ active Q k, if c ∣ d then mu k * ratio d else 0

theorem at_conductor (hq : 0 < q) (c : ℕ) :
    ∑ k ∈ q.divisors, (if c ∣ q/k then mu k * ratio (q/k) else 0) =
      if c ∣ q then relative c (q/c) else 0 := by
  rw [← sum_filter]
  split_ifs with hc
  · have hh := Nat.pos_of_ne_zero (show q/c ≠ 0 from
      (Nat.div_pos (Nat.le_of_dvd hq hc) (Nat.pos_of_dvd_of_pos hc hq)).ne')
    have he : q.divisors.filter (fun k => c ∣ q/k) = (q/c).divisors := by
      ext k
      rw [mem_filter,Nat.mem_divisors,Nat.mem_divisors]
      constructor
      · rintro ⟨⟨hk,_⟩,h⟩
        exact ⟨(Nat.dvd_div_iff_mul_dvd hc).mpr (by
          rw [mul_comm]; exact (Nat.dvd_div_iff_mul_dvd hk).mp h),hh.ne'⟩
      · rintro ⟨hk,_⟩
        have h := hk.trans (Nat.div_dvd_of_dvd hc)
        exact ⟨⟨h,hq.ne'⟩,(Nat.dvd_div_iff_mul_dvd h).mpr (by
          rw [mul_comm]; exact (Nat.dvd_div_iff_mul_dvd hc).mp hk)⟩
    rw [he,← relative_exact c hh]
    refine sum_congr rfl fun k hk => ?_
    have h := (mem_filter.mp (show k ∈ q.divisors.filter (fun k => c ∣ q/k) by rwa [he] )).2
    rw [Nat.div_div_eq_div_mul q c k,mul_comm c k,← Nat.div_div_eq_div_mul,
      Nat.mul_div_cancel' h]
  · apply sum_eq_zero
    intro k hk
    have h := mem_filter.mp hk
    exact (hc (h.2.trans (Nat.div_dvd_of_dvd (Nat.dvd_of_mem_divisors h.1)))).elim

theorem full_mode (Q : ℝ) (c : ℕ) :
    modeCoeff Q (moduli Q) c =
      ∑ q ∈ band Q with c ∣ q, relative c (q/c) := by
  rw [modeCoeff,band_pairs,sum_filter]
  exact sum_congr rfl fun q hq => at_conductor (band_pos hq) _

theorem full_mode_le (hQ : 0 < Q) (hc : 0 < c) : |modeCoeff Q (moduli Q) c| ≤ 2 := by
  rw [full_mode]
  let S := (band Q).filter fun q => c ∣ q
  have hh : (S.card:ℝ) ≤ Q/c := multiples_bound hQ.le
    ((filter_subset _ _).trans (band_subset _)) (fun _ h => (mem_filter.mp h).2)
  calc
    _ ≤ ∑ _q ∈ S, 2*c/Q := by
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun q hq => (relative_le _ _).trans ?_)
      obtain ⟨hq,h⟩ := mem_filter.mp hq
      have hp := band_pos hq
      rw [Nat.cast_div_charZero h,one_div,inv_div,div_le_div_iff₀ (by positivity) hQ]
      nlinarith [(mem_band.mp hq).2]
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul]
      exact (mul_le_mul_of_nonneg_right hh (show 0 ≤ 2*c/Q by positivity)).trans_eq
        (by field_simp)

def firstK (K : ℕ) := Icc 1 K

def tailK (Q : ℝ) (K : ℕ) := moduli Q \ firstK K

theorem mem_tailK : k ∈ tailK Q K ↔ k ∈ moduli Q ∧ K < k := by
  rw [tailK,Finset.mem_sdiff,firstK,mem_Icc,mem_moduli]
  refine and_congr_right fun h => ?_
  omega

theorem split_K {A : Type*} [AddCommMonoid A] (hK : (K:ℝ) ≤ Q) (f : ℕ → A) :
    (∑ k ∈ moduli Q, f k) = (∑ k ∈ tailK Q K, f k) + ∑ k ∈ firstK K, f k := by
  apply (sum_sdiff _).symm
  intro k hk
  exact mem_moduli.mpr ⟨(mem_Icc.mp hk).1,(Nat.cast_le.mpr (mem_Icc.mp hk).2).trans hK⟩

theorem first_harmonic (hK : 0 < K) :
    ∑ k ∈ firstK K, 1/(k:ℝ) ≤ 1+Real.log K := by
  simpa only [firstK,moduli,Nat.floor_natCast] using
    harmonic_le (show (1:ℝ) ≤ K by exact_mod_cast hK)

theorem initial_mode_le (hQ : 0 < Q) (hK : 0 < K) (c : ℕ) :
    |modeCoeff Q (firstK K) c| ≤ Q/c * (1+Real.log K) := by
  refine (abs_sum_le_sum_abs _ _).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (first_harmonic hK) (by positivity : 0 ≤ Q/c))
  rw [mul_sum]
  refine sum_le_sum fun k _ => ?_
  rw [← sum_filter]
  let S := (active Q k).filter (fun d => c ∣ d)
  have he : (S.card:ℝ) ≤ Q/k/c := multiples_bound (by positivity)
    ((filter_subset _ _).trans (active_subset ..)) (fun _ h => (mem_filter.mp h).2)
  calc
    _ ≤ ∑ _d ∈ S, (1:ℝ) := by
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun d _ => ?_)
      rw [abs_mul,abs_of_nonneg (ratio_nn _)]
      exact (mul_le_mul (mu_le _) (ratio_le _) (ratio_nn _) zero_le_one).trans_eq (one_mul _)
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul,mul_one]
      exact he.trans_eq (by ring)

theorem tail_mode_le (hQ : 0 < Q) (hK : 0 < K) (hk : (K:ℝ) ≤ Q)
    (hc : 0 < c) (hu : (c:ℝ) ≤ Q) :
    |modeCoeff Q (tailK Q K) c| ≤ (3+Real.log K) * Q / c := by
  have he : modeCoeff Q (moduli Q) c =
      modeCoeff Q (tailK Q K) c + modeCoeff Q (firstK K) c := split_K hk _
  rw [eq_sub_of_add_eq he.symm]
  refine (abs_sub _ _).trans ((add_le_add (full_mode_le hQ hc)
    (initial_mode_le hQ hK c)).trans ?_)
  have h : 1 ≤ Q/c := (one_le_div (by positivity)).mpr hu
  rw [mul_div_assoc]
  linarith

theorem tail_mode_zero (hK : 0 < K) (hc : Q/K < (c:ℝ)) :
    modeCoeff Q (tailK Q K) c = 0 := by
  apply sum_eq_zero
  intro k hk
  apply sum_eq_zero
  intro d hd
  refine ite_eq_right fun h => ?_
  have hkd : (K:ℝ)*c ≤ (k:ℝ)*d :=
    mul_le_mul (Nat.cast_le.mpr (mem_tailK.mp hk).2.le)
      (Nat.cast_le.mpr (Nat.le_of_dvd (active_pos hd) h)) (by positivity) (by positivity)
  exact hc.not_ge ((le_div_iff₀' (by positivity)).mpr (hkd.trans (active_ub hd)))

end Sieve

end
end EHWindow
