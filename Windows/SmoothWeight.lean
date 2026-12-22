module

public import Windows.Tones
public import Windows.OmegaTail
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
variable {p : ℕ} {Z : ℝ}

/-! # Harmonic weights on smooth squarefree integers

We only need a constant in the logarithmic upper bound. An elementary
first logarithmic moment estimate avoids a prime product asymptotic.
-/

theorem prime_logs (hn : 0 < n) :
    ∑ p ∈ n.primeFactors, Real.log p ≤ Real.log n := by
  have hp (p) (hp : p ∈ n.primeFactors) : (0:ℝ) < p := by
    exact_mod_cast (Nat.prime_of_mem_primeFactors hp).pos
  rw [← Real.log_prod (fun p h => (hp p h).ne')]
  exact Real.log_le_log (prod_pos hp) (by rw [← Nat.cast_prod]; exact_mod_cast Nat.le_of_dvd hn (Nat.prod_primeFactors_dvd n))

theorem squarefree_logs (hn : Squarefree n) :
    Real.log n = ∑ p ∈ n.primeFactors, Real.log p := by
  have hp (p) (h : p ∈ n.primeFactors) : (p:ℝ) ≠ 0 := by
    exact_mod_cast (Nat.prime_of_mem_primeFactors h).ne_zero
  rw [← Real.log_prod hp,← Nat.cast_prod,Nat.prod_primeFactors_of_squarefree hn]

def primeSet (D : ℕ) := (Icc 1 D).filter Nat.Prime

@[simp] theorem mem_primeSet : p ∈ primeSet D ↔ p.Prime ∧ p ≤ D := by
  simp only [primeSet,mem_filter,mem_Icc]
  exact ⟨fun h => ⟨h.2,h.1.2⟩,fun h => ⟨⟨h.1.pos,h.2⟩,h.1⟩⟩

theorem primes_first (hD : 0 < D) :
    ∑ p ∈ primeSet D, Real.log p / p ≤ 2 * Real.log D := by
  have hp : (0:ℝ) < D := by positivity
  apply le_of_mul_le_mul_left _ hp
  rw [mul_sum]
  calc
    _ ≤ ∑ p ∈ primeSet D, 2 * ∑ i ∈ range D, if p ∣ i+1 then Real.log p else 0 := by
      refine sum_le_sum fun p h => ?_
      obtain ⟨h₁,h₂⟩ := mem_primeSet.mp h
      rw [← sum_filter,sum_const,nsmul_eq_mul,Nat.card_multiples]
      have h₃ : D ≤ 2*(D/p)*p := by
        have h₄ := Nat.lt_div_mul_add (a:=D) h₁.pos
        have h₅ := Nat.le_mul_of_pos_left p (Nat.div_pos h₂ h₁.pos)
        nlinarith
      have h₃' : (D:ℝ) ≤ 2*((D/p:ℕ):ℝ)*p := by exact_mod_cast h₃
      have hl := Real.log_nonneg (show (1:ℝ) ≤ p by exact_mod_cast h₁.pos)
      have pp : (0:ℝ) < p := by exact_mod_cast h₁.pos
      rw [← mul_div_assoc,div_le_iff₀ pp]
      linarith [mul_le_mul_of_nonneg_right h₃' hl]
    _ ≤ _ := by
      rw [← mul_sum,sum_comm]
      have he (i : ℕ) (hi : i ∈ range D) :
          ∑ p ∈ primeSet D, (if p ∣ i+1 then Real.log p else 0) ≤ Real.log D := by
        have he : (primeSet D).filter (fun p => p ∣ i+1) = (i+1).primeFactors := by
          ext p
          simp only [mem_filter,mem_primeSet,Nat.mem_primeFactors]
          exact ⟨fun h => ⟨h.1.1,h.2,Nat.succ_ne_zero _⟩,
            fun h => ⟨⟨h.1,(Nat.le_of_dvd (Nat.succ_pos i) h.2.1).trans
              (mem_range.mp hi)⟩,h.2.1⟩⟩
        rw [← sum_filter,he]
        exact (prime_logs (Nat.succ_pos _)).trans (Real.log_le_log (by positivity)
          (Nat.cast_le.mpr (mem_range.mp hi)))
      have ht := sum_le_sum he
      rw [sum_const,card_range,nsmul_eq_mul] at ht
      linarith

def smooth (D : ℕ) (Z : ℝ) :=
  (moduli Z).filter fun n => Squarefree n ∧ ∀ p ∈ n.primeFactors, p ≤ D

def rough (D : ℕ) (Z : ℝ) :=
  (moduli Z).filter fun n => Squarefree n ∧ ∀ p ∈ n.primeFactors, D < p

def harmon (s : Finset ℕ) := ∑ n ∈ s, 1/(n:ℝ)

theorem harmon_nn (s : Finset ℕ) : 0 ≤ harmon s := sum_nonneg fun _ _ => by positivity

theorem smooth_dvd {m : ℕ} (hm : m ∣ n) (hn : n ∈ smooth D Z) : m ∈ smooth D Z := by
  obtain ⟨hu,hf,hp⟩ := mem_filter.mp hn
  exact mem_filter.mpr ⟨divisor_mem hu hm,hf.squarefree_of_dvd hm,fun p h =>
    hp p (Nat.primeFactors_mono hm hf.ne_zero h)⟩

theorem smooth_log (hD : 0 < D) (Z : ℝ) :
    ∑ n ∈ smooth D Z, Real.log n / n ≤ 2*Real.log D * harmon (smooth D Z) := by
  let S := smooth D Z
  have he (n : ℕ) (hn : n ∈ S) :
      Real.log n / n = ∑ p ∈ primeSet D, if p ∣ n then Real.log p / n else 0 := by
    obtain ⟨_,hs,hp⟩ := mem_filter.mp hn
    have hh : (primeSet D).filter (fun p => p ∣ n) = n.primeFactors := by
      ext p
      simp only [mem_filter,mem_primeSet]
      exact ⟨fun h => Nat.mem_primeFactors.mpr ⟨h.1.1,h.2,hs.ne_zero⟩,
        fun h => ⟨⟨Nat.prime_of_mem_primeFactors h,hp _ h⟩,Nat.dvd_of_mem_primeFactors h⟩⟩
    rw [← sum_filter,hh,squarefree_logs hs,sum_div]
  rw [sum_congr rfl he,sum_comm]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (primes_first hD) (harmon_nn S))
  rw [sum_mul]
  refine sum_le_sum fun p hp => ?_
  have hpp := (mem_primeSet.mp hp).1.pos
  have hl := Real.log_nonneg (show (1:ℝ) ≤ p by exact_mod_cast hpp)
  rw [harmon,mul_sum,← sum_filter]
  refine sum_by_witness _ _ (fun m => p*m) _ _ (fun _ _ => by positivity) ?_
  intro n hn
  obtain ⟨hn,hpn⟩ := mem_filter.mp hn
  obtain ⟨m,rfl⟩ := hpn
  exact ⟨m,smooth_dvd (dvd_mul_left ..) hn,rfl,by rw [Nat.cast_mul]; exact le_of_eq (by ring)⟩

theorem smooth_sum (hD : 1 < D) (Z : ℝ) :
    harmon (smooth D Z) ≤ 2*(1+4*Real.log D) := by
  have hD' : 1 < (D:ℝ) := by exact_mod_cast hD
  have hlog := Real.log_pos hD'
  have hu := one_le_pow₀ (n:=4) hD'.le
  let S := smooth D Z
  let T := S ∩ moduli ((D:ℝ)^4)
  have ht : T ⊆ S := inter_subset_left
  have hsmall : harmon T ≤ 1 + 4*Real.log D := by
    apply (sum_le_sum_of_subset_of_nonneg (show T ⊆ moduli ((D:ℝ)^4) from inter_subset_right)
      (fun _ _ _ => by positivity)).trans
    simpa only [Real.log_pow,Nat.cast_ofNat] using harmonic_le hu
  have hbig : 4*Real.log D * harmon (S \ T) ≤ 2*Real.log D * harmon S := by
    refine le_trans ?_ (smooth_log (by omega) Z)
    rw [harmon,mul_sum]
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (show S \ T ⊆ S from sdiff_subset)
      (f:=fun n : ℕ => Real.log n / n) ?_)
    · refine sum_le_sum fun n hn => ?_
      obtain ⟨hns,hnt⟩ := Finset.mem_sdiff.mp hn
      have hp := (mem_moduli.mp (mem_filter.mp hns).1).1
      have h : (D:ℝ)^4 < n := lt_of_not_ge fun h =>
        hnt (mem_inter.mpr ⟨hns,mem_moduli.mpr ⟨hp,h⟩⟩)
      have ht' := Real.log_le_log (show (0:ℝ) < (D:ℝ)^4 by positivity) h.le
      rw [Real.log_pow,Nat.cast_ofNat] at ht'
      rw [mul_one_div]
      exact div_le_div_of_nonneg_right ht' (by positivity)
    · intro n hn _
      have h := (mem_moduli.mp (mem_filter.mp hn).1).1
      exact div_nonneg (Real.log_nonneg (by exact_mod_cast h)) (by positivity)
  have hsum : harmon (S \ T) + harmon T = harmon S := sum_sdiff ht
  have ht' : 2*harmon (S \ T) ≤ harmon S := by
    apply le_of_mul_le_mul_left _ (show 0 < 2*Real.log D by positivity)
    linarith
  change harmon S ≤ _
  linarith

end Sieve

end
end EHWindow
