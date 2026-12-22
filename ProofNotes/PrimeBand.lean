module

public import Direct.PNT
public import Windows.RichModuli
public import Windows.Fibres
public import Windows.Distinct
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open Finset Filter
open scoped Real Classical ComplexConjugate Topology
noncomputable section
namespace EHWindow.Short
@[expose] public section

open MeasureTheory
open scoped ArithmeticFunction
open Sieve Mix

variable {b t a x : ℝ} {q L n r : ℕ} {S : Finset ℕ}
/-! # Prime conductors in the worked example at the end of §13

The exclusion on the number of prime factors of the totient leaves
asymptotically all the primes of the top conductor interval.
-/

def bandPrimes (x : ℝ) := (Sieve.band x).filter Nat.Prime

def sample (b : ℝ) (L : ℕ) := (upper b L).filter Nat.Prime

theorem theta_moduli (x : ℝ) :
    Chebyshev.theta x = ∑ n ∈ moduli x with n.Prime, Real.log n := by
  rw [Chebyshev.theta_eq_sum_Icc]
  congr 1

theorem band_weight (hx : 0 ≤ x) :
    (∑ p ∈ bandPrimes x, Real.log p) = Chebyshev.theta x - Chebyshev.theta (x/2) := by
  rw [theta_moduli,theta_moduli,bandPrimes,band_eq,sum_filter,sum_filter,sum_filter,
    eq_sub_iff_add_eq]
  exact sum_sdiff (moduli_mono (by linarith))

theorem theta_near (hb : Admissible b) :
    ∀ᶠ L : ℕ in atTop, ∀ x : ℝ, Q b L/2 ≤ x →
      |Chebyshev.theta x - x| ≤ x / L := by
  filter_upwards [Direct.prime_scale hb zero_le_one,
    Xpow_le_Q (by linarith : 1-b-0.00005 < 1-b),
    le_Xpow (by norm_num : (0:ℝ)<0.00005) 2 0] with L hp hq hx x h
  rw [Real.rpow_zero,mul_one] at hx
  have he : lo b L ≤ x := by
    refine le_trans ?_ h
    rw [le_div_iff₀' zero_lt_two]
    refine (mul_le_mul_of_nonneg_right hx (lo_pos b L).le).trans (le_trans ?_ hq)
    rw [lo,← Real.rpow_add (X_pos _)]
    apply Real.rpow_le_rpow_of_exponent_le (X_one _)
    linarith
  have hh := hp x he
  rw [prime_prefix,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,Real.rpow_one] at hh
  exact hh

theorem band_approx (hb : Admissible b) :
    ∀ᶠ L : ℕ in atTop, |(∑ q ∈ bandPrimes (Q b L), Real.log q) - Q b L/2| ≤ 2*Q b L/L := by
  filter_upwards [theta_near hb,eventually_gt_atTop 0] with L he hL
  have hp := Q_pos b L
  have hh := abs_le.mp (he (Q b L) (by linarith))
  have hl := abs_le.mp (he (Q b L/2) le_rfl)
  rw [band_weight hp.le]
  have hx : 0 < (L:ℝ) := by positivity
  have hq : 0 ≤ Q b L/L := by positivity
  rw [div_right_comm] at hl
  rw [mul_div_assoc]
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem band_log (hb : Admissible b) :
    ∀ᶠ L : ℕ in atTop, ∀ q ∈ bandPrimes (Q b L), (L:ℝ)/2 ≤ Real.log q ∧
      Real.log q ≤ Real.log (Q b L) ∧ Real.log (Q b L) ≤ Real.log q + 1 := by
  filter_upwards [log_Q_lower hb,eventually_real 5] with L hl hL q h
  obtain ⟨⟨hp,hq⟩,ht⟩ := Sieve.mem_band.mp (mem_filter.mp h).1
  have hh : (0:ℝ) < q := by positivity
  have hd := Real.log_le_log (Q_pos b L) (show Q b L ≤ 2*q by linarith)
  rw [Real.log_mul zero_lt_two.ne' hh.ne'] at hd
  have h2 := Real.log_le_sub_one_of_pos (zero_lt_two' ℝ)
  exact ⟨by linarith,Real.log_le_log hh hq,by linarith⟩

theorem band_count (hb : Admissible b) :
    ∀ᶠ L : ℕ in atTop, ((bandPrimes (Q b L)).card:ℝ) ≤ 2*Q b L/L := by
  filter_upwards [band_log hb,band_approx hb,eventually_real 4] with L hl he hL
  have h := le_trans (sum_le_sum (s:=bandPrimes (Q b L)) (fun q hq => (hl q hq).1))
    (sub_le_iff_le_add.mp (le_of_abs_le he))
  rw [sum_const,nsmul_eq_mul] at h
  have hp := Q_pos b L
  have hx : 0 < (L:ℝ) := by linarith
  have hh : 2*Q b L/L ≤ Q b L/2 := by
    rw [div_le_iff₀ hx]
    nlinarith
  rw [le_div_iff₀ hx]
  linarith

theorem count_weight_error (hb : Admissible b) :
    ∀ᶠ L : ℕ in atTop, |((bandPrimes (Q b L)).card:ℝ)*Real.log (Q b L)-Q b L/2| ≤
      4*Q b L/L := by
  filter_upwards [band_log hb,band_count hb,band_approx hb] with L hl hc he
  have h₁ := sum_le_sum (s:=bandPrimes (Q b L)) (fun q hq => (hl q hq).2.1)
  have h₂ := sum_le_sum (s:=bandPrimes (Q b L)) (fun q hq => (hl q hq).2.2)
  rw [sum_const,nsmul_eq_mul] at h₁
  rw [sum_const,nsmul_eq_mul,sum_add_distrib,sum_const,nsmul_eq_mul,mul_one] at h₂
  rw [mul_div_assoc] at hc he ⊢
  have hh := abs_le.mp he
  exact abs_le.mpr ⟨by linarith [abs_nonneg _ |>.trans he],by linarith⟩

theorem sample_sub (b : ℝ) (L : ℕ) :
    sample b L ⊆ bandPrimes (Q b L) := by
  intro q hq
  obtain ⟨hu,hp⟩ := mem_filter.mp hq
  exact mem_filter.mpr ⟨(mem_inter.mp hu).1,hp⟩

theorem excluded_primes (hb : Admissible b) (A : ℝ) :
    ∀ᶠ L : ℕ in atTop, ((bandPrimes (Q b L) \ sample b L).card:ℝ) ≤
      (L:ℝ)^(-A) * Q b L := by
  filter_upwards [exceptional_sum A,low_below hb] with L he hl
  let S := bandPrimes (Q b L) \ sample b L
  have h : S ⊆ exceptional L := by
    intro q hq
    obtain ⟨hh,hu⟩ := Finset.mem_sdiff.mp hq
    obtain ⟨ha,hp⟩ := mem_filter.mp hh
    have hs := band_subset _ ha
    exact mem_filter.mpr ⟨moduli_mono (Q_le_X hb L) hs,fun hr =>
      hu (mem_filter.mpr ⟨mem_inter.mpr ⟨ha,
        mem_filter.mpr ⟨hs,hl.trans_lt (Sieve.mem_band.mp ha).2,hr⟩⟩,hp⟩)⟩
  have hh := (sum_le_sum_of_subset_of_nonneg h (f:=fun q : ℕ => 1/(q:ℝ))
    (fun q _ _ => div_nonneg zero_le_one (Nat.cast_nonneg q))).trans he
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hh (Q_pos b L).le)
  rw [sum_mul]
  change (S.card:ℝ) ≤ _
  rw [show (S.card:ℝ) = ∑ _ ∈ S, (1:ℝ) by simp]
  refine sum_le_sum fun q hq => ?_
  have hu := (Sieve.mem_band.mp (mem_filter.mp (Finset.mem_sdiff.mp hq).1).1).1
  have hq' := hu.1
  rw [one_div,inv_mul_eq_div,one_le_div (by positivity)]
  exact hu.2

/-- Explicit relative scale for the count of eligible prime moduli. -/
theorem sample_error (hb : Admissible b) :
    ∀ᶠ L : ℕ in atTop, |((sample b L).card:ℝ)*Real.log (Q b L)-Q b L/2| ≤
      5*Q b L/L := by
  filter_upwards [excluded_primes hb 2,count_weight_error hb,log_Q_lower hb,
    eventually_gt_atTop 0] with L he hc hl hL
  let S := bandPrimes (Q b L) \ sample b L
  have hp := Q_pos b L
  have hu : Real.log (Q b L) ≤ L := (Real.log_le_log hp (Q_le_X hb L)).trans_eq (log_X L)
  have heq : (S.card:ℝ) + (sample b L).card = (bandPrimes (Q b L)).card := by
    exact_mod_cast card_sdiff_add_card_eq_card (sample_sub b L)
  have h₁ : 0 ≤ (S.card:ℝ) * Real.log (Q b L) :=
    mul_nonneg (by positivity) ((by positivity : (0:ℝ) ≤ 0.74*L).trans hl)
  have h₂ : (S.card:ℝ)*Real.log (Q b L) ≤ Q b L/L := by
    refine le_trans (mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg _))
      ((mul_le_mul_of_nonneg_right he (Nat.cast_nonneg _)).trans_eq ?_)
    rw [Real.rpow_neg (Nat.cast_nonneg _),Real.rpow_two]
    field_simp
  rw [← heq,add_mul,mul_div_assoc] at hc
  rw [mul_div_assoc]
  have hh := abs_le.mp hc
  exact abs_le.mpr ⟨by linarith,by linarith⟩

/-- The factor 1/2 is the relative length of the conductor band. -/
theorem sample_limit (hb : Admissible b) :
    Tendsto (fun L : ℕ => ((sample b L).card:ℝ)*Real.log (Q b L)/Q b L)
      atTop (𝓝 (1/2)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
    ?_ (tendsto_natCast_atTop_atTop.const_div_atTop (5:ℝ))
  filter_upwards [sample_error hb] with L h
  have hp := Q_pos b L
  rw [Real.norm_eq_abs,div_sub' hp.ne',abs_div,abs_of_pos hp,div_le_iff₀ hp]
  rw [show Q b L*(1/2)=Q b L/2 by ring, show 5/(L:ℝ)*Q b L=5*Q b L/L by ring]
  exact h

/-- The example is nonempty at every sufficiently large scale. -/
theorem prime_witness (hb : Admissible b) {α θ : ℝ} (hα : 0 < α) (hθ : α < θ)
    (ht : θ < 1) (hr : 0 < r) :
    ∀ᶠ L : ℕ in atTop, ∃ q ∈ retained b L, Q b L/2 < (q:ℝ) ∧ q.Prime ∧
      ∃ x ∈ kept r q (coeffBox α L) (cutoffC θ L q), Function.Injective x ∧
        ∀ i, Real.exp ((L:ℝ)^α) < (orderOf (x i):ℝ) := by
  filter_upwards [(sample_limit hb).eventually (lt_mem_nhds (by norm_num : (0:ℝ) < 1/2)),
    retained_prime_count hb hα hθ hr,tuples_distinct hb α ht r] with L hL hq hd
  have hs : (sample b L).Nonempty := by
    by_contra h
    simp [not_nonempty_iff_eq_empty.mp h] at hL
  obtain ⟨q,h⟩ := hs
  obtain ⟨hu,hp⟩ := mem_filter.mp h
  obtain ⟨h₁,h₂⟩ := mem_inter.mp hu
  have h₀ := hp.pos
  have he := (hq q h₂ hp).1
  have hx : 0 < ((kept r q (coeffBox α L) (cutoffC θ L q)).card:ℝ) :=
    lt_of_lt_of_le (by positivity) he
  obtain ⟨x,hx⟩ := Finset.card_pos.mp (Nat.cast_pos.mp hx)
  exact ⟨q,h₂,(Sieve.mem_band.mp h₁).2,hp,x,hx,hd q (band_subset _ h₁) x hx⟩

end
end EHWindow.Short
