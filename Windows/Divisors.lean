module

public import Windows.Moduli
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open Finset Filter
open scoped Real Classical ComplexConjugate Topology
noncomputable section
namespace EHWindow
@[expose] public section

/-! # Divisor moments

The recursion uses τ(jk) ≤ τ(j)τ(k) on each factorization of n. A
single application of it squares the previous harmonic bound. -/

variable {q d e : ℕ} {U V : ℝ} {S : Finset ℕ}

def τ (q : ℕ) : ℝ := q.divisors.card

theorem τ_nn (q : ℕ) : 0 ≤ τ q := Nat.cast_nonneg _

theorem τ_one_le (hq : 0 < q) : 1 ≤ τ q := by
  have hc : 0 < q.divisors.card :=
    card_pos.mpr ⟨q,Nat.mem_divisors.mpr ⟨dvd_refl q,hq.ne'⟩⟩
  unfold τ
  exact_mod_cast (show 1 ≤ q.divisors.card from hc)

theorem τ_mul_le (m n : ℕ) : τ (m*n) ≤ τ m * τ n := by
  let f : ℕ × ℕ → ℕ := fun p => p.1*p.2
  have hs : (m*n).divisors ⊆ (m.divisors ×ˢ n.divisors).image f := by
    intro k hk
    obtain ⟨hd,hne⟩ := Nat.mem_divisors.mp hk
    obtain ⟨a,b,ha,hb,rfl⟩ := Nat.dvd_mul.mp hd
    exact mem_image.mpr ⟨(a,b),mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨ha,left_ne_zero_of_mul hne⟩,
      Nat.mem_divisors.mpr ⟨hb,right_ne_zero_of_mul hne⟩⟩,rfl⟩
  have hc := (card_le_card hs).trans card_image_le
  rw [card_product] at hc
  unfold τ
  exact_mod_cast hc

theorem φ_ratio (hq : 0 < q) : (q:ℝ) / φ q ≤ τ q := by
  have : NeZero q := ⟨hq.ne'⟩
  rw [div_le_iff₀ φ_pos]
  have h : q ≤ q.divisors.card * q.totient := by
    calc q = ∑ n ∈ q.divisors, n.totient := (Nat.sum_totient _).symm
      _ ≤ ∑ _n ∈ q.divisors, q.totient := sum_le_sum fun n hn =>
        Nat.le_of_dvd (Nat.totient_pos.mpr hq)
          (Nat.totient_dvd_of_dvd (Nat.dvd_of_mem_divisors hn))
      _ = _ := by simp
  unfold φ τ
  exact_mod_cast h

theorem divisor_mem_moduli (hq : q ∈ moduli U) (hd : d ∈ q.divisors) : d ∈ moduli U :=
  mem_moduli.mpr ⟨Nat.pos_of_mem_divisors hd,
    (Nat.cast_le.mpr (Nat.divisor_le hd)).trans (mem_moduli.mp hq).2⟩

theorem divisor_mem (hq : q ∈ moduli U) (hd : d ∣ q) : d ∈ moduli U :=
  divisor_mem_moduli hq (Nat.mem_divisors.mpr ⟨hd,(mem_moduli.mp hq).1.ne'⟩)

/-- An exact rearrangement of the hyperbola. -/
theorem sum_hyperbola {M : Type*} [AddCommMonoid M] (hS : S ⊆ moduli U)
    (f : ℕ → ℕ → M) :
    (∑ q ∈ S, ∑ d ∈ q.divisors, f d (q/d)) =
      ∑ p ∈ (moduli U ×ˢ moduli U) with p.1*p.2 ∈ S, f p.1 p.2 := by
  let F : ℕ × ℕ → ℕ := fun p => p.1*p.2
  let A := (moduli U ×ˢ moduli U).filter fun p => F p ∈ S
  have h : ∀ p ∈ A, F p ∈ S := fun p hp => (mem_filter.mp hp).2
  rw [← sum_fiberwise_of_maps_to h (fun p => f p.1 p.2)]
  refine sum_congr rfl fun q hq => ?_
  rw [← Nat.sum_divisorsAntidiagonal f]
  refine sum_congr ?_ fun _ _ => rfl
  ext p
  rw [Nat.mem_divisorsAntidiagonal,mem_filter]
  constructor
  · rintro ⟨he,_⟩
    have hu := hS hq
    have hp := divisor_mem hu (show p.1 ∣ q by rw [← he]; exact dvd_mul_right ..)
    have hp' := divisor_mem hu (show p.2 ∣ q by rw [← he]; exact dvd_mul_left ..)
    exact ⟨mem_filter.mpr ⟨mem_product.mpr ⟨hp,hp'⟩,show p.1*p.2 ∈ S from he.symm ▸ hq⟩,he⟩
  · exact fun h => ⟨h.2,(mem_moduli.mp (hS hq)).1.ne'⟩

theorem sum_convolution_le (hS : S ⊆ moduli U) (f g : ℕ → ℝ)
    (hf : ∀ n ∈ moduli U, 0 ≤ f n) (hg : ∀ n ∈ moduli U, 0 ≤ g n) :
    (∑ q ∈ S, ∑ d ∈ q.divisors, f d * g (q/d)) ≤
      (∑ d ∈ moduli U, f d) * ∑ e ∈ moduli U, g e := by
  rw [sum_hyperbola hS (fun d e => f d * g e)]
  refine (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) ?_).trans_eq ?_
  · intro p hp _
    exact mul_nonneg (hf _ (mem_product.mp hp).1) (hg _ (mem_product.mp hp).2)
  · rw [sum_product,sum_mul]
    simp only [mul_sum]

theorem harmonic_le (hU : 1 ≤ U) : ∑ q ∈ moduli U, 1/(q:ℝ) ≤ 1 + Real.log U := by
  simpa only [harmonic_eq_sum_Icc,Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast,one_div,moduli]
    using harmonic_floor_le_one_add_log U hU

theorem harmonic_τ (hU : 1 ≤ U) (k : ℕ) :
    ∑ q ∈ moduli U, τ q ^ k / (q:ℝ) ≤ (1 + Real.log U) ^ (2^k : ℕ) := by
  induction k with
  | zero => simpa using harmonic_le hU
  | succ k ih =>
    let f := fun n : ℕ => τ n ^ k / (n:ℝ)
    have hf (n : ℕ) (_hn : n ∈ moduli U) : 0 ≤ f n :=
      div_nonneg (pow_nonneg (τ_nn _) _) (by positivity)
    rw [pow_succ 2, pow_mul,sq]
    refine le_trans (b := ∑ q ∈ moduli U, ∑ d ∈ q.divisors, f d * f (q/d)) ?_
      ((sum_convolution_le (U := U) (Subset.refl _) f f hf hf).trans
      (mul_self_le_mul_self (sum_nonneg hf) ih))
    refine sum_le_sum fun n hn => ?_
    have he : τ n ^ (k+1) / (n:ℝ) = ∑ _d ∈ n.divisors, τ n ^ k / (n:ℝ) := by
      rw [sum_const,nsmul_eq_mul,pow_succ]
      change _ = τ n * _
      ring
    rw [he]
    refine sum_le_sum fun d hd => ?_
    have hdn := Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd)
    have hτ : τ n ≤ τ d * τ (n/d) := by
      simpa only [hdn] using τ_mul_le d (n/d)
    unfold f
    rw [div_mul_div_comm,← mul_pow,← Nat.cast_mul,hdn]
    exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (τ_nn _) hτ _) (by positivity)

theorem φ_τ_moment (hU : 1 ≤ U) (hs : S ⊆ moduli U) (k : ℕ) :
    ∑ q ∈ S, τ q ^ k / φ q ≤ (1 + Real.log U) ^ (2^(k+1) : ℕ) := by
  refine le_trans ?_ (harmonic_τ hU (k+1))
  refine (sum_le_sum (s := S) ?_).trans
    (sum_le_sum_of_subset_of_nonneg hs (fun q _ _ => div_nonneg (pow_nonneg (τ_nn _) _) (by positivity)))
  intro q hq
  have hp := (mem_moduli.mp (hs hq)).1
  have hp' : 0 < (q:ℝ) := by exact_mod_cast hp
  have := mul_le_mul_of_nonneg_left (φ_ratio hp) (pow_nonneg (τ_nn q) k)
  rw [pow_succ,le_div_iff₀ hp']
  convert this using 1
  ring

theorem φ_sum_le (hU : 1 ≤ U) (hs : S ⊆ moduli U) :
    ∑ q ∈ S, 1 / φ q ≤ (1 + Real.log U)^2 := by
  simpa using φ_τ_moment hU hs 0

end
end EHWindow
