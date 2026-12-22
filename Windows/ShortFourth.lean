module

public import Windows.PrimeProfiles
public import Windows.BandEnergy
public import PrimeVariance.Convolution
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

/-! # The short test has bounded normalized fourth moment -/

open PrimeVariance.Product

theorem fiber_two (hs : ∀ p ∈ S, Nat.Prime p) (hn : n ∈ support S S) :
    (PrimeVariance.Product.fiber S S n).card ≤ 2 := by
  obtain ⟨⟨p,q⟩,hpq,rfl⟩ := mem_image.mp hn
  obtain ⟨hp,hq⟩ := mem_product.mp hpq
  have he : PrimeVariance.Product.fiber S S (index (p,q)) ⊆ {(p,q),(q,p)} := by
    rintro ⟨u,v⟩ huv
    have hu := hs u (mem_product.mp (mem_filter.mp huv).1).1
    have hh : u*v = p*q := (mem_filter.mp huv).2
    have hd : u ∣ p*q := by rw [← hh]; exact dvd_mul_right ..
    rcases hu.dvd_mul.mp hd with h | h
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hu (hs p hp)).mp h
      rw [Nat.eq_of_mul_eq_mul_left hu.pos hh]
      exact mem_insert_self ..
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hu (hs q hq)).mp h
      rw [mul_comm p u] at hh
      rw [Nat.eq_of_mul_eq_mul_left hu.pos hh]
      simp
  exact (card_le_card he).trans card_le_two

theorem square_mass (hs : ∀ p ∈ S, Nat.Prime p) (f : ℕ → ℂ) :
    mass (support S S) (PrimeVariance.Product.coeff S S f f) ≤ 2*mass S f ^ 2 := by
  let w (p : ℕ × ℕ) := ‖f p.1*f p.2‖^2
  have hm : ∀ p ∈ S ×ˢ S, index p ∈ support S S := fun _ h => mem_image_of_mem _ h
  have he : ∑ k ∈ support S S, ∑ p ∈ PrimeVariance.Product.fiber S S k, w p = mass S f ^ 2 := by
    rw [show ∑ k ∈ support S S, ∑ p ∈ PrimeVariance.Product.fiber S S k, w p =
      ∑ p ∈ S ×ˢ S, w p from sum_fiberwise_of_maps_to hm w, sum_product,mass,sq,sum_mul_sum]
    simp only [w,norm_mul,mul_pow]
  rw [← he,mul_sum]
  refine sum_le_sum fun k hk => ?_
  exact (sq_norm_sum (PrimeVariance.Product.fiber S S k) (fun p => f p.1*f p.2)).trans
    (mul_le_mul_of_nonneg_right (by exact_mod_cast fiber_two hs hk)
      (sum_nonneg fun _ _ => sq_nonneg _))

def fourth (U : ℝ) (F : Family) := ∑ i ∈ points U, ‖valAt F i‖^4

theorem fourth_prime (hU : 1 ≤ U) (hs : ∀ p ∈ S, Nat.Prime p)
    (hu : ∀ p ∈ S, (p:ℝ) ≤ U) (f : ℕ → ℂ) :
    fourth U (poly S f) ≤ 64*U^2*mass S f^2 := by
  have h : PrimeVariance.Within S U := fun p hp => ⟨(hs _ hp).pos,hu _ hp⟩
  have hh : ∀ k ∈ support S S, (k:ℝ) ≤ U^2 :=
    fun k hk => (within_mul h h k hk).2.trans_eq (sq U).symm
  have he : fourth U (poly S f) = energy U (poly (support S S) (PrimeVariance.Product.coeff S S f f)) := by
    rw [← points_energy]
    refine sum_congr rfl fun i _ => ?_
    have he : valAt (poly S f) i * valAt (poly S f) i =
        valAt (poly (support S S) (PrimeVariance.Product.coeff S S f f)) i :=
      PrimeVariance.Product.eval S S f f (fun n : ℕ => i.2 n) (fun m n => by rw [Nat.cast_mul,map_mul])
    rw [← he,norm_mul]
    ring
  rw [he]
  refine (sieve_short hU hh _).trans ?_
  exact (mul_le_mul_of_nonneg_left (square_mass hs f) (by positivity)).trans_eq (by ring)

theorem short_fourth (hb : Admissible b) :
    ∀ᶠ L : ℕ in atTop, ∀ t : ℝ,
      fourth (Q b L) (shortTest b L t) ≤ 64*coefficientCost b^2 * Q b L^2 * width L^2 := by
  filter_upwards [brief_core b,envelope_sum hb,eventually_gt_atTop 0,
    (tends_Q hb).eventually (eventually_ge_atTop 1)] with L hs he hL hq t
  refine (fourth_prime hq (S:=brief b L) (fun _ hp => (mem_brief.mp hp).1)
    (fun _ hp => (mem_brief.mp hp).2.2.trans (short_le_Q hL b)) (gCoeff b L t)).trans ?_
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (mass_nn _ _)
    ((g_controlled hb L t).mass hb he hs) 2) (by positivity)).trans_eq (by ring)


end Mix

end
end EHWindow
