module

public import Windows.QuadCount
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

/-! # The diagonal in §10 -/

def density : ℝ := 3/(8*ztwo^2)

theorem density_pos : 0 < density := by
  have := ztwo_pos
  unfold density
  positivity

theorem density_le : density ≤ 1 := by
  unfold density
  exact div_le_one_of_le₀ (by nlinarith [ztwo_ge]) (by positivity)

theorem totient_model : QuadModel φ (1/2/ztwo) 1 3 := by
  simpa only [show (1+2:ℝ) = 3 by norm_num] using
    model_step (fun _ hd => totient_expand hd) id_model (by norm_num) (by norm_num)

theorem primitive_model : QuadModel (fun q => (prim q).card) (1/2/ztwo/ztwo) 2 5 := by
  have hz := ztwo_pos
  have hh : |1/2/ztwo| ≤ 1 := by
    rw [abs_of_nonneg (by positivity),div_le_iff₀ hz]
    linarith [ztwo_ge]
  simpa only [show (3+2:ℝ) = 5 by norm_num] using
    model_step (fun _ hd => prim_count hd) totient_model hh (by norm_num)

def pop (Q : ℝ) : ℝ := ∑ q ∈ band Q, ((prim q).card:ℝ)

theorem card_bound (hq : q ∈ band Q) : ((prim q).card:ℝ) ≤ Q := by
  let : NeZero q := ⟨(band_pos hq).ne'⟩
  exact (Nat.cast_le.mpr card_prim_le).trans ((φ_le q).trans (mem_band.mp hq).1.2)

theorem pop_upper (hq : 0 ≤ Q) : pop Q ≤ Q^2 := by
  apply (sum_le_sum (fun q hh => card_bound (Q:=Q) (q:=q) hh)).trans
  rw [sum_const,nsmul_eq_mul,sq]
  exact mul_le_mul_of_nonneg_right (moduli_size hq (band_subset Q)) hq

theorem band_eq (Q : ℝ) : band Q = moduli Q \ moduli (Q/2) := by
  ext q
  rw [mem_band,Finset.mem_sdiff,mem_moduli,mem_moduli]
  constructor
  · exact fun h => ⟨h.1,fun h' => h.2.not_ge h'.2⟩
  exact fun h => ⟨h.1,lt_of_not_ge (fun hh => h.2 ⟨h.1.1,hh⟩)⟩

theorem pop_model (hq : 2 ≤ Q) : |pop Q - density*Q^2| ≤ 10*Q*(1+Real.log Q)^2 := by
  have hp : 0 < Q := by linarith
  have hh : 1 ≤ Q/2 := by linarith
  have hs : moduli (Q/2) ⊆ moduli Q := moduli_mono (by linarith)
  have he : density*Q^2 = (1/2/ztwo/ztwo)*Q^2 - (1/2/ztwo/ztwo)*(Q/2)^2 :=
    by unfold density; ring
  rw [pop,band_eq,sum_sdiff_eq_sub hs,he,sub_sub_sub_comm]
  refine (abs_sub ..).trans ((add_le_add (primitive_model Q (by linarith))
    (primitive_model (Q/2) hh)).trans ?_)
  have hl := Real.log_nonneg hh
  have hu := Real.log_le_log (by positivity : 0 < Q/2) (show Q/2 ≤ Q by linarith)
  have h₀ : 5*(Q/2)*(1+Real.log (Q/2))^2 ≤ 5*Q*(1+Real.log Q)^2 := by
    gcongr
    linarith
  linarith

theorem count_upper (hq : 0 ≤ Q) (p : ℕ) : count Q p ≤ Q^2 :=
  (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => by positivity)).trans
    (pop_upper hq)

theorem omit_prime (hq : 0 ≤ Q) (p : ℕ) : |count Q p - pop Q| ≤ Q^2/p := by
  have hh : pop Q = count Q p +
      ∑ q ∈ band Q with p ∣ q, ((prim q).card:ℝ) := by
    rw [pop,count,add_comm,sum_filter_add_sum_filter_not]
  rw [hh,sub_add_cancel_left,abs_neg,abs_of_nonneg (sum_nonneg (fun _ _ => by positivity))]
  have he := multiples_bound (c:=p) hq
    ((filter_subset (p ∣ ·) (band Q)).trans (band_subset Q)) (fun _ h => (mem_filter.mp h).2)
  exact (sum_le_sum (fun q h => card_bound (mem_filter.mp h).1)).trans
    (by rw [sum_const,nsmul_eq_mul]; exact (mul_le_mul_of_nonneg_right he hq).trans_eq (by ring))

theorem diagonal_asymptotic (hq : 2 ≤ Q) (p : ℕ) :
    |count Q p / Q^2 - density| ≤ 1/p + 10*(1+Real.log Q)^2/Q := by
  have hp : 0 < Q := by linarith
  have he := (abs_sub_le (count Q p) (pop Q) (density*Q^2)).trans
    (add_le_add (omit_prime hp.le p) (pop_model hq))
  rw [div_sub' (show Q^2≠0 by positivity),abs_div,abs_of_nonneg (sq_nonneg Q),div_le_iff₀ (by positivity)]
  rw [mul_comm (Q^2) density]
  exact he.trans_eq (by field_simp)


end Sieve

end
end EHWindow
