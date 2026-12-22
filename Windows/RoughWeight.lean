module

public import Windows.SmoothWeight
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

open PrimeVariance (phase phase_add phase_norm phase_sub phase_neg phase_eq_one phase_sum)

namespace Sieve

variable {c d k n m H D N M : ℕ} {x y : ℚ} {B Q : ℝ}
variable {p : ℕ} {Z : ℝ}

/-! # The supply of rough squarefree denominators -/

def sqfree (Z : ℝ) := (moduli Z).filter Squarefree
def ztwo := ∑' n : ℕ, 1/(n:ℝ)^2

theorem ztwo_nn : 0 ≤ ztwo := tsum_nonneg fun _ => by positivity

theorem harmon_lower (hZ : 0 ≤ Z) : Real.log Z ≤ harmon (moduli Z) := by
  simpa only [harmonic_eq_sum_Icc,Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast,one_div,
    moduli,harmon] using log_le_harmonic_floor Z hZ

theorem sqfree_harmonic (Z : ℝ) : harmon (moduli Z) ≤ ztwo * harmon (sqfree Z) := by
  have he : ∑ d ∈ moduli Z, 1/(d:ℝ)^2 ≤ ztwo :=
    Summable.sum_le_tsum _ (fun _ _ => by positivity)
      (Real.summable_one_div_nat_pow.mpr (by decide))
  refine le_trans ?_ (mul_le_mul_of_nonneg_right he (harmon_nn _))
  rw [harmon,harmon,sum_mul_sum,← sum_product']
  refine sum_by_witness _ _ (fun z => z.1^2 * z.2) _ _ (fun _ _ => by positivity) ?_
  intro n hn
  obtain ⟨d,m,rfl,hm⟩ := exists_sq_mul_squarefree n
  exact ⟨(d,m),mem_product.mpr ⟨divisor_mem hn (dvd_mul_of_dvd_left (dvd_pow_self _ (by decide)) _),
    mem_filter.mpr ⟨divisor_mem hn (dvd_mul_left ..),hm⟩⟩,rfl,
    by simp [Nat.cast_mul,mul_comm]⟩

theorem split_sqfree (D : ℕ) {n : ℕ} (hn : n ∈ sqfree Z) :
    ∃ d ∈ smooth D Z, ∃ r ∈ rough D Z, d*r=n := by
  obtain ⟨hu,hs⟩ := mem_filter.mp hn
  let T := n.primeFactors.filter (fun p => p ≤ D)
  let U := n.primeFactors.filter (fun p => ¬p ≤ D)
  let d := ∏ p ∈ T, p
  let r := ∏ p ∈ U, p
  have he : d*r=n := (prod_filter_mul_prod_filter_not n.primeFactors (fun p => p ≤ D)
    id).trans (Nat.prod_primeFactors_of_squarefree hs)
  have hd : d ∣ n := he ▸ dvd_mul_right ..
  have hr : r ∣ n := he ▸ dvd_mul_left ..
  have h₁ : d.primeFactors = T := Nat.primeFactors_prod fun _ h =>
    Nat.prime_of_mem_primeFactors (mem_filter.mp h).1
  have h₂ : r.primeFactors = U := Nat.primeFactors_prod fun _ h =>
    Nat.prime_of_mem_primeFactors (mem_filter.mp h).1
  refine ⟨d,mem_filter.mpr ⟨divisor_mem hu hd,hs.squarefree_of_dvd hd,?_⟩,r,
    mem_filter.mpr ⟨divisor_mem hu hr,hs.squarefree_of_dvd hr,?_⟩,he⟩
  · rw [h₁]
    exact fun _ h => (mem_filter.mp h).2
  · rw [h₂]
    exact fun _ h => lt_of_not_ge (mem_filter.mp h).2

theorem rough_weight (hD : 1 < D) (hZ : 0 ≤ Z) :
    Real.log Z ≤ ztwo * (2*(1+4*Real.log D)) * harmon (rough D Z) := by
  refine (harmon_lower hZ).trans ((sqfree_harmonic Z).trans ?_)
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ ztwo_nn
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (smooth_sum hD Z) (harmon_nn _))
  unfold harmon
  rw [sum_mul_sum,← sum_product']
  refine sum_by_witness _ _ (fun z => z.1*z.2) _ _ (fun _ _ => by positivity) ?_
  intro n hn
  obtain ⟨d,hd,r,hr,rfl⟩ := split_sqfree D hn
  exact ⟨(d,r),mem_product.mpr ⟨hd,hr⟩,rfl,by simp [Nat.cast_mul,mul_comm]⟩

theorem coprime_rough (hd : 0 < d) (hd' : d ≤ D) (hn : n ∈ rough D Z) : d.Coprime n := by
  refine Nat.coprime_of_dvd fun p hp hpd hpn => ?_
  have h := mem_filter.mp hn
  exact (h.2.2 p (Nat.mem_primeFactors.mpr ⟨hp,hpn,h.2.1.ne_zero⟩)).not_ge
    ((Nat.le_of_dvd hd hpd).trans hd')

end Sieve

end
end EHWindow
