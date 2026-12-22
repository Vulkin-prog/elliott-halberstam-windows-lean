module

public import Windows.PrimeKernel
public import Windows.Induction
public import PrimeVariance.Conductors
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

/-! # Exact primitive character orthogonality -/

theorem primSum_moebius (hq : 0 < q) (h : cop m n q) :
    PrimeVariance.primSum q m n =
      ((∑ k ∈ q.divisors, divTerm k (q/k) m n : ℝ):ℂ) := by
  let F := fun d : ℕ => PrimeVariance.primSum d m n
  let G := fun u : ℕ => ∑ d ∈ u.divisors, F d
  have he := (ArithmeticFunction.sum_eq_iff_sum_mul_moebius_eq (f:=F) (g:=G)).mp
    (fun _ _ => rfl) q hq
  change F q = _
  rw [← he,Nat.sum_divisorsAntidiagonal
    (fun k d => (ArithmeticFunction.moebius k : ℂ)*G d),Complex.ofReal_sum]
  refine sum_congr rfl fun k hk => ?_
  have hd := Nat.div_dvd_of_dvd (Nat.dvd_of_mem_divisors hk)
  let : NeZero (q/k) := ⟨(Nat.pos_of_dvd_of_pos hd hq).ne'⟩
  have hm : (q/k).Coprime (m:ℤ).natAbs := by
    simpa using (Nat.Coprime.of_dvd_right hd h.1).symm
  have hn : (q/k).Coprime (n:ℤ).natAbs := by
    simpa using (Nat.Coprime.of_dvd_right hd h.2).symm
  unfold G F
  rw [PrimeVariance.sum_primSum hm hn,divTerm,delta]
  split <;> simp [mu,φ]

theorem primSum_eq (hq : 0 < q) (m n : ℕ) :
    ∑ χ ∈ prim q, χ (m:ZMod q) * conj (χ n) =
      ((if cop m n q then ∑ k ∈ q.divisors, divTerm k (q/k) m n else 0 : ℝ):ℂ) := by
  split
  · next h =>
      rw [← primSum_moebius hq h]
      simp only [PrimeVariance.primSum,PrimeVariance.gram,Int.cast_natCast,prim,
        PrimeVariance.primitive,mul_comm]
  · next h =>
      rw [Complex.ofReal_zero]
      refine sum_eq_zero fun χ _ => ?_
      by_cases hm : m.Coprime q
      · have hn := fun hn => h ⟨hm,hn⟩
        rw [χ.map_nonunit (mt (ZMod.isUnit_iff_coprime n q).mp hn),map_zero,mul_zero]
      rw [χ.map_nonunit (mt (ZMod.isUnit_iff_coprime m q).mp hm),zero_mul]

theorem orthogonal_band (Q : ℝ) (m n : ℕ) :
    (∑ q ∈ band Q, ∑ χ ∈ prim q, χ (m:ZMod q)*conj (χ n)) = (exactK Q m n : ℂ) := by
  rw [exactK_divisors,Complex.ofReal_sum]
  exact sum_congr rfl fun _ hq => primSum_eq (band_pos hq) _ _

def count (Q : ℝ) (p : ℕ) : ℝ :=
  ∑ q ∈ band Q with ¬p ∣ q, ((prim q).card : ℝ)

theorem prim_count (hq : 0 < q) :
    ((prim q).card : ℝ) = ∑ k ∈ q.divisors, mu k * φ (q/k) := by
  let F := fun d => ((prim d).card:ℝ)
  have he (d : ℕ) (hd : 0 < d) : ∑ r ∈ d.divisors, F r = φ d := by
    let : NeZero d := ⟨hd.ne'⟩
    exact conductor_count
  rw [← Nat.sum_divisorsAntidiagonal (fun k d => mu k * φ d)]
  exact (ArithmeticFunction.sum_eq_iff_sum_mul_moebius_eq.mp he q hq).symm

theorem exactK_diagonal (hm : m.Prime) (Q : ℝ) :
    exactK Q m m = count Q m := by
  rw [exactK_divisors,count,sum_filter]
  exact sum_congr rfl fun q hq => by
    simp [divTerm,prim_count (band_pos hq),cop,hm.coprime_iff_not_dvd]


end Sieve

end
end EHWindow
