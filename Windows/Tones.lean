module

public import Windows.Fractions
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

/-! # Congruence kernels and Ramanujan sums -/

def delta (m n : ℕ) := ((m:ℤ)-n).natAbs

@[simp] theorem delta_self (m : ℕ) : delta m m = 0 := by simp [delta]
theorem delta_comm (m n : ℕ) : delta m n = delta n m := by unfold delta; omega
@[simp] theorem delta_zero (m : ℕ) : delta m 0 = m := by simp [delta]
@[simp] theorem delta_eq : delta m n = 0 ↔ m = n := by unfold delta; omega
theorem delta_pos (hne : m ≠ n) : 0 < delta m n := Nat.pos_of_ne_zero (delta_eq.not.mpr hne)
theorem delta_le (hm : m ≤ M) (hn : n ≤ M) : delta m n ≤ M := by unfold delta; omega

theorem dvd_delta : d ∣ delta m n ↔ n ≡ m [MOD d] := by
  rw [Nat.modEq_iff_dvd,Int.natCast_dvd]; rfl

def tone (x : ℚ) (m : ℕ) := phase (m * (x:ℝ))
@[simp] theorem tone_abs (x : ℚ) (m : ℕ) : ‖tone x m‖ = 1 := phase_norm _
@[simp] theorem tone_zero (x : ℚ) : tone x 0 = 1 := by simp [tone]
theorem tone_add (x y : ℚ) (m : ℕ) : tone (x+y) m = tone x m*tone y m := by
  rw [tone,tone,tone,Rat.cast_add,mul_add,phase_add]
theorem tone_sub (x y : ℚ) (m : ℕ) : tone (x-y) m = tone x m*conj (tone y m) := by
  rw [tone,tone,tone,Rat.cast_sub,mul_sub,phase_sub]
theorem tone_shift (x : ℚ) (m n : ℕ) : tone x (m+n) = tone x m*tone x n := by
  rw [tone,tone,tone,Nat.cast_add,add_mul,phase_add]

theorem mesh_orthogonal (hd : 0 < d) (m n : ℕ) :
    ∑ x ∈ mesh d, tone x m * conj (tone x n) = if d ∣ delta m n then (d:ℂ) else 0 := by
  let u := ((m:ℝ)-n)/d
  have hd' : 0 < (d:ℝ) := by positivity
  have h : phase u = 1 ↔ d ∣ delta m n := by
    rw [phase_eq_one,dvd_delta,Nat.modEq_iff_dvd]
    constructor
    · rintro ⟨z,hz⟩
      exact ⟨z,by exact_mod_cast ((div_eq_iff hd'.ne').mp hz).trans (mul_comm _ _)⟩
    · rintro ⟨z,hz⟩
      exact ⟨z,(div_eq_iff hd'.ne').mpr (by rw [mul_comm]; exact_mod_cast hz)⟩
  have hu : ∃ k : ℤ, (d:ℝ)*u = k := ⟨(m:ℤ)-n,by unfold u; push_cast; field_simp⟩
  simp only [← h]
  rw [← phase_sum hu,mesh,sum_image]
  · refine sum_congr rfl fun j _ => ?_
    rw [tone,tone,← phase_sub,Rat.cast_div,Rat.cast_natCast,Rat.cast_natCast]
    unfold u
    congr 1
    ring
  · intro j _ k _ he
    exact Nat.cast_injective ((div_left_inj₀ (by positivity : (d:ℚ) ≠ 0)).mp he)

theorem mesh_decomp {A : Type*} [AddCommMonoid A] (hd : 0 < d) (f : ℚ → A) :
    ∑ x ∈ mesh d, f x = ∑ c ∈ d.divisors, ∑ x ∈ reduced c, f x := by
  have hm : ∀ x ∈ mesh d, x.den ∈ d.divisors :=
    fun x hx => Nat.mem_divisors.mpr ⟨((mem_mesh hd).mp hx).2,hd.ne'⟩
  rw [← sum_fiberwise_of_maps_to hm f]
  refine sum_congr rfl fun c hc => sum_congr ?_ fun _ _ => rfl
  ext x
  rw [mem_filter,mem_mesh hd,mem_reduced]
  exact ⟨fun h => ⟨h.1.1,h.2⟩,
    fun h => ⟨⟨h.1,h.2 ▸ Nat.dvd_of_mem_divisors hc⟩,h.2⟩⟩

theorem ramanujan_coprime (hd : 0 < d) (hc : d.Coprime m) :
    ∑ x ∈ reduced d, tone x m = (ArithmeticFunction.moebius d : ℂ) := by
  let f := fun c => ∑ x ∈ reduced c, tone x m
  let g := fun c => if c ∣ m then (c:ℂ) else 0
  have h (c : ℕ) (h : 0 < c) : ∑ i ∈ c.divisors, f i = g c := by
    simpa [f,g,mesh_decomp h] using mesh_orthogonal h m 0
  have he := ArithmeticFunction.sum_eq_iff_sum_mul_moebius_eq.mp h d hd
  rw [Nat.sum_divisorsAntidiagonal' (fun a b => (ArithmeticFunction.moebius a:ℂ)*g b)] at he
  rw [← show _ = ∑ x ∈ reduced d, tone x m from he,sum_eq_single_of_mem 1
    (Nat.one_mem_divisors.mpr hd.ne')]
  · simp [g]
  intro c hc' hn
  have hnd : ¬c ∣ m :=
    fun h => hn (Nat.eq_one_of_dvd_coprimes hc (Nat.dvd_of_mem_divisors hc') h)
  simp [g,hnd]

end Sieve

end
end EHWindow
