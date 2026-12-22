module

public import Windows.Compression
public import Mathlib.Data.Nat.Log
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

/-! # Nested choices of block length -/

def dyFloor (x : ℝ) : ℕ := 2 ^ Nat.log 2 ⌊x⌋₊

theorem dyFloor_le (hx : 1 ≤ a) : (dyFloor a:ℝ) ≤ a := by
  have h : 1 ≤ ⌊a⌋₊ := Nat.le_floor (by simpa using hx)
  exact (Nat.cast_le.mpr (Nat.pow_log_le_self 2 (show ⌊a⌋₊ ≠ 0 by omega))).trans (Nat.floor_le (by linarith))

theorem dyFloor_cover (a : ℝ) : a ≤ 2*(dyFloor a:ℝ) := by
  have he := Nat.lt_pow_succ_log_self (by decide : 1 < 2) ⌊a⌋₊
  rw [pow_succ'] at he
  exact (Nat.lt_floor_add_one a).le.trans
    (by exact_mod_cast (show ⌊a⌋₊+1 ≤ 2*dyFloor a from he))

theorem dyFloor_dvd (ha : U ≤ V) : dyFloor U ∣ dyFloor V :=
  pow_dvd_pow _ (Nat.log_mono_right (Nat.floor_mono ha))

def stepH (Q : ℝ) (P : ℕ) := dyFloor (Q/(P:ℝ)^8)

def padded (Q V : ℝ) := 2*dyFloor (max Q V)

theorem padded_long (Q V : ℝ) : max Q V ≤ (padded Q V : ℝ) := by
  simpa only [padded,Nat.cast_mul,Nat.cast_ofNat] using dyFloor_cover (max Q V)

theorem padded_short (hQ : 1 ≤ Q) (V : ℝ) : (padded Q V:ℝ) ≤ 2*max Q V := by
  rw [padded,Nat.cast_mul,Nat.cast_ofNat]
  exact mul_le_mul_of_nonneg_left (dyFloor_le (hQ.trans (le_max_left ..))) zero_le_two

theorem padded_level (hP : 2 ≤ P) (hs : (P:ℝ)^100 ≤ Q)
    (hm : (padded Q V : ℝ) ≤ Q*P) :
    Level Q (padded Q V) P (stepH Q P) := by
  have hp : (1:ℝ) < P := by exact_mod_cast hP
  have hq : 0 < Q := (pow_pos (zero_lt_one.trans hp) _).trans_le hs
  have h₈ := one_le_pow₀ (n:=8) hp.le
  have h₁ : 1 ≤ Q/(P:ℝ)^8 := (one_le_div (by positivity)).mpr
    ((pow_le_pow_right₀ hp.le (by decide : 8 ≤ 100)).trans hs)
  refine ⟨hP,hs,(le_max_left ..).trans (padded_long ..),hm,?_,?_,?_⟩
  · exact (dyFloor_dvd ((div_le_self hq.le h₈).trans (le_max_left Q V))).trans
      (dvd_mul_left ..)
  · exact (div_le_iff₀ (by positivity)).mp (dyFloor_cover _)
  · exact (le_div_iff₀ (by positivity)).mp (dyFloor_le h₁)

theorem finer (hp : 2 ≤ P) (hQ : 0 ≤ Q) : stepH Q (2*P) ∣ stepH Q P := by
  apply dyFloor_dvd
  have h₁ : 0 < P := by omega
  gcongr
  omega

theorem cap_mono (P : ℕ) : cap P ≤ cap (2*P) := by
  unfold cap
  gcongr
  omega

theorem extended (h : Level Q (padded Q V) P (stepH Q P))
    (hs : ((2*P:ℕ):ℝ)^100 ≤ Q) :
    Level Q (padded Q V) (2*P) (stepH Q (2*P)) := by
  have h₁ := h.two
  exact padded_level (by omega) hs
    (h.short.trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (by omega)) h.qp.le))

end Sieve

end
end EHWindow
