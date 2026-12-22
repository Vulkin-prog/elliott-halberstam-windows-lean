module

public import Windows.Divisors
public import PrimeVariance.Grid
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

/-! # Rational frequencies modulo one -/

def UnitRange (x : ℚ) : Prop := 0 ≤ x ∧ x < 1

def mesh (d : ℕ) : Finset ℚ := (range d).image (fun n : ℕ => (n:ℚ)/d)
def spectrum (D : ℕ) := (Icc 1 D).biUnion mesh
def reduced (d : ℕ) := (mesh d).filter fun x => x.den = d

theorem denom_iff (x : ℚ) (d : ℕ) :
    x.den ∣ d ↔ ∃ z : ℤ, (d:ℚ)*x = z := by
  constructor
  · rintro ⟨k,rfl⟩
    refine ⟨(k:ℤ)*x.num,?_⟩
    push_cast
    rw [← Rat.mul_den_eq_num]
    ring
  · rintro ⟨k,h⟩
    by_cases hz : d = 0
    · simp [hz]
    have he : x = Rat.divInt k d := by
      rw [Rat.divInt_eq_div,Int.cast_natCast,eq_div_iff (by positivity),mul_comm,h]
    rw [he,← Int.natCast_dvd_natCast]
    exact Rat.den_dvd _ _

theorem real_denom (x : ℚ) (d : ℕ) :
    x.den ∣ d ↔ ∃ z : ℤ, (d:ℝ)*(x:ℝ) = z := by
  rw [denom_iff]
  exact exists_congr fun z => by norm_cast

theorem denom_add {a b : ℕ} (hx : x.den ∣ a) (hy : y.den ∣ b) :
    (x+y).den ∣ a*b := by
  obtain ⟨u,hu⟩ := (denom_iff ..).mp hx
  obtain ⟨v,hv⟩ := (denom_iff ..).mp hy
  refine (denom_iff ..).mpr ⟨b*u+a*v,?_⟩
  push_cast
  rw [← hu,← hv]
  ring

theorem denom_sub {a b : ℕ} (hx : x.den ∣ a) (hy : y.den ∣ b) :
    (x-y).den ∣ a*b := by
  obtain ⟨u,hu⟩ := (denom_iff ..).mp hx
  obtain ⟨v,hv⟩ := (denom_iff ..).mp hy
  refine (denom_iff ..).mpr ⟨b*u-a*v,?_⟩
  push_cast
  rw [← hu,← hv]
  ring

theorem mem_mesh (hd : 0 < d) :
    x ∈ mesh d ↔ UnitRange x ∧ x.den ∣ d := by
  constructor
  · rintro h
    obtain ⟨k,hk,rfl⟩ := mem_image.mp h
    exact ⟨⟨by positivity,(div_lt_one (by positivity)).mpr (by exact_mod_cast mem_range.mp hk)⟩,
      (denom_iff ..).mpr ⟨k,by push_cast; field_simp⟩⟩
  · rintro ⟨⟨h0,h1⟩,hdv⟩
    obtain ⟨z,hz⟩ := (denom_iff ..).mp hdv
    have hz0 : 0 ≤ z := by exact_mod_cast (show (0:ℚ) ≤ z by rw [← hz]; positivity)
    have hzd : z < d := by
      exact_mod_cast (show (z:ℚ) < d by rw [← hz]; exact mul_lt_of_lt_one_right (by positivity) h1)
    refine mem_image.mpr ⟨z.toNat,mem_range.mpr (by omega),?_⟩
    rw [show (z.toNat:ℚ) = (z:ℚ) by exact_mod_cast Int.toNat_of_nonneg hz0,
      ← hz,mul_div_cancel_left₀ _ (by positivity)]

theorem mem_spectrum : x ∈ spectrum D ↔ UnitRange x ∧ x.den ≤ D := by
  constructor
  · intro hx
    obtain ⟨d,hd,hx⟩ := mem_biUnion.mp hx
    have hp : 0 < d := (mem_Icc.mp hd).1
    obtain ⟨hx,h⟩ := (mem_mesh hp).mp hx
    exact ⟨hx,(Nat.le_of_dvd hp h).trans (mem_Icc.mp hd).2⟩
  · rintro ⟨hr,hd⟩
    exact mem_biUnion.mpr ⟨x.den,mem_Icc.mpr ⟨x.den_pos,hd⟩,
      (mem_mesh x.den_pos).mpr ⟨hr,dvd_refl _⟩⟩

theorem mem_reduced : x ∈ reduced d ↔ UnitRange x ∧ x.den = d := by
  by_cases hd : d = 0
  · simp [hd,reduced,mesh,x.den_ne_zero]
  rw [reduced,mem_filter,mem_mesh (Nat.pos_of_ne_zero hd)]
  exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,h.2.dvd⟩,h.2⟩⟩

theorem mesh_card (d : ℕ) : (mesh d).card ≤ d :=
  card_image_le.trans_eq (card_range _)

theorem spectrum_card (D : ℕ) : (spectrum D).card ≤ D^2 := by
  apply card_biUnion_le.trans
  apply (sum_le_sum (g:=fun _ => D)
    (fun d hd => (mesh_card d).trans (mem_Icc.mp hd).2)).trans_eq
  simp [Nat.card_Icc,sq]

theorem UnitRange.unique (hx : UnitRange x) (hy : UnitRange y)
    (h : ∃ z : ℤ, (x:ℝ) - y = z) : x = y := by
  obtain ⟨z,hz⟩ := h
  have h₁ : (x:ℝ) ≥ 0 := by exact_mod_cast hx.1
  have h₂ : (x:ℝ) < 1 := by exact_mod_cast hx.2
  have h₃ : (y:ℝ) ≥ 0 := by exact_mod_cast hy.1
  have h₄ : (y:ℝ) < 1 := by exact_mod_cast hy.2
  have h₅ : -1 < z := by exact_mod_cast (show -1 < (z:ℝ) by linarith)
  have h₆ : z < 1 := by exact_mod_cast (show (z:ℝ)<1 by linarith)
  rw [show z = 0 by omega,Int.cast_zero] at hz
  exact Rat.cast_injective (sub_eq_zero.mp hz)

end Sieve

end
end EHWindow
