module

public import Windows.RoughWeight
public import Windows.Gram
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

/-! # The shifted frequencies in the local sieve -/

open ArithmeticFunction

def shifts (D : ℕ) (Z : ℝ) := (rough D Z).biUnion reduced

theorem mem_shifts : y ∈ shifts D Z ↔ UnitRange y ∧ y.den ∈ rough D Z := by
  constructor
  · intro h
    obtain ⟨d,hd,hy⟩ := mem_biUnion.mp h
    obtain ⟨hu,rfl⟩ := mem_reduced.mp hy
    exact ⟨hu,hd⟩
  · rintro ⟨hu,hd⟩
    exact mem_biUnion.mpr ⟨_,hd,mem_reduced.mpr ⟨hu,rfl⟩⟩

theorem shifts_den (hy : y ∈ shifts D Z) : y.den ≤ ⌊Z⌋₊ :=
  (mem_Icc.mp (mem_filter.mp (mem_shifts.mp hy).2).1).2

theorem shifts_size (D : ℕ) (Z : ℝ) : (shifts D Z).card ≤ ⌊Z⌋₊^2 :=
  (card_le_card (show shifts D Z ⊆ spectrum ⌊Z⌋₊ from fun _ hy =>
    mem_spectrum.mpr ⟨(mem_shifts.mp hy).1,shifts_den hy⟩)).trans (spectrum_card _)

def packs (D : ℕ) (Z : ℝ) := spectrum D ×ˢ shifts D Z

theorem packs_size (D : ℕ) (Z : ℝ) : (packs D Z).card ≤ (D * ⌊Z⌋₊)^2 := by
  rw [packs,card_product,mul_pow]
  exact Nat.mul_le_mul (spectrum_card _) (shifts_size ..)

def plus (w : ℚ × ℚ) := w.1+w.2

theorem packs_den (w : ℚ × ℚ) (hw : w ∈ packs D Z) : (plus w).den ≤ D * ⌊Z⌋₊ := by
  obtain ⟨hx,hy⟩ := mem_product.mp hw
  exact (Nat.le_of_dvd (Nat.mul_pos w.1.den_pos w.2.den_pos)
    (denom_add (dvd_refl _) (dvd_refl _))).trans
      (Nat.mul_le_mul (mem_spectrum.mp hx).2 (shifts_den hy))

theorem packs_sep (D : ℕ) (Z : ℝ) : separated (packs D Z) plus := by
  rintro ⟨x,y⟩ h ⟨x',y'⟩ h' ⟨z,hz⟩
  obtain ⟨hx,hy⟩ := mem_product.mp h
  obtain ⟨hx',hy'⟩ := mem_product.mp h'
  obtain ⟨ux,dx⟩ := mem_spectrum.mp hx
  obtain ⟨ux',dx'⟩ := mem_spectrum.mp hx'
  obtain ⟨uy,dy⟩ := mem_shifts.mp hy
  obtain ⟨uy',dy'⟩ := mem_shifts.mp hy'
  simp only [plus,Rat.cast_add] at hz
  have hc : (x.den * x'.den).Coprime (y.den * y'.den) :=
    ((coprime_rough x.den_pos dx dy).mul_right
      (coprime_rough x.den_pos dx dy')).mul_left
      ((coprime_rough x'.den_pos dx' dy).mul_right (coprime_rough x'.den_pos dx' dy'))
  have hx : (x-x').den ∣ x.den*x'.den := denom_sub (dvd_refl _) (dvd_refl _)
  have hy : (y-y').den ∣ y.den*y'.den := denom_sub (dvd_refl _) (dvd_refl _)
  have hxy : (x-x').den ∣ y.den*y'.den := by
    obtain ⟨k,hk⟩ := (real_denom ..).mp hy
    refine (real_denom ..).mpr ⟨(y.den*y'.den:ℕ)*z-k,?_⟩
    rw [Rat.cast_sub] at hk ⊢
    push_cast at hk ⊢
    rw [← hz,← hk]
    ring
  obtain ⟨k,hk⟩ := (real_denom ..).mp (Nat.eq_one_of_dvd_coprimes hc hx hxy).dvd
  rw [Nat.cast_one,one_mul,Rat.cast_sub] at hk
  have he : x = x' := ux.unique ux' ⟨k,hk⟩
  subst x'
  exact Prod.ext rfl (uy.unique uy' ⟨z,by linarith⟩)

theorem sum_reduced {A : Type*} [AddCommMonoid A] (T : Finset ℕ) (f : ℚ → A) :
    ∑ y ∈ T.biUnion reduced, f y = ∑ n ∈ T, ∑ y ∈ reduced n, f y := by
  apply sum_biUnion
  exact fun _ _ _ _ hne => Finset.disjoint_left.mpr fun _ hy hy' =>
    hne ((mem_reduced.mp hy).2.symm.trans (mem_reduced.mp hy').2)

def amplifier (y : ℚ) := (moebius y.den:ℂ)/y.den

theorem amplifier_value (hp : p.Prime) (hz : Z < p) (D : ℕ) :
    synth (shifts D Z) id amplifier p = (harmon (rough D Z):ℂ) := by
  rw [synth,shifts,sum_reduced,harmon,Complex.ofReal_sum]
  refine sum_congr rfl fun r h => ?_
  obtain ⟨hr,hs,_⟩ := mem_filter.mp h
  have he : r.Coprime p := (hp.coprime_iff_not_dvd.mpr fun hpr =>
    hz.not_ge ((Nat.cast_le.mpr (Nat.le_of_dvd (mem_moduli.mp hr).1 hpr)).trans
      (mem_moduli.mp hr).2)).symm
  have hm : (moebius r:ℂ)^2 = 1 := by exact_mod_cast (moebius_sq.trans (ite_eq_left hs))
  calc
    _ = ∑ y ∈ reduced r, ((moebius r:ℂ)/r) * tone y p :=
      sum_congr rfl fun y hy => by rw [amplifier,(mem_reduced.mp hy).2,id_eq]
    _ = _ := by
      rw [← mul_sum,ramanujan_coprime (mem_moduli.mp hr).1 he,div_mul_eq_mul_div,← sq,hm]
      simp

theorem amplifier_mass (D : ℕ) (Z : ℝ) :
    mass (shifts D Z) amplifier ≤ harmon (rough D Z) := by
  rw [mass,shifts,sum_reduced,harmon]
  refine sum_le_sum fun r hr => ?_
  have hp := (mem_moduli.mp (mem_filter.mp hr).1).1
  have hp' : 0 < (r:ℝ) := by positivity
  calc
    _ ≤ ∑ _y ∈ reduced r, (1/(r:ℝ))^2 := by
      refine sum_le_sum fun y hy => pow_le_pow_left₀ (norm_nonneg _) ?_ _
      rw [amplifier,(mem_reduced.mp hy).2,norm_div,Complex.norm_natCast,Complex.norm_intCast]
      exact div_le_div_of_nonneg_right (by exact_mod_cast abs_moebius_le_one) hp'.le
    _ ≤ r * (1/(r:ℝ))^2 := by
      rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr
        ((card_filter_le _ _).trans (mesh_card _))) (sq_nonneg _)
    _ = _ := by field_simp

def packed (b : ℚ → ℂ) (w : ℚ × ℚ) := b w.1 * amplifier w.2

theorem packed_mass (D : ℕ) (Z : ℝ) (b : ℚ → ℂ) :
    mass (packs D Z) (packed b) ≤ mass (spectrum D) b * harmon (rough D Z) := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (amplifier_mass D Z) (mass_nn _ _))
  simp only [mass,packs,sum_product,packed,norm_mul,mul_pow,sum_mul_sum,le_refl]

theorem packed_value (hp : p.Prime) (hz : Z < p) (D : ℕ) (b : ℚ → ℂ) :
    synth (packs D Z) plus (packed b) p =
      synth (spectrum D) id b p * (harmon (rough D Z):ℂ) := by
  rw [← amplifier_value hp hz]
  simp only [synth,packs,sum_product,packed,plus,tone_add,id_eq,sum_mul_sum]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

end Sieve

end
end EHWindow
