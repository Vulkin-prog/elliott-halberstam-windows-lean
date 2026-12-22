module

public import Windows.Segments
public import Windows.Tones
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
variable {ι : Type*} {s : Finset ι} {u : ι → ℚ} {a : ℕ}

/-! # Gram bounds on a translated block, by complete periods -/

def mass (s : Finset ι) (f : ι → ℂ) := ∑ i ∈ s, ‖f i‖^2

theorem mass_nn (s : Finset ι) (f : ι → ℂ) : 0 ≤ mass s f :=
  sum_nonneg fun _ _ => sq_nonneg _

def separated (s : Finset ι) (u : ι → ℚ) : Prop :=
  ∀ i ∈ s, ∀ j ∈ s, (∃ z : ℤ, (u i:ℝ) - u j = z) → i = j

def synth (s : Finset ι) (u : ι → ℚ) (b : ι → ℂ) (n : ℕ) :=
  ∑ i ∈ s, b i * tone (u i) n

theorem tone_period (h : x.den ∣ d) (hne : phase (x:ℝ) ≠ 1) (a : ℕ) :
    ∑ n ∈ seg a d, tone x n = 0 := by
  rw [sum_seg]
  simp_rw [tone_shift]
  rw [← mul_sum]
  have he := phase_sum ((real_denom ..).mp h)
  rw [ite_eq_right hne] at he
  simp only [tone,he,mul_zero]

theorem tone_sum_bound (h : x.den ∣ d) (hd : 0 < d) (hne : phase (x:ℝ) ≠ 1) (a H : ℕ) :
    ‖∑ n ∈ seg a H, tone x n‖ ≤ (d:ℝ) := by
  have he : ∑ n ∈ seg a (H / d * d), tone x n = 0 := by
    rw [sum_seg_split]
    exact sum_eq_zero fun _ _ => tone_period h hne _
  have hx : H / d * d + H % d = H := by rw [add_comm,Nat.mod_add_div']
  rw [sum_seg] at he
  rw [sum_seg,← hx,sum_range_add,he,zero_add]
  refine (norm_sum_le _ _).trans ?_
  simp only [tone_abs,sum_const,card_range,nsmul_eq_mul,mul_one]
  exact Nat.cast_le.mpr (Nat.mod_lt _ hd).le

theorem cross_bound (h : separated s u) (hd : ∀ i ∈ s, (u i).den ≤ D)
    {i j : ι} (hi : i ∈ s) (hj : j ∈ s) (hne : i ≠ j) (a H : ℕ) :
    ‖∑ n ∈ seg a H, tone (u i) n * conj (tone (u j) n)‖ ≤ (D:ℝ)^2 := by
  have he : phase ((u i-u j:ℚ):ℝ) ≠ 1 := by
    rw [Rat.cast_sub]
    exact fun he => hne (h _ hi _ hj (phase_eq_one.mp he))
  simp_rw [← tone_sub]
  apply (tone_sum_bound (denom_sub (dvd_refl _) (dvd_refl _))
    (Nat.mul_pos (u i).den_pos (u j).den_pos) he a H).trans
  exact_mod_cast (show (u i).den * (u j).den ≤ D^2 by
    rw [sq]; exact Nat.mul_le_mul (hd _ hi) (hd _ hj))

theorem gram_expansion (s : Finset ι) (u : ι → ℚ) (b : ι → ℂ) (a H : ℕ) :
    ((mass (seg a H) (synth s u b) - H * mass s b : ℝ):ℂ) =
    ∑ i ∈ s, ∑ j ∈ s.erase i, b i * conj (b j) *
      ∑ n ∈ seg a H, tone (u i) n * conj (tone (u j) n) := by
  have h (z : ℂ) : ((‖z‖^2:ℝ):ℂ) = z * conj z := by
    rw [Complex.mul_conj',Complex.ofReal_pow]
  rw [Complex.ofReal_sub,sub_eq_iff_eq_add]
  simp only [mass,Complex.ofReal_sum,h,Complex.ofReal_mul,Complex.ofReal_natCast,
    synth,map_sum,map_mul,sum_mul_sum]
  rw [sum_comm,mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun i hi => ?_
  rw [sum_comm,← sum_erase_add _ _ hi]
  congr 1
  · refine sum_congr rfl fun j _ => ?_
    rw [mul_sum]
    exact sum_congr rfl fun _ _ => by ring
  · have hh (n : ℕ) :
        b i * tone (u i) n * (conj (b i) * conj (tone (u i) n)) = b i * conj (b i) := by
      rw [mul_mul_mul_comm,Complex.mul_conj' (tone ..),tone_abs,Complex.ofReal_one,one_pow,mul_one]
    simp only [hh,sum_const,seg_card,nsmul_eq_mul]

theorem gram_bound (h : separated s u) (hd : ∀ i ∈ s, (u i).den ≤ D)
    (b : ι → ℂ) (a H : ℕ) :
    |mass (seg a H) (synth s u b) - H * mass s b| ≤ (D:ℝ)^2 * s.card * mass s b := by
  rw [← Real.norm_eq_abs,← Complex.norm_real,gram_expansion]
  have hc := sum_mul_sq_le_sq_mul_sq s (fun _ => (1:ℝ)) fun i => ‖b i‖
  simp only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one] at hc
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ i ∈ s, ∑ j ∈ s, ‖b i‖*‖b j‖*(D:ℝ)^2 := by
      refine sum_le_sum fun i hi => (norm_sum_le _ _).trans ?_
      refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (erase_subset i s)
        (fun _ _ _ => by positivity))
      refine sum_le_sum fun j hj => ?_
      rw [norm_mul,norm_mul,Complex.norm_conj]
      exact mul_le_mul_of_nonneg_left (cross_bound h hd hi (mem_erase.mp hj).2
        (mem_erase.mp hj).1.symm a H) (by positivity)
    _ = (∑ i ∈ s, ‖b i‖)^2 * (D:ℝ)^2 := by
      rw [sq (∑ i ∈ s, ‖b i‖),sum_mul_sum,sum_mul]
      simp_rw [sum_mul]
    _ ≤ _ := (mul_le_mul_of_nonneg_right hc (sq_nonneg _)).trans_eq (by unfold mass; ring)

theorem spectrum_sep (D : ℕ) : separated (spectrum D) id :=
  fun _ hi _ hj h => (mem_spectrum.mp hi).1.unique (mem_spectrum.mp hj).1 h

theorem gram_spectrum (b : ℚ → ℂ) (D a H : ℕ) :
    ((H:ℝ) - (D:ℝ)^4)*mass (spectrum D) b ≤ mass (seg a H) (synth (spectrum D) id b) := by
  have he := (abs_le.mp (gram_bound (spectrum_sep D)
    (D:=D) (fun _ hx => (mem_spectrum.mp hx).2) b a H)).1
  have hh : ((spectrum D).card:ℝ) ≤ (D:ℝ)^2 := by exact_mod_cast spectrum_card D
  linarith [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hh
    (sq_nonneg (D:ℝ))) (mass_nn (spectrum D) b)]

end Sieve

end
end EHWindow
