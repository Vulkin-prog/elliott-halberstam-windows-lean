module

public import Windows.Forms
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

/-! # The additive large sieve and the spectral side of the kernel -/

theorem spacing (D : ℕ) :
    PrimeVariance.Grid.Separated (spectrum D) (fun x => (x:ℝ)) ((D:ℝ)^2) := by
  intro x hx y hy hne k
  obtain ⟨rx,dx⟩ := mem_spectrum.mp hx
  obtain ⟨ry,dy⟩ := mem_spectrum.mp hy
  let c := x.den*y.den
  have hc : 0 < (c:ℝ) := by exact_mod_cast Nat.mul_pos x.den_pos y.den_pos
  have hd : (c:ℝ) ≤ (D:ℝ)^2 := by
    exact_mod_cast (show c ≤ D^2 by rw [sq]; exact Nat.mul_le_mul dx dy)
  obtain ⟨z,hz⟩ := (real_denom _ c).mp (denom_sub (dvd_refl x.den) (dvd_refl y.den))
  rw [Rat.cast_sub] at hz
  have he : (c:ℝ) * (x-y-(k:ℝ)) = ((z-c*k:ℤ):ℝ) := by
    rw [mul_sub,hz]
    push_cast
    rfl
  have h : z-c*k ≠ (0:ℤ) := by
    intro h
    rw [h,Int.cast_zero] at he
    exact hne (rx.unique ry ⟨k,sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left hc.ne')⟩)
  apply le_trans _ (mul_le_mul_of_nonneg_right hd (abs_nonneg _))
  rw [← abs_of_pos hc,← abs_mul,he]
  exact_mod_cast (show (1:ℤ) ≤ |z-c*k| from (abs_pos.mpr h : (0:ℤ) < _))

def ints (M : ℕ) := (Icc 1 M).image (fun n : ℕ => (n:ℤ))

theorem mem_ints (M : ℕ) (n : ℤ) (hn : n ∈ ints M) :
    0 ≤ n ∧ (n:ℝ) ≤ (↑(0:ℤ):ℝ) + M := by
  obtain ⟨m,hm,rfl⟩ := mem_image.mp hn
  exact ⟨by omega,by simpa using (mem_Icc.mp hm).2⟩

theorem sum_ints {B : Type*} [AddCommMonoid B] (M : ℕ) (F : ℤ → B) :
    ∑ n ∈ ints M, F n = ∑ n ∈ Icc 1 M, F n := by
  rw [ints,sum_image]
  exact fun _ _ _ _ h => by exact_mod_cast h

def sample (M : ℕ) (f : ℕ → ℂ) (x : ℚ) :=
  ∑ n ∈ Icc 1 M, f n * conj (tone x n)

theorem sample_bound (hM : 0 < M) (f : ℕ → ℂ) (D : ℕ) :
    ∑ x ∈ spectrum D, ‖sample M f x‖^2 ≤
      (28*(M:ℝ)+4*(D:ℝ)^2)*mass (Icc 1 M) f := by
  have hx : 0 < ∏ x ∈ spectrum D, x.den := prod_pos fun x _ => x.den_pos
  have he := PrimeVariance.Grid.additive (by positivity : 0 ≤ (D:ℝ)^2)
    (show (1:ℝ) ≤ M by exact_mod_cast hM) hx
    (fun x h => (real_denom ..).mp (dvd_prod_of_mem Rat.den h)) (spacing D)
    (ints M) 0 (mem_ints M)
  simpa only [sum_ints,Int.cast_natCast,Int.toNat_natCast,mass,sample,tone] using
    he.conjugate (fun n => f n.toNat)

theorem arith_spectral (Q : ℝ) (S : Finset ℕ) (M : ℕ) (f g : ℕ → ℂ) :
    form M (arith Q S) f g = ∑ x ∈ spectrum ⌊Q⌋₊,
      (modeCoeff Q S x.den:ℂ) * sample M f x * conj (sample M g x) := by
  simp only [form,arith_expansion,sample,map_sum,map_mul,Complex.conj_conj,mul_sum,sum_mul]
  rw [sum_comm (s:=Icc 1 M),sum_comm (s:=spectrum _)]
  refine sum_congr rfl fun m _ => ?_
  rw [sum_comm (s:=spectrum _)]
  exact sum_congr rfl fun n _ => sum_congr rfl fun x _ => by ring

def sampProd (M : ℕ) (f g : ℕ → ℂ) (x : ℚ) := ‖sample M f x‖ * ‖sample M g x‖

theorem samp_nn (M : ℕ) (f g : ℕ → ℂ) (x : ℚ) : 0 ≤ sampProd M f g x :=
  mul_nonneg (norm_nonneg _) (norm_nonneg _)

theorem sample_product (hM : 0 < M) (f g : ℕ → ℂ) (D : ℕ) :
    ∑ x ∈ spectrum D, sampProd M f g x ≤
      (28*(M:ℝ)+4*(D:ℝ)^2)*len M f * len M g := by
  have hf := len_nn M f
  have hg := len_nn M g
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,mul_pow,len_sq,len_sq]
  exact (sum_mul_sq_le_sq_mul_sq _ _ _).trans ((mul_le_mul (sample_bound hM f D)
    (sample_bound hM g D) (sum_nonneg fun _ _ => sq_nonneg _)
    (mul_nonneg (by positivity) (mass_nn _ _))).trans_eq (by ring))

theorem spectral_abs (Q : ℝ) (S : Finset ℕ) (M : ℕ) (f g : ℕ → ℂ) :
    ‖form M (arith Q S) f g‖ ≤ ∑ x ∈ spectrum ⌊Q⌋₊,
      |modeCoeff Q S x.den| * sampProd M f g x := by
  rw [arith_spectral]
  refine (norm_sum_le _ _).trans_eq (sum_congr rfl fun x _ => ?_)
  rw [norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,Complex.norm_conj,mul_assoc]
  rfl

theorem arith_op (hQ : 0 < Q) (hM : 0 < M) :
    OpBound M (arith Q (moduli Q)) (2*(28*M+4*Q^2)) := by
  intro f g
  apply (spectral_abs ..).trans
  refine (sum_le_sum (fun x _ => mul_le_mul_of_nonneg_right
    (full_mode_le hQ x.den_pos) (samp_nn M f g x))).trans ?_
  rw [← mul_sum, mul_assoc (2:ℝ),mul_assoc (2:ℝ)]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  have he := sample_product hM f g ⌊Q⌋₊
  have hf := len_nn M f
  have hg := len_nn M g
  refine he.trans ?_
  gcongr; exact Nat.floor_le hQ.le

theorem arith_diag (hQ : 0 < Q) (m : ℕ) : |arith Q (moduli Q) m m| ≤ 2*Q^2 := by
  rw [← Real.norm_eq_abs,← Complex.norm_real,arith_expansion]
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ _x ∈ spectrum ⌊Q⌋₊, (2:ℝ) := by
      refine sum_le_sum fun x _ => ?_
      simpa only [norm_mul,Complex.norm_conj,tone_abs,mul_one,Complex.norm_real,
        Real.norm_eq_abs] using full_mode_le hQ x.den_pos
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul,mul_comm]
      have hh : ((spectrum ⌊Q⌋₊).card:ℝ) ≤ (⌊Q⌋₊:ℝ)^2 := by exact_mod_cast spectrum_card _
      gcongr
      exact hh.trans (pow_le_pow_left₀ (by positivity) (Nat.floor_le hQ.le) _)

theorem bigK_op (hQ : 0 < Q) (hM : 0 < M) (hm : (M:ℝ) ≤ Q^2) :
    OpBound M (bigK Q) (66*Q^2) := by
  intro f g
  refine (form_off (A:=arith Q (moduli Q)) (by positivity : 0 ≤ 2*Q^2)
    (fun _ _ => arith_diag hQ _) f g).trans ?_
  have he := (arith_op hQ hM) f g
  have hf := len_nn M f
  have hg := len_nn M g
  linarith [mul_le_mul_of_nonneg_right hm (mul_nonneg hf hg)]

end Sieve

end
end EHWindow
