module

public import Windows.HighK
public import Windows.Distance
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

/-! # Truncating the divisor expansion of the totient -/

def shortRatio (K d : ℕ) := ∑ l ∈ firstK K, if l ∣ d then mu l / l else 0

theorem short_error (hd : d ∈ moduli U) (K : ℕ) :
    |ratio d - shortRatio K d| ≤
      ∑ l ∈ tailK U K, if l ∣ d then 1/(l:ℝ) else 0 := by
  have hp := (mem_moduli.mp hd).1
  have ht : (firstK K).filter (fun l => l ∣ d) ⊆ d.divisors :=
    fun l h => Nat.mem_divisors.mpr ⟨(mem_filter.mp h).2,hp.ne'⟩
  have hs : d.divisors \ (firstK K).filter (fun l => l ∣ d) =
      (tailK U K).filter (fun l => l ∣ d) := by
    ext l
    simp only [Finset.mem_sdiff,mem_filter,tailK]
    exact ⟨fun h => ⟨⟨divisor_mem_moduli hd h.1,fun hl =>
      h.2 ⟨hl,Nat.dvd_of_mem_divisors h.1⟩⟩,Nat.dvd_of_mem_divisors h.1⟩,
      fun h => ⟨Nat.mem_divisors.mpr ⟨h.2,hp.ne'⟩,fun hh => h.1.2 hh.1⟩⟩
  rw [ratio_expand hp,shortRatio,← sum_filter,← sum_filter,← sum_sdiff ht,
    add_sub_cancel_right,hs]
  exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun l _ => by
    rw [abs_div,Nat.abs_cast]
    exact div_le_div_of_nonneg_right (mu_le _) (by positivity))

theorem short_total (hK : 0 < K) (hU : 0 ≤ U) (hs : S ⊆ moduli U) :
    ∑ d ∈ S, |ratio d - shortRatio K d| ≤ U/K := by
  refine (sum_le_sum fun d hd => short_error (hs hd) K).trans ?_
  rw [sum_comm]
  have h := reciprocal_square_tail hK (S:=tailK U K) fun l hl => (mem_tailK.mp hl).2
  rw [← mul_one_div U]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h hU)
  rw [mul_sum]
  refine sum_le_sum fun l _ => ?_
  rw [← sum_filter,sum_const,nsmul_eq_mul]
  have he : (((S.filter (fun d => l ∣ d)).card):ℝ) ≤ U/l :=
    multiples_bound hU ((filter_subset _ _).trans hs) fun _ hh => (mem_filter.mp hh).2
  exact (mul_le_mul_of_nonneg_right he (by positivity : 0 ≤ 1/(l:ℝ))).trans_eq (by ring)

def shortTerm (K k d u : ℕ) : ℝ :=
  if d ∣ u then mu k*d*shortRatio K d else 0

def shortK (Q : ℝ) (K : ℕ) : Kernel :=
  off (fun m n => ∑ k ∈ firstK K, ∑ d ∈ active Q k, shortTerm K k d (delta m n))

theorem short_symm (Q : ℝ) (K m n : ℕ) : shortK Q K m n = shortK Q K n m := by
  apply off_symm
  intro i j
  rw [delta_comm i j]

theorem term_difference (hd : 0 < d) (k K m n : ℕ) :
    |divTerm k d m n - shortTerm K k d (delta m n)| ≤
      if d ∣ delta m n then (d:ℝ)*|ratio d-shortRatio K d| else 0 := by
  unfold divTerm shortTerm
  split
  · have hh : φ d = (d:ℝ) * ratio d := by rw [ratio,mul_div_cancel₀ _ (by positivity)]
    rw [hh,← mul_assoc,← mul_sub,abs_mul,abs_mul,Nat.abs_cast]
    exact mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_right (mu_le k)
      (Nat.cast_nonneg _)).trans_eq (one_mul _)) (abs_nonneg _)
  · simp

theorem short_row (hQ : 0 < Q) (hK : 0 < K) (hm : m ≤ M) :
    ∑ n ∈ Icc 1 M, |off (arith Q (firstK K)) m n - shortK Q K m n| ≤
      2*M*(Q/K)*(1+Real.log K) := by
  let f := fun u => ∑ k ∈ firstK K, ∑ d ∈ active Q k,
    if d ∣ u then (d:ℝ) * |ratio d-shortRatio K d| else 0
  have hf (u) (_ : u ∈ Icc 1 M) : 0 ≤ f u :=
    sum_nonneg fun _ _ => sum_nonneg fun _ _ => by split <;> positivity
  have he (n : ℕ) : |off (arith Q (firstK K)) m n - shortK Q K m n| ≤
      if m=n then 0 else f (delta m n) := by
    unfold shortK off arith
    split
    · simp
    rw [← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun k _ => ?_)
    rw [← sum_sub_distrib]
    exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun d hd =>
      term_difference (active_pos hd) k K m n)
  refine ((sum_le_sum fun n _ => he n).trans (sum_delta_off hm f hf)).trans ?_
  unfold f
  rw [sum_comm,mul_sum]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (first_harmonic hK)
    (show (0:ℝ) ≤ 2*M*(Q/K) by positivity))
  rw [mul_sum]
  refine sum_le_sum fun k _ => ?_
  rw [sum_comm,mul_sum]
  have h := short_total hK (by positivity : 0 ≤ Q/k) (active_subset Q k)
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left h
    (by positivity : (0:ℝ) ≤ 2*M)).trans_eq (by ring))
  rw [mul_sum]
  refine sum_le_sum fun d hd => ?_
  rw [← sum_filter,sum_const,nsmul_eq_mul]
  have hp := active_pos hd
  have hu : Icc 1 M ⊆ moduli (M:ℝ) := by simp [moduli]
  have hh : (((Icc 1 M).filter (fun u => d ∣ u)).card:ℝ) ≤ M/(d:ℝ) :=
    multiples_bound (by positivity) ((filter_subset _ _).trans hu)
      fun _ hh => (mem_filter.mp hh).2
  apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hh
    (by positivity : 0 ≤ (d:ℝ)*|ratio d-shortRatio K d|)) zero_le_two).trans_eq
  field_simp

theorem Level.short_form (h : Level Q M P H) (f g : ℕ → ℂ) :
    ‖form M (off (arith Q (firstK (P^3)))) f g - form M (shortK Q (P^3)) f g‖ ≤
      (6*Q^2/P)*len M f*len M g := by
  let K := P^3
  have hp := h.pp
  have hq := h.qp
  have hk : 0 < K := Nat.pow_pos h.p
  have hl := Real.log_nonneg (show (1:ℝ) ≤ K by exact_mod_cast hk)
  rw [← form_sub]
  have hs : OpBound M (off (arith Q (firstK K)) - shortK Q K)
      (2*M*(Q/K)*(1+Real.log K)) := by
    refine schur_symm (by positivity) ?_ (fun m hm => short_row hq hk (mem_Icc.mp hm).2)
    intro m n
    simp only [Pi.sub_apply,off_symm (arith_symm Q (firstK K)) m n,short_symm Q K m n]
  refine hs.mono ?_ f g
  have he : 1+Real.log K ≤ 3*(P:ℝ) := by dsimp [K]; linarith [h.log_cube]
  calc
    _ ≤ 2*(Q*P)*(Q/K)*(3*P) := by gcongr; exact h.short
    _ = _ := by unfold K; push_cast; field_simp; norm_num

end Sieve

end
end EHWindow
