module

public import Windows.SieveKernel
public import Windows.Segments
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

/-! # Counting distances and indices near a cutoff -/

theorem delta_fiber (S : Finset ℕ) (m u : ℕ) :
    (S.filter (fun n => delta m n = u)).card ≤ 2 := by
  have he : S.filter (fun n => delta m n = u) ⊆ {m-u,m+u} := by
    intro n hn
    have hh := (mem_filter.mp hn).2
    simp only [mem_insert,mem_singleton]
    unfold delta at hh
    omega
  exact (card_le_card he).trans (card_le_two)

theorem sum_delta {s t : Finset ℕ}
    (ht : ∀ n ∈ s, delta m n ∈ t) (f : ℕ → ℝ) (hf : ∀ n ∈ t, 0 ≤ f n) :
    ∑ n ∈ s, f (delta m n) ≤ 2 * ∑ u ∈ t, f u := by
  rw [← sum_fiberwise_of_maps_to ht (fun n => f (delta m n)),mul_sum]
  refine sum_le_sum fun u hu => ?_
  rw [sum_congr rfl (g:=fun _ => f u) (fun n hn => congrArg f (mem_filter.mp hn).2),
    sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast delta_fiber s m u) (hf _ hu)

theorem sum_delta_off (hm : m ≤ M) (f : ℕ → ℝ) (hf : ∀ n ∈ Icc 1 M, 0 ≤ f n) :
    ∑ n ∈ Icc 1 M, (if m=n then 0 else f (delta m n)) ≤ 2*∑ u ∈ Icc 1 M, f u := by
  simp_rw [show ∀ n, (if m=n then 0 else f (delta m n)) = (if m≠n then f (delta m n) else 0) by simp]
  rw [← sum_filter]
  exact sum_delta (fun n hn => mem_Icc.mpr
    ⟨delta_pos (mem_filter.mp hn).2,delta_le hm (mem_Icc.mp (mem_filter.mp hn).1).2⟩) f hf

theorem near_count (a : ℝ) (M H : ℕ) (hH : 0 < H) :
    ((Icc 0 M).filter (fun u : ℕ => |(u:ℝ)-a| ≤ 2*H)).card ≤ 5*H := by
  let S := (Icc 0 M).filter (fun u : ℕ => |(u:ℝ)-a| ≤ 2*H)
  by_cases hn : S.Nonempty
  · let i := S.min' hn
    have hi := abs_le.mp (mem_filter.mp (show i ∈ S from min'_mem S hn)).2
    have he : S ⊆ Icc i (i+4*H) := fun j hj => by
      refine mem_Icc.mpr ⟨min'_le _ _ hj,?_⟩
      have hh := abs_le.mp (mem_filter.mp hj).2
      exact_mod_cast (show (j:ℝ) ≤ i+4*H by linarith)
    exact (card_le_card he).trans (by rw [Nat.card_Icc]; omega)
  rw [show (Icc 0 M).filter _ = ∅ from not_nonempty_iff_eq_empty.mp hn,card_empty]
  omega

def jump (a : ℝ) (H u : ℕ) : ℝ := if |(u:ℝ)-a| ≤ 2*H then 1 else 0

theorem jump_sum (hm : m ≤ M) (hH : 0 < H) (a : ℝ) :
    ∑ n ∈ Icc 1 M, jump a H (delta m n) ≤ 10*(H:ℝ) := by
  refine (sum_delta (t:=Icc 0 M)
    (fun n hn => mem_Icc.mpr ⟨Nat.zero_le _,delta_le hm (mem_Icc.mp hn).2⟩)
    (jump a H) (fun _ _ => by unfold jump; split <;> norm_num)).trans ?_
  unfold jump
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  have hi : (((Icc 0 M).filter (fun u : ℕ => |(u:ℝ)-a| ≤ 2*H)).card : ℝ) ≤ 5*H :=
    by exact_mod_cast near_count a M H hH
  linarith

theorem anchor_change (hH : 0 < H) (hm : 0 < m) (hn : 0 < n) :
    |(delta m n:ℝ) - delta (anchor H m) (anchor H n)| ≤ 2*H := by
  have h₁ := anchor_lt hH hm
  have h₂ := anchor_ge hH hm
  have h₃ := anchor_lt hH hn
  have h₄ := anchor_ge hH hn
  rw [abs_sub_le_iff]
  constructor <;> rw [sub_le_iff_le_add] <;> norm_cast <;> unfold delta <;> omega

end Sieve

end
end EHWindow
