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

/-! # Consecutive blocks of integers -/

def seg (a H : ℕ) := Ioc a (a+H)

def block (H j : ℕ) := seg (j*H) H

def idx (H m : ℕ) := (m-1)/H

def anchor (H m : ℕ) := idx H m * H

variable {a j J : ℕ}

@[simp] theorem mem_seg : n ∈ seg a H ↔ a < n ∧ n ≤ a+H := mem_Ioc
@[simp] theorem seg_card (a H : ℕ) : (seg a H).card = H := by simp [seg]

theorem seg_0 (M : ℕ) : seg 0 M = Icc 1 M := by
  ext n; simp only [mem_seg,mem_Icc]; omega

theorem mem_block : n ∈ block H j ↔ j*H < n ∧ n ≤ (j+1)*H := by
  rw [block,mem_seg,add_mul,one_mul]

theorem block_pos (hn : n ∈ block H j) : 0 < n :=
  Nat.zero_lt_of_lt (mem_block.mp hn).1

theorem idx_eq (hn : n ∈ block H j) : idx H n = j := by
  obtain ⟨hl,hu⟩ := mem_block.mp hn
  exact Nat.div_eq_of_lt_le (by omega) (by omega)

theorem mem_idx (hH : 0 < H) (hn : 0 < n) : n ∈ block H (idx H n) := by
  have he := Nat.mod_add_div' (n-1) H
  have hl := Nat.mod_lt (n-1) hH
  rw [mem_block,add_mul,one_mul,idx]
  omega

theorem anchor_lt (hH : 0 < H) (hn : 0 < n) : anchor H n < n :=
  (mem_block.mp (mem_idx hH hn)).1

theorem anchor_ge (hH : 0 < H) (hn : 0 < n) : n ≤ anchor H n + H :=
  (mem_seg.mp (mem_idx hH hn)).2

theorem anchor_eq (hn : n ∈ block H j) : anchor H n = j*H := by
  rw [anchor,idx_eq hn]

section
variable {A : Type*} [AddCommMonoid A]

theorem sum_seg (a H : ℕ) (f : ℕ → A) :
    ∑ n ∈ seg a H, f n = ∑ n ∈ range H, f (a+1+n) := by
  have he : seg a H = Ico (a+1) (a+1+H) := by
    ext; simp only [mem_seg,mem_Ico]; omega
  rw [he,sum_Ico_eq_sum_range,Nat.add_sub_cancel_left]

theorem sum_seg_split (a H J : ℕ) (f : ℕ → A) :
    ∑ n ∈ seg a (J*H), f n = ∑ i ∈ range J, ∑ n ∈ seg (a+i*H) H, f n := by
  induction J with
  | zero => simp [seg]
  | succ J ih =>
    rw [sum_range_succ,← ih,Nat.succ_mul,sum_seg,sum_range_add,sum_seg,sum_seg]
    simp only [add_assoc,add_left_comm,add_comm]

theorem sum_blocks (h : H ∣ M) (f : ℕ → A) :
    ∑ n ∈ Icc 1 M, f n = ∑ j ∈ range (M/H), ∑ n ∈ block H j, f n := by
  rw [← seg_0]
  have he := sum_seg_split 0 H (M/H) f
  simpa only [Nat.div_mul_cancel h,zero_add,block] using he

theorem sum_subblocks (h : H ∣ M) (j : ℕ) (f : ℕ → A) :
    ∑ n ∈ block M j, f n =
      ∑ i ∈ range (M/H), ∑ n ∈ block H (j*(M/H)+i), f n := by
  have he := sum_seg_split (j*M) H (M/H) f
  simpa only [block,add_mul,mul_assoc,Nat.div_mul_cancel h] using he

end

end Sieve

end
end EHWindow
