module

public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open Finset Filter
open scoped Real Classical ComplexConjugate Topology
noncomputable section
namespace EHWindow
@[expose] public section

open Complex (I)
variable {M i j L : ℕ} {a z : ℂ} {x y C K : ℝ}


/-! # A finite Fejér approximation

At each point of the circle the squared normalized geometric sums based
at the M-th roots of unity give a partition of unity. The exact second
moment bound is uniform in the point, including at a node. -/

def omega (M : ℕ) := Complex.exp (2*π*I/M)
def node (M m : ℕ) := omega M ^ m

def mode (z : ℂ) (i j : ℕ) := z^i * conj (z^j)

def geom (M : ℕ) (z a : ℂ) := ∑ i ∈ range M, (z * conj a)^i
def cardWeight (M : ℕ) (z a : ℂ) := ‖geom M z a‖^2 / (M:ℝ)^2

theorem node_root (hp : 0 < M) : IsPrimitiveRoot (omega M) M :=
  Complex.isPrimitiveRoot_exp M hp.ne'

theorem node_norm (hp : 0 < M) (m : ℕ) : ‖node M m‖ = 1 := by
  rw [node,norm_pow,(node_root hp).norm'_eq_one hp.ne',one_pow]

theorem mode_norm (hz : ‖z‖ = 1) (i j : ℕ) : ‖mode z i j‖ = 1 := by
  simp only [mode,norm_mul,Complex.norm_conj,norm_pow,hz,one_pow,mul_one]

theorem mode_diag (hz : ‖z‖ = 1) (i : ℕ) : mode z i i = 1 := by
  rw [mode,Complex.mul_conj',norm_pow,hz,one_pow,Complex.ofReal_one,one_pow]

theorem mode_node (M m i j : ℕ) : mode (node M m) i j = (mode (omega M) i j)^m := by
  unfold node mode
  rw [mul_pow,← map_pow,← pow_mul,← pow_mul,← pow_mul,← pow_mul,
    Nat.mul_comm m i,Nat.mul_comm m j]

theorem node_orthogonal (hp : 0 < M) (hi : i < M) (hj : j < M) :
    ∑ m ∈ range M, mode (node M m) i j = if i = j then (M:ℂ) else 0 := by
  have hn := node_root hp
  have hu := hn.norm'_eq_one hp.ne'
  by_cases he : i = j
  · subst j
    simp only [mode_diag (node_norm hp _),sum_const,card_range,nsmul_eq_mul,mul_one,ite_true]
  have h : mode (omega M) i j ≠ 1 := by
    intro h
    apply he
    apply hn.pow_inj hi hj
    have ht := congrArg (fun z => z * omega M ^ j) h
    simp only [mode,mul_assoc,one_mul] at ht
    rw [mul_comm (conj _),Complex.mul_conj',norm_pow,hu,one_pow,Complex.ofReal_one,
      one_pow,mul_one] at ht
    exact ht
  have hr : (mode (omega M) i j)^M = 1 := by
    rw [mode,mul_pow,← map_pow,← pow_mul,← pow_mul,Nat.mul_comm i M,Nat.mul_comm j M,
      pow_mul,pow_mul,hn.pow_eq_one,one_pow,one_pow,map_one,mul_one]
  simp only [mode_node,ite_eq_right he,geom_sum_eq h,hr,sub_self,zero_div]

theorem cardWeight_nn (M : ℕ) (z a : ℂ) : 0 ≤ cardWeight M z a := by
  unfold cardWeight
  positivity

theorem geom_sq (M : ℕ) (z a : ℂ) :
    (↑(‖geom M z a‖^2 : ℝ) : ℂ) =
      ∑ i ∈ range M, ∑ j ∈ range M, mode z i j * mode a j i := by
  rw [Complex.ofReal_pow,← Complex.mul_conj',geom,map_sum,sum_mul]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun j _ => ?_
  simp only [mode,mul_pow,map_pow,map_mul,starRingEnd_self_apply]
  ring

theorem cardWeight_mass (hp : 0 < M) (hz : ‖z‖ = 1) :
    ∑ m ∈ range M, cardWeight M z (node M m) = 1 := by
  unfold cardWeight
  simp only [div_eq_mul_inv,← sum_mul]
  rw [← div_eq_mul_inv,div_eq_one_iff_eq (by positivity)]
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_sum,geom_sq]
  rw [Complex.ofReal_pow,Complex.ofReal_natCast]
  rw [sum_comm]
  have hh (i : ℕ) (hi : i ∈ range M) :
      ∑ m ∈ range M, ∑ j ∈ range M, mode z i j * mode (node M m) j i = (M:ℂ) := by
    rw [sum_comm]
    simp_rw [← mul_sum]
    rw [sum_eq_single_of_mem i hi]
    · rw [node_orthogonal hp (mem_range.mp hi) (mem_range.mp hi),ite_eq_left rfl,
        mode_diag hz,one_mul]
    · intro j hj hji
      rw [node_orthogonal hp (mem_range.mp hj) (mem_range.mp hi),ite_eq_right hji,mul_zero]
  rw [sum_congr rfl hh,sum_const,card_range,nsmul_eq_mul,sq]

theorem geom_chord (M : ℕ) (hz : ‖z‖ = 1) (ha : ‖a‖ = 1) :
    ‖geom M z a‖ * ‖z-a‖ ≤ 2 := by
  have he : ‖z-a‖ = ‖z * conj a - 1‖ := by
    rw [← show ‖(z-a)*conj a‖ = ‖z-a‖ by rw [norm_mul,Complex.norm_conj,ha,mul_one],
      sub_mul,Complex.mul_conj',ha,Complex.ofReal_one,one_pow]
  rw [he,← norm_mul,geom,geom_sum_mul]
  apply (norm_sub_le ..).trans
  simp [hz,ha]
  norm_num

theorem cardWeight_chord (hp : 0 < M) (hz : ‖z‖ = 1) :
    ∑ m ∈ range M, cardWeight M z (node M m) * ‖z-node M m‖^2 ≤ 4/M := by
  apply le_trans (b := ∑ _m ∈ range M, (4:ℝ)/(M:ℝ)^2)
  · refine sum_le_sum fun m _ => ?_
    rw [cardWeight,div_mul_eq_mul_div,← mul_pow]
    exact div_le_div_of_nonneg_right ((pow_le_pow_left₀ (by positivity)
      (geom_chord M hz (node_norm hp m)) 2).trans_eq (by norm_num)) (sq_nonneg _)
  · rw [sum_const,card_range,nsmul_eq_mul]
    exact le_of_eq (by field_simp)

end
end EHWindow
