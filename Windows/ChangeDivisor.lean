module

public import Windows.TruncPhi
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
variable {u v : ℕ}

/-! # The complementary divisor on the short k range -/

def inside (Q : ℝ) (k j v : ℕ) :=
  Q*j/(2*k) < (v:ℝ) ∧ (v:ℝ) ≤ Q*j/k

def slope (Q : ℝ) (k j v : ℕ) := if inside Q k j v then (v:ℝ)/j else 0

def piece (Q : ℝ) (k j ℓ u v : ℕ) :=
  if j*ℓ ∣ u then (mu k * (mu ℓ / ℓ)) * slope Q k j v else 0

def nearSum (Q : ℝ) (P u v : ℕ) :=
  ∑ k ∈ firstK (P^3), ∑ j ∈ firstK (2*k*P), ∑ l ∈ firstK (P^3), piece Q k j l u v

theorem inside_iff (hk : 0 < k) (hj : 0 < j) (hd : 0 < d) (hu : u = j*d) :
    inside Q k j u ↔ d ∈ active Q k := by
  rw [mem_active,mem_band,inside,hu,Nat.cast_mul,Nat.cast_mul]
  have h₁ : 0 < k*d := by positivity
  rw [div_lt_iff₀ (by positivity),le_div_iff₀ (by positivity)]
  have he : Q*j < (j:ℝ)*d*(2*k) ↔ Q/2 < (k:ℝ)*d := by
    rw [show (j:ℝ)*d*(2*k) = 2*((k:ℝ)*d)*j by ring,mul_lt_mul_iff_left₀ (by positivity)]
    constructor <;> intro h <;> linarith
  rw [he,show (j:ℝ)*d*k = (k:ℝ)*d*j by ring,mul_le_mul_iff_left₀ (by positivity)]
  tauto

theorem j_bound (hP : (u:ℝ) ≤ Q*P) (hd : d ∈ active Q k) (he : u=j*d) :
    j ≤ 2*k*P := by
  have hh := active_lb hd
  have hu : (j:ℝ)*d ≤ Q*P := by rw [he,Nat.cast_mul] at hP; exact hP
  suffices (j:ℝ) ≤ 2*k*P by exact_mod_cast this
  apply le_of_mul_le_mul_right _ (show (0:ℝ)<d by exact_mod_cast active_pos hd)
  linarith [mul_le_mul_of_nonneg_right hh.le (Nat.cast_nonneg P : 0 ≤ (P:ℝ))]

theorem piece_sum (Q : ℝ) (K : ℕ) (hk : 0 < k) (hj : 0 < j)
    (hd : j ∣ u) (ha : u/j ∈ active Q k) :
    ∑ l ∈ firstK K, piece Q k j l u u =
      mu k * (↑(u/j:ℕ):ℝ)*shortRatio K (u/j) := by
  have hi := (inside_iff hk hj (active_pos ha) (Nat.mul_div_cancel' hd).symm).mpr ha
  rw [shortRatio,mul_sum]
  refine sum_congr rfl fun l _ => ?_
  simp only [piece,slope,hi,ite_true,Nat.dvd_div_iff_mul_dvd hd,Nat.cast_div_charZero hd]
  split <;> ring

theorem change_divisor (hu : 0 < u) (hP : (u:ℝ) ≤ Q*P) (hk : 0 < k) :
    ∑ d ∈ active Q k, shortTerm (P^3) k d u =
      ∑ j ∈ firstK (2*k*P), ∑ l ∈ firstK (P^3), piece Q k j l u u := by
  let T := (firstK (2*k*P)).filter fun j => j ∣ u ∧ u/j ∈ active Q k
  have hsub : T ⊆ firstK (2*k*P) := filter_subset ..
  rw [← sum_subset hsub _]
  · unfold shortTerm
    rw [← sum_filter]
    refine sum_bij (fun d _ => u/d) ?_ ?_ ?_ ?_
    · intro d hd
      obtain ⟨hd,hdu⟩ := mem_filter.mp hd
      exact mem_filter.mpr ⟨mem_Icc.mpr
        ⟨Nat.div_pos (Nat.le_of_dvd hu hdu) (active_pos hd),
          j_bound hP hd (Nat.div_mul_cancel hdu).symm⟩,Nat.div_dvd_of_dvd hdu,
        by rwa [Nat.div_div_self hdu hu.ne']⟩
    · intro a ha b hb he
      exact (Nat.div_div_self (mem_filter.mp ha).2 hu.ne').symm.trans
        ((congrArg (u / ·) he).trans (Nat.div_div_self (mem_filter.mp hb).2 hu.ne'))
    · intro j hj
      obtain ⟨_,hju,ha⟩ := mem_filter.mp hj
      exact ⟨_,mem_filter.mpr ⟨ha,Nat.div_dvd_of_dvd hju⟩,Nat.div_div_self hju hu.ne'⟩
    · intro d hd
      obtain ⟨hd,hdu⟩ := mem_filter.mp hd
      have hh := Nat.div_div_self hdu hu.ne'
      rw [piece_sum Q _ hk (Nat.div_pos (Nat.le_of_dvd hu hdu) (active_pos hd))
        (Nat.div_dvd_of_dvd hdu) (by rwa [hh]),hh]
  · intro j hj ht
    apply sum_eq_zero
    intro l _
    unfold piece
    split_ifs with h
    · have hju := (dvd_mul_right j l).trans h
      have hp := (mem_Icc.mp hj).1
      have hi : ¬ inside Q k j u := fun hi => ht (mem_filter.mpr ⟨hj,hju,
        (inside_iff hk hp (Nat.div_pos (Nat.le_of_dvd hu hju) hp)
          (Nat.mul_div_cancel' hju).symm).mp hi⟩)
      simp [slope,hi]
    rfl

theorem Level.short_eq (h : Level Q M P H) (hm : m ≤ M) (hn : n ≤ M) :
    shortK Q (P^3) m n = nearSum Q P (delta m n) (delta m n) := by
  rw [shortK,off,nearSum]
  split_ifs with he
  · rw [← he,delta_self]
    simp [piece,slope]
  exact sum_congr rfl fun _ hk =>
    change_divisor (delta_pos he) ((Nat.cast_le.mpr (delta_le hm hn)).trans h.short)
      (mem_Icc.mp hk).1

def approxK (Q : ℝ) (P H : ℕ) : Kernel := fun m n =>
  nearSum Q P (delta m n) (delta (anchor H m) (anchor H n))

theorem approx_symm (Q : ℝ) (P H m n : ℕ) :
    approxK Q P H m n = approxK Q P H n m := by
  rw [approxK,approxK,delta_comm m n,delta_comm (anchor H m) (anchor H n)]

theorem piece_zero (hf : BlockZero (cap P) H f) (i n v : ℕ) (hk : k ∈ firstK (P^3))
    (hj : j ∈ firstK (2*k*P)) (hl : ℓ ∈ firstK (P^3)) :
    ∑ m ∈ block H i, (piece Q k j ℓ (delta m n) v:ℂ) * f m * conj (g n) = 0 := by
  have hc : j*ℓ ≤ cap P := by
    refine (Nat.mul_le_mul (mem_Icc.mp hj).2 (mem_Icc.mp hl).2).trans ?_
    have he := Nat.mul_le_mul_right P (Nat.mul_le_mul_left 2 (mem_Icc.mp hk).2)
    exact (Nat.mul_le_mul_right _ he).trans_eq (by unfold cap; ring)
  have he := hf.progression (Nat.mul_pos (mem_Icc.mp hj).1 (mem_Icc.mp hl).1) hc i n
  let c := ((mu k * (mu ℓ / ℓ)) * slope Q k j v : ℝ)
  rw [← show (c:ℂ) * (∑ m ∈ block H i, f m *
    (if j*ℓ ∣ delta m n then (1:ℂ) else 0)) * conj (g n) = 0 by rw [he,mul_zero,zero_mul],
    mul_sum,sum_mul]
  exact sum_congr rfl fun _ _ => by unfold piece; split <;> simp [c]

theorem approx_zero (h : Level Q M P H) (hf : BlockZero (cap P) H f) (g : ℕ → ℂ) :
    form M (approxK Q P H) f g = 0 := by
  rw [form,sum_comm]
  apply sum_eq_zero
  intro n _
  rw [sum_blocks h.dvd]
  apply sum_eq_zero
  intro i _
  simp only [approxK,nearSum,Complex.ofReal_sum,sum_mul]
  rw [sum_comm]
  apply sum_eq_zero
  intro k hk
  rw [sum_comm]
  apply sum_eq_zero
  intro j hj
  rw [sum_comm]
  apply sum_eq_zero
  intro l hl
  refine Eq.trans (sum_congr rfl (fun m hm => ?_))
    (piece_zero (Q:=Q) (g:=g) hf i n (delta (i*H) (anchor H n)) hk hj hl)
  rw [anchor_eq hm]

end Sieve

end
end EHWindow
