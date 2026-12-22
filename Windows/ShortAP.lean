module

public import Windows.Centred
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open Finset Filter
open scoped Real Classical ComplexConjugate Topology
noncomputable section
namespace EHWindow
@[expose] public section

open scoped ArithmeticFunction
variable {b t x y θ A B k σ : ℝ} {q n L : ℕ}


variable {S : Finset ℕ} [NeZero q]

theorem ap_count (a : UnitClass q) (hy : 0 ≤ y) (hxy : x ≤ y)
    (hs : ∀ n ∈ S, (n:ℝ) ∈ Set.Icc x y) :
    (↑(S.filter fun n : ℕ => a.val = n).card : ℝ) ≤ (y-x)/q + 2 := by
  have hp : (0:ℝ) < q := by exact_mod_cast NeZero.pos q
  have hh : Set.MapsTo (fun n : ℕ => n/q) ↑(S.filter fun n : ℕ => a.val = n)
      ↑(Icc ⌊x/q⌋₊ ⌊y/q⌋₊) := by
    intro n hn
    obtain ⟨hl,hu⟩ := hs n (mem_filter.mp hn).1
    have he : n/q = ⌊(n:ℝ)/q⌋₊ := by rw [Nat.floor_div_natCast,Nat.floor_natCast]
    change n/q ∈ Icc ⌊x/q⌋₊ ⌊y/q⌋₊
    rw [he,mem_Icc]
    exact ⟨Nat.floor_mono (div_le_div_of_nonneg_right hl hp.le),
      Nat.floor_mono (div_le_div_of_nonneg_right hu hp.le)⟩
  have h := Nat.floor_mono (div_le_div_of_nonneg_right hxy hp.le)
  apply (Nat.cast_le.mpr (card_le_card_of_injOn _ hh (ap_inj S a))).trans
  rw [Nat.card_Icc,Nat.cast_sub (h.trans (Nat.le_succ _)),Nat.cast_add_one,sub_div]
  linarith [Nat.floor_le (div_nonneg hy hp.le),Nat.sub_one_lt_floor (x/(q:ℝ))]

theorem ap_Λ (a : UnitClass q) (hy : 0 ≤ y) (hxy : x ≤ y)
    (hs : ∀ n ∈ S, (n:ℝ) ∈ Set.Icc x y) (hc : S ⊆ cut L) :
    ∑ n ∈ S, mark a n * Λ n ≤ ((y-x)/q + 2)*(1000*L) := by
  rw [mark_sum]
  apply (sum_le_sum (fun n hn => cut_Λ (hc (mem_filter.mp hn).1))).trans
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (ap_count a hy hxy hs) (by positivity)

theorem interval_coeff (a : UnitClass q) (hy : 0 ≤ y) (hxy : x ≤ y)
    (hs : ∀ n ∈ S, (n:ℝ) ∈ Set.Icc x y) (hc : S ⊆ cut L) :
    ∑ n ∈ S, |coeff a n| ≤ ((y-x)/φ q + 2)*(4000*L) := by
  have hp := φ_pos (q:=q)
  have he := φ_one_le (q:=q)
  have h0 := ap_Λ (1:UnitClass 1) hy hxy hs hc
  simp only [mark_one,one_mul,Nat.cast_one,div_one] at h0
  have h1 := (ap_Λ a hy hxy hs hc).trans
    (mul_le_mul_of_nonneg_right (add_le_add (div_le_div_of_nonneg_left
      (sub_nonneg.mpr hxy) hp (φ_le q)) le_rfl) (by positivity))
  apply (sum_le_sum (fun n _ => coeff_abs a n)).trans
  rw [sum_add_distrib,← mul_sum]
  apply (add_le_add h1 (mul_le_mul_of_nonneg_left h0 (by positivity))).trans
  have h2 : (1 / φ q) * (y-x+2) ≤ (y-x)/φ q + 2 := by
    rw [one_div,← div_eq_inv_mul,add_div]
    exact add_le_add le_rfl (div_le_self (by norm_num) he)
  rw [← mul_assoc (1/φ q)]
  apply (add_le_add le_rfl (mul_le_mul_of_nonneg_right h2 (by positivity))).trans
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left (by linarith [Nat.cast_nonneg (α:=ℝ) L])
    (add_nonneg (div_nonneg (sub_nonneg.mpr hxy) hp.le) (by norm_num))

theorem prefix_trivial (hy : 0 ≤ y) (hc : y ≤ ceilingX L) :
    prefixMax y q ≤ (y / φ q + 2)*(4000*L) := by
  apply prefixMax_le.mpr
  intro a
  refine (abs_sum_le_sum_abs ..).trans ?_
  simpa only [sub_zero] using interval_coeff a hy hy
    (fun n hn => ⟨Nat.cast_nonneg n,(mem_moduli.mp hn).2⟩) (moduli_mono hc)

omit [NeZero q] in
theorem prefix_sum_trivial (hL : (2:ℝ) ≤ L) (hy : 0 ≤ y) (hc : y ≤ ceilingX L)
    (hu : 0 ≤ x) (hx : x ≤ X L) :
    ∑ q ∈ moduli x, prefixMax y q ≤ (y*(L:ℝ)^4 + x*2)*(4000*L) := by
  refine (sum_le_sum (g:=fun q => (y / φ q + 2)*(4000*L)) fun q hq => ?_).trans ?_
  · have := moduli_nz hq
    exact prefix_trivial hy hc
  rw [← sum_mul,sum_add_distrib,sum_const,nsmul_eq_mul]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  refine add_le_add ?_ (mul_le_mul_of_nonneg_right (moduli_size hu (Subset.refl _)) (by norm_num))
  apply le_trans _ (mul_le_mul_of_nonneg_left (φ_sum_poly hL (moduli_mono hx)) hy)
  simp only [mul_sum,← mul_div_assoc,mul_one,le_refl]

end
end EHWindow
