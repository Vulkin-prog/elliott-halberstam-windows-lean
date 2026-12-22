module

public import Windows.Bulk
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


variable {V : ℕ → ℝ}

theorem factor_two (hL : (1:ℝ) ≤ L) (hf : 2+|t| ≤ (L:ℝ)^(B+1)) :
    (2+|t|)*L ≤ (L:ℝ)^(B+2) := by
  rw [show B+2=B+1+1 by ring,Real.rpow_add_one (by linarith)]
  exact mul_le_mul_of_nonneg_right hf (by positivity)

theorem factor_six (hL : (8000:ℝ) ≤ L) :
    (L:ℝ)^4 * (4000*L) ≤ (L:ℝ)^(6:ℝ) ∧ 2*(4000*L) ≤ (L:ℝ)^(2:ℝ) := by
  rw [Real.rpow_ofNat,Real.rpow_two]
  have he : 8000*(L:ℝ) ≤ (L:ℝ)^2 := by nlinarith
  exact ⟨le_trans (mul_le_mul_of_nonneg_left (by nlinarith : 4000*(L:ℝ) ≤ (L:ℝ)^2)
    (pow_nonneg (Nat.cast_nonneg L) 4)) (le_of_eq (by ring)),by nlinarith⟩

theorem variation_early (hb : Admissible b) (A : ℝ) (hB : 0 < B) :
    ∀ᶠ L : ℕ in atTop, ∀ t ∈ Grid L B, ∀ n : ℕ, 0 < n → (n:ℝ) ≤ bulk b L →
      (n:ℝ) * variation b L t n * ((L:ℝ)^4 * (4000*L)) ≤ X L * (L:ℝ)^(-A) := by
  filter_upwards [variation_small hb (A+6+(B+1)),grid_factor B hB,eventually_real 8000]
    with L he hf hl t ht n hn h
  have hp : (0:ℝ) < L := by linarith
  have hx := X_pos L
  have hv := he t n hn h
  rw [mul_comm (2+|t|),← mul_assoc] at hv
  exact power_absorb hx.le hp (hv.trans (power_absorb hx.le hp le_rfl (by positivity)
    (hf t ht))) (by positivity) (factor_six hl).1

theorem variation_singleton (hb : Admissible b) (A : ℝ) (hB : 0 < B) :
    ∀ᶠ L : ℕ in atTop, ∀ t ∈ Grid L B, ∀ n : ℕ, 0 < n →
      Q b L * variation b L t n * (2*(4000*L)) ≤ X L * (L:ℝ)^(-A) := by
  filter_upwards [variation_zero hb,grid_factor B hB,gap_saving (A+2+(B+2)),
    eventually_real 8000] with L he hf hg hl t ht n hn
  have hp : (0:ℝ) < L := by linarith
  have hx := X_pos L
  have hv := mul_le_mul_of_nonneg_left (he t n hn) (Q_pos b L).le
  rw [← mul_assoc,Q_budget] at hv
  have hh := hv.trans (power_absorb hx.le hp (mul_le_mul_of_nonneg_left hg hx.le)
    (by positivity) (factor_two (by linarith) (hf t ht)))
  exact power_absorb hx.le hp hh (by positivity) (factor_six hl).2

theorem variation_budget (hb : Admissible b) (h : ForwardRange b θ V)
    (A : ℝ) (hB : 0 < B) :
    ∀ᶠ L : ℕ in atTop, ∀ t ∈ Grid L B, ∀ n ∈ cut L,
      (∑ q ∈ moduli (V L), prefixMax n q) * variation b L t n ≤ X L * (L:ℝ)^(-A) := by
  filter_upwards [variation_early hb (A+1) hB,variation_singleton hb (A+1) hB,
    bulk_prefix hb h (A+(B+2)),variation_one hb,grid_factor B hB,h.small,h.nonneg,eventually_real 2]
    with L he hs hk ho hf hv hv' hl t ht n hn
  obtain ⟨hn',hn''⟩ := mem_moduli.mp hn
  have hp : (0:ℝ) < L := by linarith
  have hx := X_pos L
  have hm := variation_nn b L t n
  rcases le_total (bulk b L) (n:ℝ) with h₀|h₀
  · apply (mul_le_mul_of_nonneg_right (hk _ h₀) hm).trans
    rw [mul_right_comm]
    apply (mul_le_mul_of_nonneg_right (ho t n hn') (by positivity)).trans
    rw [mul_right_comm]
    exact power_absorb hx.le hp le_rfl (by positivity) (factor_two (by linarith) (hf t ht))
  · have hh := prefix_sum_trivial hl (Nat.cast_nonneg n) hn'' hv' (hv.trans (Q_le_X hb _))
    apply (mul_le_mul_of_nonneg_right hh hm).trans
    rw [add_mul,add_mul,mul_assoc (n:ℝ),mul_assoc (V L),mul_right_comm (n:ℝ),mul_right_comm (V L)]
    apply rpow_two_terms hx.le hl (he t ht n hn' h₀)
    exact le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hv hm)
      (by positivity)) (hs t ht n hn')

end
end EHWindow
