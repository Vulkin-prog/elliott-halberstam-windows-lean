module

public import ProofNotes.Change
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open Finset Filter
open scoped Real Classical ComplexConjugate Topology
noncomputable section
namespace EHWindow.Short
@[expose] public section

open Complex (I)
variable {b t H : ℝ} {q L : ℕ} {χ : DC q} {ρ : ℂ}

/-! # All complete even moments are stable on every subset of moduli

Use a two-term inequality for powers. This part needs no pointwise
bound at all for the old or the new Fourier maximum. -/

variable {S : ℕ → Finset ℕ} {r : ℕ}

def complete (H b : ℝ) (S : ℕ → Finset ℕ) (r : ℕ) :=
  Saves (fun L => X L^r) (fun L t => ∑ q ∈ S L, peak H b L t q ^ (2*r) / φ q)

theorem power_le {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (n : ℕ) :
    x^n ≤ 2^n * (y^n + |x-y|^n) := by
  have ha := le_abs_self (x-y)
  rcases le_total y |x-y| with h|h
  · apply (pow_le_pow_left₀ hx (by linarith : x ≤ 2*|x-y|) n).trans
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (by positivity)) (by positivity)
  apply (pow_le_pow_left₀ hx (by linarith : x ≤ 2*y) n).trans
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) (by positivity)

theorem power_saves {f g : ℕ → ℝ → ℕ → ℝ} (hf : ∀ L t q, 0 ≤ f L t q)
    (hg : ∀ L t q, 0 ≤ g L t q)
    (hd : Saves (fun L => X L^r)
      (fun L t => ∑ q ∈ S L, |f L t q - g L t q|^(2*r) / φ q))
    (h : Saves (fun L => X L^r) (fun L t => ∑ q ∈ S L, g L t q^(2*r) / φ q)) :
    Saves (fun L => X L^r) (fun L t => ∑ q ∈ S L, f L t q^(2*r) / φ q) := by
  apply ((h.add hd (Eventually.of_forall fun L => pow_nonneg (X_pos L).le r)).poly 1).mono
  intro B _
  filter_upwards [eventually_real (2^(2*r))] with L he t _
  rw [Real.rpow_one,← sum_add_distrib,Finset.sum_mul]
  refine sum_le_sum fun q _ => ?_
  rw [← add_div,div_mul_eq_mul_div,mul_comm _ (L:ℝ)]
  apply div_le_div_of_nonneg_right _ (φ_nn q)
  exact (power_le (hf L t q) (hg L t q) _).trans
    (mul_le_mul_of_nonneg_right he (add_nonneg (pow_nonneg (hg ..) _) (by positivity)))

theorem Stable.power_difference (h : Stable b H) (hb : Admissible b)
    (hs : ∀ L, S L ⊆ moduli (Q b L)) (hr : 0 < r) :
    Saves (fun L => X L^r)
      (fun L t => ∑ q ∈ S L, |Pmax b L t q - peak H b L t q|^(2*r) / φ q) := by
  intro A B _
  let u := (A+4)/((2*r:ℕ):ℝ)
  filter_upwards [h.close u B,eventually_real 2] with L hL he t ht
  have hl : 0 < (L:ℝ) := by linarith
  have hx := root_pos L
  let c := (root L * (L:ℝ)^(-u))^(2*r)
  have hc : 0 ≤ c := by unfold c; positivity
  calc
    _ ≤ ∑ q ∈ S L, c*(1/φ q) := by
      refine sum_le_sum fun q hq => ?_
      rw [mul_one_div]
      exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _)
        (hL t ht q (hs _ hq)) _) (φ_nn _)
    _ ≤ c * (L:ℝ)^4 := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left
        (φ_sum_poly he ((hs L).trans (moduli_mono (Q_le_X hb _)))) hc
    _ = _ := by
      unfold c
      rw [mul_pow,pow_mul (root L),root_sq,← Real.rpow_mul_natCast hl.le,mul_assoc,
        ← Real.rpow_natCast (L:ℝ) 4,← Real.rpow_add hl]
      have hp : (↑(2*r:ℕ):ℝ) ≠ 0 := by positivity
      rw [neg_mul,show u * (↑(2*r:ℕ):ℝ) = A+4 by exact div_mul_cancel₀ _ hp]
      congr 2
      norm_num

theorem Stable.complete_iff (h : Stable b H) (hb : Admissible b)
    (hs : ∀ L, S L ⊆ moduli (Q b L)) (hr : 0 < r) :
    completeTest b S r ↔ complete H b S r := by
  have he := h.power_difference hb hs hr
  constructor
  · apply power_saves (peak_nn H b) (Pmax_nn b) _
    simpa only [abs_sub_comm (peak H b _ _ _)] using he
  exact power_saves (Pmax_nn b) (peak_nn H b) he

end
end EHWindow.Short
