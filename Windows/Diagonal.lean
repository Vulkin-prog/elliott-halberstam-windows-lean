module

public import Windows.Moduli
public import Windows.ZeroBudget
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open Finset Filter
open scoped Real Classical ComplexConjugate Topology
noncomputable section
namespace EHWindow
@[expose] public section

/-! # Lemma 7.2 and removal of the diagonal -/

variable {q L : ℕ} {S : ℕ → Finset ℕ} {b t U : ℝ}

theorem V2_le_of_bound [NeZero q] {H : ℝ} (hz : ∀ χ ∈ prim q, ‖Z b L t χ‖ ≤ H) :
    V2 b L t q / φ q ≤ H^2 := by
  rw [div_le_iff₀ φ_pos,mul_comm]
  refine (sum_le_sum (s := prim q) (fun χ hχ => pow_le_pow_left₀ (norm_nonneg _) (hz χ hχ) 2)).trans ?_
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr card_prim_le) (sq_nonneg _)

/-- The selected moduli need not form a dyadic interval. The bound also
holds for real heights up to half of X. -/
theorem sum_diagonal (hb : Admissible b) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ᶠ L : ℕ in atTop, ∀ {t : ℝ}, |t| ≤ X L / 2 →
      ∀ s ⊆ moduli (X L), ∑ q ∈ s, V2 b L t q / φ q ≤ (s.card:ℝ) * (C * (L:ℝ)^2) := by
  obtain ⟨C,hC,h⟩ := Z_uniform hb
  refine ⟨C^2,one_le_pow₀ hC,?_⟩
  filter_upwards [h] with L hL
  intro t ht s hs
  rw [← mul_pow,← nsmul_eq_mul,← sum_const]
  refine sum_le_sum fun q hq => ?_
  have := moduli_nz (hs hq)
  exact V2_le_of_bound (fun χ hχ => hL (mem_moduli.mp (hs hq)).2 χ hχ t ht)

def dyadic (b : ℝ) (L : ℕ) (U : ℝ) :=
  (moduli (min (2*U) (Q b L))).filter fun q : ℕ => U < (q:ℝ)

/-- Lemma 7.2. The implicit logarithmic power can be taken to be two. -/
theorem dyadic_second_moment (hb : Admissible b) (B : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ L : ℕ in atTop, ∀ t : ℝ, |t| ≤ (L:ℝ)^B →
      ∀ U : ℝ, 1 ≤ U → U ≤ Q b L →
        ∑ q ∈ dyadic b L U, V2 b L t q / φ q ≤ C * ((U + X L / U) * (L:ℝ)^2) := by
  obtain ⟨C,hC,h⟩ := sum_diagonal hb
  refine ⟨2*C,by linarith,?_⟩
  filter_upwards [h,height_room B] with L hL ht t hty U hU _
  have hx := X_pos L
  have hp : 0 < U := by linarith
  have hf : dyadic b L U ⊆ moduli (min (2*U) (Q b L)) := filter_subset ..
  have hu := moduli_size (U := 2*U) (by positivity) (hf.trans (moduli_mono (min_le_left ..)))
  have hs := hf.trans (moduli_mono ((min_le_right ..).trans (Q_le_X hb L)))
  refine (hL (hty.trans ht) _ hs).trans ?_
  have hc : 0 ≤ C := by linarith
  calc
    _ ≤ 2*(U + X L / U) * (C * (L:ℝ)^2) := by
      exact mul_le_mul_of_nonneg_right (by linarith [div_pos hx hp]) (by positivity)
    _ = _ := by ring

def pairTest (b : ℝ) (S : ℕ → Finset ℕ) : Prop :=
  Saves X (fun L t => ∑ q ∈ S L, pairMax b L t q / φ q)

def squareTest (b : ℝ) (S : ℕ → Finset ℕ) : Prop :=
  Saves X (fun L t => ∑ q ∈ S L, Pmax b L t q ^ 2 / φ q)

theorem diagonal_saves (hb : Admissible b) (hs : ∀ᶠ L in atTop, S L ⊆ moduli (Q b L)) :
    Saves X (fun L t => ∑ q ∈ S L, V2 b L t q / φ q) := by
  obtain ⟨C,hC,h⟩ := sum_diagonal hb
  intro A B _
  filter_upwards [h,hs,R_saving hb C 2 A,height_room B,eventually_gt_atTop 0]
    with L hL hs' hR ht h0 t hty
  have hsub := hs'.trans (moduli_mono (Q_le_X hb L))
  have hs'' := moduli_size (Q_pos b L).le hs'
  rw [Real.rpow_two] at hR
  have hc : 0 ≤ C := by linarith
  exact (hL ((grid_bound h0 hty).trans ht) _ hsub).trans
    ((mul_le_mul_of_nonneg_right (hs''.trans (Q_le_R _ _)) (by positivity)).trans hR)

/-- The equivalence applies on any subset of the range. -/
theorem pair_iff_square (hb : Admissible b) (hs : ∀ᶠ L in atTop, S L ⊆ moduli (Q b L)) :
    pairTest b S ↔ squareTest b S := by
  have hd := diagonal_saves hb hs
  have hx := Eventually.of_forall (fun L => (X_pos L).le) (f := atTop)
  constructor
  · intro h
    apply ((show Saves _ _ from h).add hd hx).mono
    intro B _
    exact Eventually.of_forall fun L t _ => by
      rw [← sum_add_distrib]
      refine sum_le_sum fun q _ => ?_
      rw [← add_div]
      exact div_le_div_of_nonneg_right (by linarith [(abs_le.mp (pair_close b L t q)).1]) (φ_nn q)
  · intro h
    apply ((show Saves _ _ from h).add hd hx).mono
    intro B _
    exact Eventually.of_forall fun L t _ => by
      rw [← sum_add_distrib]
      refine sum_le_sum fun q _ => ?_
      rw [← add_div]
      exact div_le_div_of_nonneg_right (by linarith [(abs_le.mp (pair_close b L t q)).2]) (φ_nn q)

end
end EHWindow
