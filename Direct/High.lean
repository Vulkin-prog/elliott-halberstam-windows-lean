module

public import Direct.Dyadic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open Finset Filter
open scoped Real Classical ComplexConjugate Topology
noncomputable section
namespace EHWindow.Direct
@[expose] public section

open scoped ArithmeticFunction
open DirichletCharacter
variable {b t x y θ A B k σ : ℝ} {q n L r : ℕ} {χ : DC q}
variable {V : ℕ → ℝ} {S : ℕ → Finset ℕ}

/-! # Summing the weighted dyadic estimate above the square root

The same bound with a further factor 1/q suffices for both the
diagonal of Theorem 1.1 and the cost of exclusions in Theorem 2.1.
-/

theorem root_one (L : ℕ) : 1 ≤ root L := Real.one_le_sqrt.mpr (X_one L)

theorem root_low (hb : Admissible b) (L : ℕ) : root L ≤ low b L := by
  rw [root,Real.sqrt_eq_rpow,low]
  exact Real.rpow_le_rpow_of_exponent_le (X_one L) (by linarith [hb.d_pos])

def energy (b : ℝ) (L : ℕ) (t : ℝ) (q : ℕ) : ℝ := V2 b L t q / φ q / q

theorem energy_nn (b : ℝ) (L : ℕ) (t : ℝ) (q : ℕ) : 0 ≤ energy b L t q :=
  div_nonneg (div_nonneg (V2_nn ..) (φ_nn _)) (Nat.cast_nonneg _)

theorem double_energy {C : ℝ} (hc : 0 < C)
    (hd : ∀ U : ℝ, 1 ≤ U → U ≤ Q b L →
      ∑ q ∈ dyadic b L U, V2 b L t q / φ q ≤ C * ((U + X L / U) * (L:ℝ)^2))
    {U : ℝ} (hU : root L ≤ U) {J : Finset ℕ}
    (hs : J ⊆ moduli (Q b L)) (hr : ∀ q ∈ J, U < (q:ℝ) ∧ (q:ℝ) ≤ 2*U) :
    ∑ q ∈ J, energy b L t q ≤ 2*C*(L:ℝ)^2 := by
  rcases J.eq_empty_or_nonempty with h|⟨j,hj⟩
  · rw [h,sum_empty]
    positivity
  have hp := (root_pos L).trans_le hU
  have hQ := ((hr j hj).1.le.trans (mem_moduli.mp (hs hj)).2)
  have he : J ⊆ dyadic b L U := by
    intro q hq
    have hh := mem_moduli.mp (hs hq)
    exact mem_filter.mpr ⟨mem_moduli.mpr ⟨hh.1,le_min (hr q hq).2 hh.2⟩,(hr q hq).1⟩
  have h : X L / U ≤ U := by
    rw [div_le_iff₀ hp,← root_mul]
    exact mul_self_le_mul_self (root_pos L).le hU
  apply le_of_mul_le_mul_left _ hp
  rw [mul_sum]
  calc
    _ ≤ ∑ q ∈ J, V2 b L t q / φ q := by
      refine sum_le_sum fun q hq => ?_
      apply (mul_le_mul_of_nonneg_right (hr q hq).1.le (energy_nn b L t q)).trans_eq
      rw [energy,mul_div_cancel₀ _ (hp.trans (hr q hq).1).ne']
    _ ≤ _ := (sum_le_sum_of_subset_of_nonneg he
      (fun q _ _ => div_nonneg (V2_nn ..) (φ_nn _))).trans
      ((hd U ((root_one L).trans hU) hQ).trans (by
        linarith [mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ C * (L:ℝ)^2)]))

theorem dyadic_cover {f : ℕ → ℝ} {M : ℝ}
    (hd : ∀ U : ℝ, root L ≤ U → ∀ {J : Finset ℕ}, J ⊆ moduli (Q b L) →
      (∀ q ∈ J, U < (q:ℝ) ∧ (q:ℝ) ≤ 2*U) → ∑ q ∈ J, f q ≤ M)
    (k : ℕ) {U : ℝ} (hu : root L ≤ U) {J : Finset ℕ}
    (hs : J ⊆ moduli (Q b L)) (hr : ∀ q ∈ J, U < (q:ℝ) ∧ (q:ℝ) ≤ 2^k*U) :
    ∑ q ∈ J, f q ≤ k*M := by
  induction k generalizing U J with
  | zero =>
    have he : J = ∅ := eq_empty_iff_forall_notMem.mpr fun q hq => by
      have hh := hr q hq
      simp only [pow_zero,one_mul] at hh
      exact hh.1.not_ge hh.2
    simp [he]
  | succ k ih =>
    let P := fun q : ℕ => (q:ℝ) ≤ 2*U
    have h₁ := hd U hu ((filter_subset P _).trans hs)
      (fun q hq => ⟨(hr q (mem_filter.mp hq).1).1,(mem_filter.mp hq).2⟩)
    have h₂ : root L ≤ 2*U := by linarith [root_pos L]
    have h₃ := ih h₂ ((filter_subset (fun q => ¬ P q) _).trans hs) (by
      intro q hq
      obtain ⟨hq,hm⟩ := mem_filter.mp hq
      refine ⟨lt_of_not_ge hm,?_⟩
      exact (hr q hq).2.trans_eq (by rw [pow_succ,mul_assoc]))
    rw [← sum_filter_add_sum_filter_not J P f,Nat.cast_succ,add_mul,one_mul,add_comm]
    exact add_le_add h₃ h₁

theorem high_energy (hb : Admissible b) (B : ℝ) :
    ∀ᶠ L : ℕ in atTop, ∀ t : ℝ, |t| ≤ (L:ℝ)^B → ∀ {J : Finset ℕ},
      J ⊆ moduli (Q b L) → (∀ q ∈ J, root L < (q:ℝ)) →
      ∑ q ∈ J, energy b L t q ≤ (L:ℝ)^4 := by
  obtain ⟨C,hC,h⟩ := dyadic_second_moment hb B
  filter_upwards [h,eventually_real (4*C)] with L he hL t ht J hs hr
  have hx : X L ≤ (2:ℝ)^(2*L) := by
    rw [X,pow_mul,← mul_one (L:ℝ),Real.exp_natCast_mul]
    exact pow_le_pow_left₀ (Real.exp_pos _).le (by linarith [Real.exp_one_lt_three]) _
  have hx' : Q b L ≤ (2:ℝ)^(2*L)*root L :=
    ((Q_le_X hb _).trans hx).trans (le_mul_of_one_le_right (by positivity) (root_one L))
  have hd := dyadic_cover (b:=b) (L:=L) (f:=energy b L t)
    (fun U hu => double_energy hC (he t ht) hu) (2*L) le_rfl hs
    (fun q hq => ⟨hr q hq,(mem_moduli.mp (hs hq)).2.trans hx'⟩)
  apply hd.trans
  push_cast
  linarith [mul_le_mul_of_nonneg_right hL (by positivity : 0 ≤ (L:ℝ)^3)]

end
end EHWindow.Direct
