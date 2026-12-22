module

public import ProofNotes.AbsoluteLoss
public import Windows.Distinct
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open Finset Filter
open scoped Real Classical ComplexConjugate Topology
noncomputable section
namespace EHWindow.Short
@[expose] public section

open Mix
variable {q : ℕ} {b θ : ℝ}

/-! The unnumbered absolute-value assertion just after (1.4) concerns
the off-diagonal over *all* conductors, before the exclusions in §2. -/

def pairAbsoluteAt (b : ℝ) (L : ℕ) (t : ℝ) (a : UnitClass q) : ℝ :=
  (∑ χ ∈ prim q, ∑ ψ ∈ (prim q).erase χ,
    ‖phased b L t a χ * conj (phased b L t a ψ)‖) / φ q

def pairAbsolute (b : ℝ) (L : ℕ) (t : ℝ) (a : ∀ q : ℕ, UnitClass q) : ℝ :=
  ∑ q ∈ moduli (Q b L), pairAbsoluteAt b L t (a q)

private def extractPair (x : Slots 1 → DC q) : (_χ : DC q) × DC q :=
  ⟨x (.inl 0),x (.inr 0)⟩

private theorem extract_inj : Function.Injective (extractPair (q:=q)) := by
  intro x y he
  have hx := congrArg Sigma.fst he
  have hy := congrArg (fun z : (_χ : DC q) × DC q => (z.2 : DC q)) he
  funext i
  cases i with
  | inl i => rw [Subsingleton.elim i (0 : Fin 1)]; exact hx
  | inr i => rw [Subsingleton.elim i (0 : Fin 1)]; exact hy

theorem upper_pairs (hb : Admissible b) (α : ℝ) (ht : θ < 1) :
    ∀ᶠ L : ℕ in atTop, ∀ t : ℝ, ∀ a : ∀ q : ℕ, UnitClass q,
      Mix.mass 1 α θ b L t a ≤ pairAbsolute b L t a := by
  filter_upwards [tuples_distinct hb α ht 1] with L hd t a
  have hu : upper b L ⊆ moduli (Q b L) := fun q hq =>
    mem_moduli.mpr (Sieve.mem_band.mp (mem_inter.mp hq).1).1
  unfold Mix.mass pairAbsolute
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg hu (fun q _ _ =>
    div_nonneg (sum_nonneg fun _ _ => sum_nonneg fun _ _ => norm_nonneg _) (φ_nn _)))
  refine sum_le_sum fun q hq => ?_
  unfold massAt
  apply div_le_div_of_nonneg_right _ (φ_nn _)
  rw [sum_sigma']
  apply sum_le_sum_of_injOn extractPair extract_inj.injOn
  · intro p hp
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hp
    have hm := (mem_kept.mp hx).1
    exact mem_sigma.mpr ⟨mem_prim.mpr (hm _),mem_erase.mpr
      ⟨fun h => Sum.inr_ne_inl ((hd _ (hu hq) _ hx).1 h),mem_prim.mpr (hm _)⟩⟩
  · intro x _
    simp only [tupleWeight,Fintype.prod_sum_type,Fin.prod_univ_one,entry,
      Sum.elim_inl,Sum.elim_inr,extractPair,le_refl]
  · exact fun _ _ _ => norm_nonneg _

/-- The lower bound in §1 applies to the actual sum over two different
    primitive characters, with an arbitrary class at each modulus. -/
theorem absolute_pairs (hb : Admissible b) :
    ∃ c : ℝ, 0 < c ∧ ∀ B : ℝ, ∀ᶠ L : ℕ in atTop, ∀ t : ℝ, |t| ≤ (L:ℝ)^B →
      ∀ a : ∀ q : ℕ, UnitClass q, c*Q b L^2*Real.sqrt L ≤ pairAbsolute b L t a := by
  obtain ⟨c,hc,h⟩ := Direct.mass_lower hb (r:=1) one_pos
  refine ⟨c,hc,fun B => ?_⟩
  filter_upwards [h (1/4) (1/2) (by norm_num) (by norm_num) B,
    upper_pairs hb (1/4) (θ:=1/2) (by norm_num)] with L h₁ h₂ t ht a
  apply le_trans _ (h₂ t a)
  simpa only [Nat.cast_one, Nat.mul_one,Real.sqrt_eq_rpow] using h₁ _ ht a


theorem no_absolute_pairs (hb : Admissible b) (z : ℕ → ℝ → ∀ q : ℕ, UnitClass q) :
    ¬ GridEstimate X (fun L t => pairAbsolute b L t (z L t)) := by
  intro h
  apply no_absolute_test hb (r:=1) one_pos (α:=1/4) (θ:=1/2) (by norm_num) (by norm_num) z
  intro A B hA hB
  obtain ⟨C,hC,hc⟩ := h A B hA hB
  refine ⟨C,hC,?_⟩
  filter_upwards [hc,upper_pairs hb (1/4) (θ:=1/2) (by norm_num)] with L hL hp t ht
  rw [pow_one]
  exact (hp t _).trans (hL t ht)

end
end EHWindow.Short
