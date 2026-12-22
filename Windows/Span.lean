module

public import Windows.SieveLevel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open Finset Filter
open scoped Real Classical ComplexConjugate Topology
noncomputable section
namespace EHWindow
@[expose] public section

namespace Sieve

/-! # The subspace in §11 as a span

The coefficient presentation in the proof and the span of the individual
restricted phases in the public statement give the same projection.
-/

theorem span_space (D : ℕ) (s : Finset ℕ) :
    Submodule.span ℂ ((fun x => restrictTo s (tone x)) '' (spectrum D : Set ℚ)) =
      space D s := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro v ⟨x,hx,rfl⟩
    exact tone_mem s hx
  · intro v hv
    obtain ⟨b,hb⟩ := hv
    have he : v = ∑ x ∈ spectrum D, b x • restrictTo s (tone x) := by
      ext n
      rw [hb]
      simp only [synth,id_eq,WithLp.ofLp_sum,Finset.sum_apply,
        PiLp.smul_apply,restrictTo,smul_eq_mul]
    rw [he]
    exact Submodule.sum_mem _ (fun x hx => Submodule.smul_mem _ _
      (Submodule.subset_span (Set.mem_image_of_mem _ hx)))

theorem projected_span (P H : ℕ) (f : ℕ → ℂ) :
    (fun n : ℕ =>
      let s := block H (idx H n)
      let E := Submodule.span ℂ
        ((fun x => restrictTo s (tone x)) '' (spectrum (cap P) : Set ℚ))
      if hn : n ∈ s then E.starProjection (restrictTo s f) ⟨n,hn⟩ else 0) =
    projectP P H f := by
  funext n
  dsimp only
  rw [span_space]
  rfl

end Sieve

end
end EHWindow
