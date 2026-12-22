module

public import Windows.Spectral
import AffineGRH.New.Main

/-! # Critical line input, isolated from the counting argument -/

noncomputable section
namespace EHWindow
@[expose] public section

theorem on_line {q : ℕ} [NeZero q] {χ : DC q} {ρ : ℂ} (h : NontrivialZero χ ρ) :
    ρ.re = 1/2 := by
  apply New.zeros_on_line New.grh q χ ρ h.2.1 h.2.2
  rw [← dirL_eq χ]
  exact h.1

end
end EHWindow
