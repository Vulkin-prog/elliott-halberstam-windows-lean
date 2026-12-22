module

public import Direct.Origin
public import Direct.Heights
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open Finset Filter
open scoped Real Classical ComplexConjugate Topology
noncomputable section
namespace EHWindow.Direct
@[expose] public section

open MeasureTheory
open Complex (I)
open scoped ArithmeticFunction
open Zeta23 ThmE DirichletCharacter
variable {b t a u R C : ℝ} {q n L : ℕ} {χ : DC q} {s z : ℂ}
variable [NeZero q]


/-! # All zeros in the enlarged rectangle

Nontrivial zeros are counted on a half-open height band. At a good
height neither horizontal side contains a zero. The origin may contribute
one additional point, and it is far from both vertical sides. -/

def box (R : ℝ) := Complex.Rectangle (line left (-R)) (line cLine R)

theorem mem_box (hR : 0 ≤ R) : s ∈ box R ↔
    (left ≤ s.re ∧ s.re ≤ cLine) ∧ -R ≤ s.im ∧ s.im ≤ R := by
  simp only [box,Complex.Rectangle,Complex.mem_reProdIm,line_re,line_im,
    Set.uIcc_of_le left_lt.le, Set.uIcc_of_le (neg_le_self hR),Set.mem_Icc]

theorem box_one (hR : 0 < R) : box R ∈ 𝓝 (1:ℂ) := by
  rw [box,rectangle_mem_nhds_iff,Complex.mem_reProdIm,line_re,line_re,line_im,line_im,
    Set.uIoo_of_le left_lt.le, Set.uIoo_of_le (neg_le_self hR.le), Complex.one_re,
    Complex.one_im]
  exact ⟨⟨by norm_num [left],cLine_gt⟩,neg_lt_zero.mpr hR,hR⟩

def roots (hχ : χ.IsPrimitive) (R : ℝ) : Finset ℂ :=
  if χ.LFunction 0 = 0 then insert 0 (boxZero hχ R) else boxZero hχ R

theorem mem_roots (hχ : χ.IsPrimitive) : s ∈ roots hχ R ↔
    (s=0 ∧ χ.LFunction 0 = 0) ∨ s ∈ boxZero hχ R := by
  by_cases h : χ.LFunction 0 = 0 <;> simp [roots,h]

theorem inside (hχ : χ.IsPrimitive) (hR : 0 ≤ R) :
    (roots hχ R : Set ℂ) ⊆ box R := by
  intro s hs
  rw [mem_box hR]
  rcases (mem_roots hχ).mp hs with ⟨rfl,_⟩|h
  · simp only [Complex.zero_re,Complex.zero_im]
    exact ⟨⟨by norm_num [left],by linarith [cLine_gt]⟩,neg_nonpos.mpr hR,hR⟩
  obtain ⟨hz,hl,hr⟩ := (mem_boxZero hχ).mp h
  exact ⟨⟨by unfold left; linarith [hz.2.1],by linarith [hz.2.2,cLine_gt]⟩,hl.le,hr⟩

theorem zeros_in_box (hχ : χ.IsPrimitive) (hR : 0 < R) (hr : Clear χ R)
    (hs : s ∈ box R) (hp : s ∉ poles q) :
    χ.LFunction s = 0 ↔ s ∈ roots hχ R := by
  obtain ⟨⟨hl,hu⟩,hl',hu'⟩ := (mem_box hR.le).mp hs
  rw [mem_roots,mem_boxZero]
  constructor
  · intro h
    by_cases h0 : s = 0
    · exact .inl ⟨h0,h0 ▸ h⟩
    have ha : 0 < s.re := lt_of_not_ge (fun he => outside hχ hl he h0 h)
    refine .inr ⟨(zero_iff hχ ha hp).mp h,hl'.lt_of_ne ?_,hu'⟩
    intro e
    exact hr s (by rw [← e,abs_neg,abs_of_pos hR]) hl hu h
  · rintro (⟨rfl,h⟩|⟨h,_⟩)
    · exact h
    · exact (zero_iff hχ h.2.1 hp).mpr h

theorem clearBorder (hχ : χ.IsPrimitive) (hR : 0 < R) (hr : Clear χ R) :
    ∀ s ∈ RectangleBorder (line left (-R)) (line cLine R), χ.LFunction s ≠ 0 := by
  intro s hs
  have hm : s ∈ box R := rectangleBorder_subset_rectangle _ _ hs
  have hu := (mem_box hR.le).mp hm
  have ha : s.im = -R ∨ s.re = left ∨ s.im = R ∨ s.re = cLine := by
    simp only [RectangleBorder,Set.mem_union,Complex.mem_reProdIm,Set.mem_singleton_iff,
      line_im,line_re] at hs
    tauto
  rcases ha with h|h|h|h
  · exact hr s (by rw [h,abs_neg,abs_of_pos hR]) hu.1.1 hu.1.2
  · exact outside hχ h.ge (by rw [h]; norm_num [left])
      (ne_of_apply_ne Complex.re (by rw [h]; norm_num [left]))
  · exact hr s (by rw [h,abs_of_pos hR]) hu.1.1 hu.1.2
  · have hn := h.symm ▸ cLine_gt
    exact χ.LFunction_ne_zero_of_one_le_re
      (.inr (ne_of_apply_ne Complex.re (by rw [h,Complex.one_re];exact cLine_gt.ne'))) hn.le

theorem test_analytic_box (hb : Admissible b) (L : ℕ) (t : ℝ) (hR : 0 < R) :
    AnalyticOnNhd ℂ (test b L t) (box R) := by
  intro s hs
  have h := (mem_box hR.le).mp hs
  apply Complex.analyticAt_iff_eventually_differentiableAt.mpr
  filter_upwards [Complex.continuous_re.continuousAt.eventually
    (Ioo_mem_nhds (show -(1/16:ℝ) < s.re by unfold left at h; linarith [h.1.1])
      (show s.re < 1+1/16 by unfold cLine at h; linarith [h.1.2]))] with z hz
  exact test_d hb L t ⟨hz.1.le,hz.2.le⟩


end
end EHWindow.Direct
