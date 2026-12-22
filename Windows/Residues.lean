module

public import Windows.DirSeries
public import Windows.Line
public import Zeta23.Analytic.RectangleLogDeriv
import Zeta23.ThmE.SeamL
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open Finset Filter
open scoped Real Classical ComplexConjugate Topology
noncomputable section
namespace EHWindow
@[expose] public section

open MeasureTheory
open Complex (I)
open scoped ArithmeticFunction
variable {b t a u : ℝ} {q n L : ℕ} {χ : DC q} {s : ℂ}


/-! # Residues for a primitive character on a finite rectangle

The moving line is positive. We can work with the uncompleted function
itself and a single possible pole at one. -/

variable [NeZero q] {R : ℝ}

def poles (q : ℕ) : Finset ℂ := if q = 1 then {1} else ∅

omit [NeZero q] in
theorem mem_poles {v : ℂ} : v ∈ poles q ↔ q = 1 ∧ v = 1 := by
  by_cases h : q = 1 <;> simp [poles,h]

theorem regular (hχ : χ.IsPrimitive) (hs : s ∉ poles q) : s ≠ 1 ∨ χ ≠ 1 := by
  by_cases h : s = 1
  · have hn : q ≠ 1 := fun e => hs (mem_poles.mpr ⟨e,h⟩)
    exact .inr (Zeta23.ThmE.ne_one_of_primitive (lt_of_le_of_ne NeZero.one_le (Ne.symm hn)) hχ)
  · exact .inl h

theorem zero_iff (hχ : χ.IsPrimitive) (h₀ : 0 < s.re) (hs : s ∉ poles q) :
    χ.LFunction s = 0 ↔ NontrivialZero χ s := by
  rw [NontrivialZero,dirL_eq]
  refine ⟨fun h => ⟨h,h₀,?_⟩,fun h => h.1⟩
  exact lt_of_not_ge fun h' => χ.LFunction_ne_zero_of_one_le_re (regular hχ hs).symm h' h

theorem off_line_nonzero (hχ : χ.IsPrimitive) (h₀ : 0 < s.re) (hs : s ∉ poles q)
    (h : s.re ≠ 1/2) : χ.LFunction s ≠ 0 :=
  fun hz => h (on_line ((zero_iff hχ h₀ hs).mp hz))

def clearHeight (χ : DC q) (R : ℝ) : Prop :=
  ∀ s : ℂ, |s.im| = R → s.re = 1/2 → χ.LFunction s ≠ 0

def boxZero (hχ : χ.IsPrimitive) (R : ℝ) := (finite_band hχ (-R) R).toFinset

theorem mem_boxZero (hχ : χ.IsPrimitive) : s ∈ boxZero hχ R ↔
    NontrivialZero χ s ∧ -R < s.im ∧ s.im ≤ R := Set.Finite.mem_toFinset _

def box (L : ℕ) (R : ℝ) := Complex.Rectangle (line (edge L) (-R)) (line cLine R)

theorem edge_lt (L : ℕ) : edge L < cLine := by linarith [edge_le L,cLine_gt]

theorem mem_box (hR : 0 ≤ R) : s ∈ box L R ↔
    (edge L ≤ s.re ∧ s.re ≤ cLine) ∧ -R ≤ s.im ∧ s.im ≤ R := by
  simp only [box,Complex.Rectangle,Complex.mem_reProdIm,line_re,line_im,
    Set.uIcc_of_le (edge_lt L).le,Set.uIcc_of_le (neg_le_self hR),Set.mem_Icc]

theorem box_one (L : ℕ) (hR : 0 < R) : box L R ∈ 𝓝 (1:ℂ) := by
  rw [box,rectangle_mem_nhds_iff,Complex.mem_reProdIm,line_re,line_re,line_im,line_im,
    Set.uIoo_of_le (edge_lt L).le, Set.uIoo_of_le (neg_le_self hR.le), Complex.one_re,
    Complex.one_im]
  exact ⟨⟨by linarith [edge_le L],cLine_gt⟩,neg_lt_zero.mpr hR,hR⟩

theorem boxZero_sub (hχ : χ.IsPrimitive) (hR : 0 ≤ R) (L : ℕ) :
    (boxZero hχ R : Set ℂ) ⊆ box L R := by
  intro s hs
  obtain ⟨h,hl,hr⟩ := (mem_boxZero hχ).mp hs
  rw [mem_box hR,on_line h]
  exact ⟨⟨by linarith [edge_le L],by linarith [cLine_gt]⟩,hl.le,hr⟩

theorem box_zeros (hχ : χ.IsPrimitive) (hR : 0 < R) (hr : clearHeight χ R)
    (hs : s ∈ box L R) (hp : s ∉ poles q) : χ.LFunction s = 0 ↔ s ∈ boxZero hχ R := by
  obtain ⟨⟨hl,hu⟩,hl',hu'⟩ := (mem_box hR.le).mp hs
  rw [mem_boxZero,zero_iff hχ ((edge_pos _).trans_le hl) hp]
  refine ⟨fun h => ⟨h,hl'.lt_of_ne ?_,hu'⟩,fun h => h.1⟩
  intro e
  apply hr s (by rw [← e,abs_neg,abs_of_pos hR]) (on_line h)
  exact (zero_iff hχ ((edge_pos _).trans_le hl) hp).mpr h

theorem clearBorder (hχ : χ.IsPrimitive) (hR : 0 < R) (hr : clearHeight χ R)
    (L : ℕ) : ∀ s ∈ RectangleBorder (line (edge L) (-R)) (line cLine R),
      χ.LFunction s ≠ 0 := by
  intro s hs
  have hm : s ∈ box L R := rectangleBorder_subset_rectangle _ _ hs
  have hu := (mem_box hR.le).mp hm
  have ha : s.im = -R ∨ s.re = edge L ∨ s.im = R ∨ s.re = cLine := by
    simp only [RectangleBorder,Set.mem_union,Complex.mem_reProdIm,Set.mem_singleton_iff,
      line_im,line_re] at hs
    tauto
  have hp : s ∉ poles q := by
    intro he
    have := (mem_poles.mp he).2
    subst s
    rw [Complex.one_im,Complex.one_re] at ha
    rcases ha with h|h|h|h <;> linarith [edge_le L,cLine_gt]
  intro hz
  have hc := on_line ((zero_iff hχ ((edge_pos _).trans_le hu.1.1) hp).mp hz)
  refine hr s ?_ hc hz
  rcases ha with h|h|h|h
  · rw [h,abs_neg,abs_of_pos hR]
  · linarith [edge_le L]
  · rw [h,abs_of_pos hR]
  · linarith [cLine_gt]

theorem test_analytic_box (hb : Admissible b) (L : ℕ) (t : ℝ) (hR : 0 < R) :
    AnalyticOnNhd ℂ (test b L t) (box L R) := by
  intro s hs
  have h := (mem_box hR.le).mp hs
  apply Complex.analyticAt_iff_eventually_differentiableAt.mpr
  filter_upwards [Complex.continuous_re.continuousAt.eventually
    (Ioo_mem_nhds (show -(1/16:ℝ) < s.re by linarith [h.1.1,edge_pos L])
      (show s.re < 1+1/16 by unfold cLine at h; linarith [h.1.2]))] with z hz
  exact test_d hb L t ⟨hz.1.le,hz.2.le⟩

theorem pole_limit (χ : DC q) (p : ℂ) (hp : p ∈ poles q) :
    ∃ c : ℂ, c ≠ 0 ∧ Tendsto (fun s => (s-p)^(1:ℕ) * χ.LFunction s) (𝓝[≠] p) (𝓝 c) := by
  obtain ⟨rfl,rfl⟩ := mem_poles.mp hp
  exact ⟨1,one_ne_zero,by simpa only [pow_one,DirichletCharacter.LFunction_modOne_eq] using
    riemannZeta_residue_one⟩

def residueSum (b : ℝ) (L : ℕ) (t : ℝ) (χ : DC q) (S : Finset ℂ) :=
  ∑ ρ ∈ S, (mult χ ρ : ℂ) * test b L t ρ

theorem residues (hb : Admissible b) (L : ℕ) (t : ℝ) (hχ : χ.IsPrimitive)
    (hR : 0 < R) (hr : clearHeight χ R) :
    RectangleIntegral' (contour b L t χ) (line (edge L) (-R)) (line cLine R) =
      residueSum b L t χ (boxZero hχ R) - (if q = 1 then pole b L t else 0) := by
  have hre : (line (edge L) (-R)).re ≤ (line cLine R).re := by
    simpa only [line_re] using (edge_lt L).le
  have him : (line (edge L) (-R)).im ≤ (line cLine R).im := by
    simpa only [line_im] using neg_le_self hR.le
  have hd : Disjoint (boxZero hχ R) (poles q) := by
    refine disjoint_left.mpr fun s hs hp => ?_
    have he := ((mem_boxZero hχ).mp hs).1.2.2
    rw [(mem_poles.mp hp).2,Complex.one_re] at he
    exact lt_irrefl _ he
  have h := Zeta23.Analytic.rectangleIntegral'_mul_logDeriv_of_poles
    (f := χ.LFunction) hre him _ _ hd
    (fun p hp => by rw [(mem_poles.mp hp).2]; exact box_one L hR)
    (fun _ hs => L_analytic χ (regular hχ hs.2))
    (test_analytic_box hb L t hR) (clearBorder hχ hR hr L)
    (fun _ hs => box_zeros hχ hR hr hs.1 hs.2) (boxZero_sub hχ hR.le L) (fun _ => 1)
    (pole_limit χ)
  have he : (∑ p ∈ poles q, ((1:ℕ):ℂ)*test b L t p) = (if q=1 then pole b L t else 0) := by
    by_cases hq : q = 1 <;> simp [poles,hq,test_one]
  rw [he] at h
  simp only [residueSum,mult,dirL_eq]
  exact h

end
end EHWindow
