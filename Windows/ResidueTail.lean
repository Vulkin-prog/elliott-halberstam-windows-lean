module

public import Windows.Residues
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


/-! # Truncation to a common closed window

The estimate is uniform over all finite subsets of the complement. It
therefore does not depend on the heights chosen for contour integration. -/

def shell (t : ℝ) (s : ℂ) := ⌊|s.im-t|⌋₊+1

theorem shell_upper (t : ℝ) (s : ℂ) : |s.im-t| < shell t s := by
  simpa only [shell,Nat.cast_succ] using Nat.lt_floor_add_one |s.im-t|

theorem shell_lower (t : ℝ) (s : ℂ) : (shell t s:ℝ) ≤ |s.im-t|+1 := by
  rw [shell,Nat.cast_succ]
  exact add_le_add_left (Nat.floor_le (abs_nonneg _)) _

theorem test_shell (hb : Admissible b) (hL : 0 < L) (hs : 0 ≤ s.re)
    (hs' : s.re ≤ 1) (ht : T b ≤ |s.im-t|) :
    ‖test b L t s‖ ≤ Real.exp (T b + 1) * Real.exp (-(shell t s:ℝ)) := by
  have he := F_tail hb L (s := s-t*I) (by simpa) (by simpa) (by simpa)
  rw [show (s-(t:ℂ)*I).im = s.im-t by simp] at he
  rw [norm_test]
  have hx : Real.exp (L * s.re) ≤ X L :=
    Real.exp_le_exp.mpr (mul_le_of_le_one_right (Nat.cast_nonneg _) hs')
  refine (mul_le_mul hx he (norm_nonneg _) (X_pos _).le).trans ?_
  rw [← mul_assoc,mul_inv_cancel₀ (X_pos L).ne',one_mul,← Real.exp_add,Real.exp_le_exp]
  have hl : 1 ≤ (L:ℝ) := by exact_mod_cast hL
  nlinarith [shell_lower t s]

theorem log_shell (hL : 0 < L) (hq : 0 < q) (hq' : (q:ℝ) ≤ X L) (ht : |t| ≤ X L)
    (hn : 0 < n) :
    Real.log (q * (|t-n| + ↑(2*n : ℕ) + 3)) ≤ 8*n*(L:ℝ) := by
  have hq₀ : 0 < (q:ℝ) := by positivity
  have hx := X_pos L
  have hl : 1 ≤ (L:ℝ) := by exact_mod_cast hL
  have h₁ : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have he : |t-n| + ↑(2*n:ℕ) + 3 ≤ X L * (1+3*n+3) := by
    have hu := abs_sub t (n:ℝ)
    rw [abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n)] at hu
    have hx' : 1 ≤ X L := Real.one_le_exp_iff.mpr (Nat.cast_nonneg _)
    push_cast
    nlinarith
  rw [Real.log_mul hq₀.ne' (by positivity)]
  have hi := Real.log_le_log (by positivity) he
  rw [Real.log_mul hx.ne' (by positivity),log_X] at hi
  have hh := Real.log_le_sub_one_of_pos (show (0:ℝ) < 1+3*n+3 by positivity)
  nlinarith [log_le_L hq₀ hq']

theorem shell_count :
    ∃ C : ℝ, 0 < C ∧ ∀ {L : ℕ}, 0 < L → ∀ {q : ℕ} [NeZero q], (q:ℝ) ≤ X L →
      ∀ (χ : DC q), χ.IsPrimitive → ∀ t : ℝ, |t| ≤ X L →
      ∀ (n : ℕ) (S : Finset ℂ), (∀ s ∈ S, NontrivialZero χ s ∧ shell t s = n) →
      (∑ s ∈ S, (mult χ s : ℝ)) ≤ C*L*(n:ℝ)^2 := by
  obtain ⟨A,hA,h⟩ := count_selected
  refine ⟨16*A,by linarith,?_⟩
  intro L hL q _ hq χ hχ t ht n S hs
  rcases S.eq_empty_or_nonempty with hS|⟨s,hS⟩
  · rw [hS,sum_empty]
    have : 0 < A := by linarith
    positivity
  have hn : 0 < n := by rw [← (hs s hS).2,shell];omega
  have hu : (S : Set ℂ) ⊆ band χ (t-n) (t-n+↑(2*n:ℕ)) := by
    intro ρ hρ
    have hl := shell_upper t ρ
    rw [(hs ρ hρ).2] at hl
    obtain ⟨hl,hr⟩ := abs_lt.mp hl
    exact ⟨(hs ρ hρ).1,by linarith,by push_cast; linarith⟩
  refine (h χ hχ (t-n) (2*n) S hu).trans ?_
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (log_shell hL
    (NeZero.pos _) hq ht hn) (by linarith : 0 ≤ A)) (Nat.cast_nonneg _)).trans_eq ?_
  push_cast
  ring

theorem tail_selection (hb : Admissible b) :
    ∃ C : ℝ, 0 < C ∧ ∀ {L : ℕ}, 0 < L → ∀ {q : ℕ} [NeZero q], (q:ℝ) ≤ X L →
      ∀ (χ : DC q), χ.IsPrimitive → ∀ t : ℝ, |t| ≤ X L → ∀ S : Finset ℂ,
      (∀ s ∈ S, NontrivialZero χ s ∧ T b ≤ |s.im-t|) →
      ‖residueSum b L t χ S‖ ≤ C*L := by
  obtain ⟨A,hA,h⟩ := shell_count
  let f := fun n : ℕ => (n:ℝ)^2 * Real.exp (-(n:ℝ))
  have hf : Summable f := by
    simpa [f] using Real.summable_pow_mul_exp_neg_nat_mul 2 (show (0:ℝ) < 1 by norm_num)
  have hn (n : ℕ) : 0 ≤ f n := by unfold f; positivity
  have hsum : 0 ≤ ∑' n, f n := tsum_nonneg hn
  refine ⟨A*Real.exp (T b+1)*(∑' n, f n) + 1,by positivity,?_⟩
  intro L hL q _ hq χ hχ t ht S hs
  let J := S.image (shell t)
  have hj : ∀ s ∈ S, shell t s ∈ J := fun _ h => mem_image_of_mem _ h
  refine (norm_sum_le _ _).trans ?_
  rw [← sum_fiberwise_of_maps_to hj]
  calc
    _ ≤ ∑ n ∈ J, (A*L*Real.exp (T b+1)) * f n := by
      refine sum_le_sum fun n _ => ?_
      let S' := S.filter fun s => shell t s = n
      have he := h hL hq χ hχ t ht n S' (fun s h' =>
        ⟨(hs s (mem_filter.mp h').1).1,(mem_filter.mp h').2⟩)
      calc
        _ ≤ ∑ s ∈ S', (mult χ s : ℝ) * (Real.exp (T b+1) * Real.exp (-(n:ℝ))) := by
          refine sum_le_sum fun s h' => ?_
          obtain ⟨hm,he'⟩ := mem_filter.mp h'
          have hz := hs s hm
          rw [norm_mul,Complex.norm_natCast,← he']
          exact mul_le_mul_of_nonneg_left (test_shell hb hL hz.1.2.1.le hz.1.2.2.le hz.2)
            (Nat.cast_nonneg _)
        _ ≤ _ := by
          rw [← sum_mul]
          refine (mul_le_mul_of_nonneg_right he (by positivity)).trans_eq ?_
          unfold f
          ring
    _ ≤ _ := by
      rw [← mul_sum]
      refine (mul_le_mul_of_nonneg_left (hf.sum_le_tsum J (fun n _ => hn n))
        (by positivity)).trans ?_
      linarith [Nat.cast_nonneg (α := ℝ) L]

theorem box_window (hb : Admissible b) :
    ∃ C : ℝ, 0 < C ∧ ∀ {L : ℕ}, 0 < L → ∀ {q : ℕ} [NeZero q], (q:ℝ) ≤ X L →
      ∀ (χ : DC q) (hχ : χ.IsPrimitive), ∀ t : ℝ, |t| ≤ X L →
        ∀ R : ℝ, |t|+T b < R →
        ‖residueSum b L t χ (boxZero hχ R) - root L * Z b L t χ‖ ≤ C*L := by
  obtain ⟨C,hC,h⟩ := tail_selection hb
  refine ⟨C,hC,?_⟩
  intro L hL q _ hq χ hχ t ht R hR
  let S := (finite_window hχ b t).toFinset
  have hs : S ⊆ boxZero hχ R := by
    intro ρ hρ
    obtain ⟨hz,hu⟩ := (finite_window hχ b t).mem_toFinset.mp hρ
    obtain ⟨hl,hr⟩ := abs_le.mp hu
    exact (mem_boxZero hχ).mpr ⟨hz,by linarith [neg_le_abs t],by linarith [le_abs_self t]⟩
  have he : (root L:ℂ) * Z b L t χ = residueSum b L t χ S := by
    rw [Z,finsum_mem_eq_finite_toFinset_sum _ (finite_window hχ b t),mul_sum,residueSum]
    refine sum_congr rfl fun ρ _ => ?_
    rw [test_kernel,mul_left_comm]
  rw [he,show residueSum b L t χ (boxZero hχ R) - residueSum b L t χ S =
    residueSum b L t χ (boxZero hχ R \ S) by
      unfold residueSum
      rw [sum_sdiff_eq_sub hs]]
  refine h hL hq χ hχ t ht _ fun ρ hρ => ?_
  obtain ⟨hm,hn⟩ := mem_sdiff.mp hρ
  have hz := ((mem_boxZero hχ).mp hm).1
  exact ⟨hz,le_of_not_ge (fun h => hn ((finite_window hχ b t).mem_toFinset.mpr ⟨hz,h⟩))⟩

end
end EHWindow
