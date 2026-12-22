module

public import Windows.Supremum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open Finset Filter
open scoped Real Classical ComplexConjugate Topology
noncomputable section
namespace EHWindow.Short
@[expose] public section

open scoped ArithmeticFunction
variable {x u C : ℝ} {k q : ℕ}

/-! Real endpoints in §5. Between one integer and the next the only
variation is the subtracted linear term. A jump can destroy attainment. -/

/-- The value at the end of one interval, approached from below when
the interval reaches the next integer. -/
def lastValue (x : ℝ) (k : ℕ) (a : UnitClass q) : ℝ :=
  Δ k a - (min x ((k:ℝ)+1) - k) / φ q

theorem affine_piece (a : UnitClass q) (hk : (k:ℝ) ≤ u) (hu : u < (k:ℝ)+1) :
    Δ u a = Δ k a - (u-k) / φ q := by
  have he : moduli u = moduli k := by
    rw [moduli,moduli,Nat.floor_natCast,(Nat.floor_eq_iff (le_trans (Nat.cast_nonneg _) hk)).mpr
      ⟨hk,hu⟩]
  rw [Δ,Δ,he,sub_div]
  ring

theorem lastValue_le (hk : (k:ℝ) ≤ x) (a : UnitClass q) :
    -lastValue x k a ≤ sharpSup x q := by
  let v := min x ((k:ℝ)+1)
  have hl : (k:ℝ) ≤ v := le_min hk (by linarith)
  have hv : v ≤ x := min_le_left _ _
  rcases hl.eq_or_lt with he|hl
  · change -(Δ k a - (v-k)/φ q) ≤ _
    rw [← he,sub_self,zero_div,sub_zero]
    exact (neg_le_abs _).trans ((Δ_le _ a).trans (sharp_le_sup q ⟨Nat.cast_nonneg _,hk⟩))
  have hc : ContinuousAt (fun y : ℝ => -(Δ k a - (y-k)/φ q)) v := by
    exact (continuousAt_const.sub
      ((continuousAt_id.sub continuousAt_const).div_const _)).neg
  apply le_of_tendsto (hc.continuousWithinAt (s:=Set.Iio v))
  filter_upwards [mem_nhdsWithin_of_mem_nhds (lt_mem_nhds hl),self_mem_nhdsWithin] with y hy hy'
  change (k:ℝ) < y at hy
  change y < v at hy'
  have hu : y < (k:ℝ)+1 := hy'.trans_le (min_le_right _ _)
  rw [← affine_piece a hy.le hu]
  exact (neg_le_abs _).trans ((Δ_le _ a).trans
    (sharp_le_sup q ⟨(Nat.cast_nonneg k).trans hy.le,hy'.le.trans hv⟩))

/-- A finite test for the exact supremum over all real endpoints.
Only one side of the absolute value is needed at each end. -/
theorem finite_endpoints (hx : 0 ≤ x) (q : ℕ) :
    sharpSup x q ≤ C ↔ ∀ k ∈ range (⌊x⌋₊+1), ∀ a : UnitClass q,
      Δ k a ≤ C ∧ -lastValue x k a ≤ C := by
  constructor
  · intro hm k hk a
    have hu := (Nat.le_floor_iff hx).mp (Nat.le_of_lt_succ (mem_range.mp hk))
    exact ⟨(le_abs_self _).trans ((Δ_le _ a).trans
      ((sharp_le_sup q ⟨Nat.cast_nonneg k,hu⟩).trans hm)),(lastValue_le hu a).trans hm⟩
  · intro hm
    refine csSup_le ((Set.nonempty_Icc.mpr hx).image _) ?_
    rintro _ ⟨y,hy,rfl⟩
    refine sharpMax_le.mpr fun a => ?_
    let k := ⌊y⌋₊
    have hk : (k:ℝ) ≤ y := Nat.floor_le hy.1
    have hu : y < (k:ℝ)+1 := Nat.lt_floor_add_one _
    obtain ⟨hm₀,hm₁⟩ := hm k (mem_range.mpr (Nat.lt_succ_iff.mpr (Nat.floor_mono hy.2))) a
    have hd := div_le_div_of_nonneg_right
      (sub_le_sub (le_min hy.2 hu.le) (le_refl (k:ℝ))) (φ_nn q)
    rw [affine_piece a hk hu]
    unfold lastValue at hm₁
    exact abs_le.mpr ⟨by linarith,(sub_le_self _ (div_nonneg (sub_nonneg.mpr hk) (φ_nn _))).trans hm₀⟩


/-- If the supremum is attained at an interior endpoint, that endpoint
must be an integer. In particular a finite search also decides attainment. -/
theorem attaining_endpoint [NeZero q] (hy : u ∈ Set.Icc 0 x)
    (he : sharpMax u q = sharpSup x q) : u = x ∨ u = ⌊u⌋₊ := by
  refine or_iff_not_imp_left.mpr fun hn => ?_
  let k := ⌊u⌋₊
  have hk : (k:ℝ) ≤ u := Nat.floor_le hy.1
  have hu : u < (k:ℝ)+1 := Nat.lt_floor_add_one _
  by_contra hne
  have hk' : (k:ℝ) < u := lt_of_le_of_ne hk (Ne.symm hne)
  have hv := lt_min (lt_of_le_of_ne hy.2 hn) hu
  obtain ⟨a,ha⟩ := maxNorm_eq (fun a : UnitClass q => (Δ u a:ℂ))
  rw [Complex.norm_real,Real.norm_eq_abs] at ha
  have hmax : |Δ u a| = sharpSup x q := ha.symm.trans he
  have hm := (finite_endpoints (hy.1.trans hy.2) q).mp le_rfl k
    (mem_range.mpr (Nat.lt_succ_iff.mpr (Nat.floor_mono hy.2))) a
  have hd : (u-k) / φ q < (min x ((k:ℝ)+1)-k) / φ q :=
    div_lt_div_of_pos_right (by linarith) φ_pos
  have hp := div_pos (sub_pos.mpr hk') (φ_pos (q:=q))
  refine (ne_of_lt ?_) hmax
  rw [affine_piece a hk hu]
  obtain ⟨hl,hr⟩ := hm
  unfold lastValue at hr
  exact abs_lt.mpr ⟨by linarith, by linarith⟩

theorem attained_iff [NeZero q] (hx : 0 ≤ x) :
    (∃ y ∈ Set.Icc 0 x, sharpMax y q = sharpSup x q) ↔
      sharpMax x q = sharpSup x q ∨
      ∃ k ∈ range (⌊x⌋₊+1), sharpMax k q = sharpSup x q := by
  constructor
  · rintro ⟨y,hy,he⟩
    rcases attaining_endpoint hy he with h|h
    · exact Or.inl (h ▸ he)
    · exact Or.inr ⟨⌊y⌋₊,mem_range.mpr (Nat.lt_succ_iff.mpr (Nat.floor_mono hy.2)),
        by rwa [← h]⟩
  · rintro (he|⟨k,hk,he⟩)
    · exact ⟨x,⟨hx,le_rfl⟩,he⟩
    · exact ⟨k,⟨Nat.cast_nonneg _,(Nat.le_floor_iff hx).mp
        (Nat.lt_succ_iff.mp (mem_range.mp hk))⟩,he⟩

end
end EHWindow.Short
