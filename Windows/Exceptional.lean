module

public import Windows.OmegaTail
public import Windows.Moments
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open Finset Filter
open scoped Real Classical ComplexConjugate Topology
noncomputable section
namespace EHWindow
@[expose] public section

open scoped ArithmeticFunction.Omega
open ArithmeticFunction
variable {n q L k : ℕ} {U A : ℝ} {S : Finset ℕ}

/-! # The discarded moduli in (2.1) -/

def Regular (L q : ℕ) : Prop :=
  (Ω q.totient : ℝ) ≤ 2 * Real.log (L:ℝ)^4

def exceptional (L : ℕ) : Finset ℕ := (moduli (X L)).filter fun q => ¬Regular L q

theorem bad_shift (hn : 0 < n) (hL : 1 ≤ Real.log (L:ℝ))
    (h : ¬Regular L n) (hn' : (Ω n:ℝ) ≤ Real.log (L:ℝ)^2) :
    ∃ p ∈ n.primeFactors, Real.log (L:ℝ)^2 < (Ω (p-1):ℝ) := by
  by_contra! hsmall
  have hadd := omega_totient hn
  have hi : (Ω n.totient:ℝ) ≤ (Ω n:ℝ) + ∑ p ∈ n.primeFactors, (Ω (p-1):ℝ) := by
    exact_mod_cast (show Ω n.totient ≤ Ω n + ∑ p ∈ n.primeFactors, Ω (p-1) by omega)
  have hc : (n.primeFactors.card:ℝ) ≤ Real.log (L:ℝ)^2 :=
    (Nat.cast_le.mpr (omega_ge_distinct _)).trans hn'
  apply h
  refine hi.trans ((add_le_add hn' (sum_le_sum hsmall)).trans ?_)
  rw [sum_const,nsmul_eq_mul]
  have hr : 1 ≤ Real.log (L:ℝ)^2 := one_le_pow₀ hL
  have h4 := mul_le_mul_of_nonneg_right hc (sq_nonneg (Real.log (L:ℝ)))
  nlinarith [mul_nonneg (sub_nonneg.mpr hr) (sq_nonneg (Real.log (L:ℝ)))]

theorem exceptional_raw (hL : 1 ≤ Real.log (L:ℝ)) :
    Real.exp (cΩ * Real.log (L:ℝ)^2) * (∑ q ∈ exceptional L, 1/(q:ℝ)) ≤
      omegaConstant * (1+(L:ℝ))^2 + omegaConstant * (1+(L:ℝ))^2 * (1+L) := by
  let T := moduli (X L)
  let S := (exceptional L).filter (fun n : ℕ => Real.log (L:ℝ)^2 < (Ω n:ℝ))
  have hs : S ⊆ exceptional L := filter_subset _ _
  let f (n : ℕ) := Real.exp (cΩ * (Ω n:ℝ)) / n
  let g (n : ℕ) := 1/(n:ℝ)
  let E := Real.exp (cΩ * Real.log (L:ℝ)^2)
  have hu : 1 ≤ X L := Real.one_le_exp_iff.mpr (Nat.cast_nonneg _)
  have hF : ∑ n ∈ T, f n ≤ omegaConstant * (1+(L:ℝ))^2 := by
    simpa only [log_X] using omega_harmonic hu
  have hG : ∑ n ∈ T, g n ≤ 1+(L:ℝ) := by simpa only [log_X] using harmonic_le hu
  have hw (n : ℕ) (hn : Real.log (L:ℝ)^2 < (Ω n:ℝ)) :
      E * g n ≤ f n := by
    rw [show g n = 1/(n:ℝ) from rfl,← mul_div_assoc,mul_one]
    exact div_le_div_of_nonneg_right (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left hn.le cΩ_pos.le)) (Nat.cast_nonneg _)
  rw [← sum_sdiff hs,add_comm,mul_add,mul_sum,mul_sum]
  apply add_le_add
  · have hst : S ⊆ T := hs.trans (filter_subset _ _)
    exact (sum_le_sum fun n hn => hw n (mem_filter.mp hn).2).trans
      ((sum_le_sum_of_subset_of_nonneg hst fun _ _ _ => by unfold f; positivity).trans hF)
  · refine le_trans ?_ (mul_le_mul hF hG (sum_nonneg fun _ _ => by unfold g; positivity)
      (mul_nonneg omegaConstant_nn (sq_nonneg _)))
    rw [sum_mul_sum,← sum_product']
    refine sum_by_witness _ _ (fun p => (p.1+1)*p.2) _ _
      (fun p _ => by dsimp [f,g]; positivity) ?_
    intro n hn
    obtain ⟨he,hns⟩ := Finset.mem_sdiff.mp hn
    obtain ⟨ht,hbad⟩ := mem_filter.mp he
    have hn' := (mem_moduli.mp ht).1
    have hl : (Ω n:ℝ) ≤ Real.log (L:ℝ)^2 := le_of_not_gt fun h => hns (mem_filter.mpr ⟨he,h⟩)
    obtain ⟨p,hp,hω⟩ := bad_shift hn' hL hbad hl
    have hp' := (Nat.prime_of_mem_primeFactors hp).one_lt
    obtain ⟨m,hm⟩ := Nat.dvd_of_mem_primeFactors hp
    have hm' := divisor_mem ht (show m ∣ n by rw [hm]; exact dvd_mul_left ..)
    have hd := divisor_mem ht (Nat.dvd_of_mem_primeFactors hp)
    have ht' : p-1 ∈ T := mem_moduli.mpr ⟨by omega,(Nat.cast_le.mpr
      (Nat.sub_le _ _)).trans (mem_moduli.mp hd).2⟩
    refine ⟨(p-1,m),mem_product.mpr ⟨ht',hm'⟩,by simp [Nat.sub_add_cancel hp'.le,hm],?_⟩
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (hw _ hω) (show 0 ≤ g m by unfold g; positivity))
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
    dsimp [g]
    rw [div_mul_div_comm,one_mul,hm,Nat.cast_mul]
    exact one_div_le_one_div_of_le
      (mul_pos (by exact_mod_cast Nat.sub_pos_of_lt hp') (by exact_mod_cast (mem_moduli.mp hm').1))
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.sub_le _ _)) (Nat.cast_nonneg _))

theorem eventually_log (a : ℝ) : ∀ᶠ L : ℕ in atTop, a ≤ Real.log L :=
  (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop a)

theorem exceptional_sum (A : ℝ) :
    ∀ᶠ L : ℕ in atTop, ∑ q ∈ exceptional L, 1/(q:ℝ) ≤ (L:ℝ)^(-A) := by
  filter_upwards [eventually_log 1,eventually_log ((A+4)/cΩ),
    eventually_real 1,eventually_real (12*omegaConstant)] with L hL he h1 hC
  have hp : 0 < (L:ℝ) := by linarith
  let l := (L:ℝ)
  let c := omegaConstant
  have hr : 1 + l ≤ 2*l := by unfold l; linarith
  have hs : 1+(1+l) ≤ 3*l := by unfold l; linarith
  have hc : 0 ≤ c := omegaConstant_nn
  have hx : c*(1+l)^2 + c*(1+l)^2*(1+l) ≤ l^4 := by
    calc
      _ = c*(1+l)^2*(1+(1+l)) := by ring
      _ ≤ c*(2*l)^2*(3*l) := mul_le_mul
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by dsimp [l]; positivity) hr 2) hc)
        hs (by dsimp [l]; positivity) (by positivity)
      _ = 12*c*l^3 := by ring
      _ ≤ l*l^3 := mul_le_mul_of_nonneg_right hC (pow_nonneg hp.le _)
      _ = _ := by ring
  apply le_of_mul_le_mul_left _ (Real.exp_pos (cΩ * Real.log (L:ℝ)^2))
  refine (exceptional_raw hL).trans (hx.trans ?_)
  have he' := (div_le_iff₀ cΩ_pos).mp he
  rw [show l = (L:ℝ) by rfl,← Real.rpow_natCast,Real.rpow_def_of_pos hp,
    Real.rpow_def_of_pos hp,← Real.exp_add,Real.exp_le_exp]
  push_cast
  nlinarith [mul_le_mul_of_nonneg_right he' (show 0 ≤ Real.log (L:ℝ) by linarith)]

theorem exceptional_mass {S : ℕ → Finset ℕ} (hS : ∀ L, S L ⊆ exceptional L) (b : ℝ) :
    SmallGrid (M b S 0) := by
  let D := fun (L : ℕ) (_ : ℝ) => (1+(L:ℝ))^4
  let N := fun (L : ℕ) (_ : ℝ) => ∑ q ∈ exceptional L, 1/(q:ℝ)
  have hd : PolyGrid D := by
    refine fun _ _ => ⟨8,?_⟩
    filter_upwards [eventually_real 2] with L hl t _
    have h : 1+(L:ℝ) ≤ (L:ℝ)^2 := by nlinarith
    simpa [D,Real.rpow_ofNat,← pow_mul] using pow_le_pow_left₀ (by positivity) h 4
  have hn : SmallGrid N := by
    intro A B _
    filter_upwards [exceptional_sum A] with L h t _
    simpa only [one_mul] using h
  apply small_of_sq hd hn (fun _ _ => sum_nonneg fun _ _ => by positivity)
  intro L t
  have hs : S L ⊆ moduli (X L) := (hS _).trans (filter_subset _ _)
  have hu : 1 ≤ X L := Real.one_le_exp_iff.mpr (Nat.cast_nonneg _)
  have hτ : ∑ q ∈ S L, τ q^2/(q:ℝ) ≤ D L t := by
    have hh := harmonic_τ hu 2
    rw [log_X] at hh
    exact (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => by positivity)).trans hh
  have hc : ∑ q ∈ S L, 1/(q:ℝ) ≤ N L t :=
    sum_le_sum_of_subset_of_nonneg (hS L) (fun _ _ _ => by positivity)
  refine le_trans ?_ (mul_le_mul hc hτ (sum_nonneg fun _ _ => by positivity)
    (sum_nonneg fun _ _ => by positivity))
  apply sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun _ _ => by positivity)
    (fun _ _ => by positivity)
  intro q hq
  have hp := (mem_moduli.mp (hs hq)).1
  have hq' : 0 < (q:ℝ) := by exact_mod_cast hp
  have hn' := div_nonneg zero_le_one (φ_nn q)
  have he : 1/φ q ≤ τ q / (q:ℝ) := by
    rw [le_div_iff₀ hq',div_mul_eq_mul_div,one_mul]
    exact φ_ratio hp
  rw [pow_zero]
  exact (pow_le_pow_left₀ hn' he 2).trans_eq (by ring)

theorem exceptional_primitive {b : ℝ} (hb : Admissible b) (hp : PrimitiveBound b)
    {S : ℕ → Finset ℕ} (hS : ∀ L, S L ⊆ exceptional L)
    (hs : ∀ L, S L ⊆ moduli (Q b L)) : primitiveTest b S := by
  apply (M_first b S).mp
  exact small_of_sq (M_poly hb hp (Eventually.of_forall hs) 2) (exceptional_mass hS b)
    (M_nn b S 0) (fun L t => M_logconvex b S 0 L t)

end
end EHWindow
