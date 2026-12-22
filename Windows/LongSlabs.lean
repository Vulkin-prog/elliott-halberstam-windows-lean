module

public import Windows.ExactCoeff
public import Windows.BandEnergy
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

namespace Mix

open Sieve
variable {b t s w x y u v a c C D B U V : ℝ} {L j n M m p q N r : ℕ}
variable {S T : Finset ℕ}
variable {f g : ℕ → ℂ} {F G : Family}

/-! # The part of the exact series beyond X^1.3 -/

def remoteSet (L : ℕ) := cut L \ moduli (buffer L)
def slab (L j : ℕ) := (remoteSet L).filter (fun n : ℕ => ⌊Real.log n⌋₊ = j)
def roof (j : ℕ) := Real.exp ((j:ℝ)+1)
def slabCost (L : ℕ) := (1000*Real.exp 1*L^2)^2

theorem roof_one (j : ℕ) : 1 ≤ roof j := Real.one_le_exp_iff.mpr (by positivity)
theorem roof_pos (j : ℕ) : 0 < roof j := Real.exp_pos _
theorem slabCost_nn (L : ℕ) : 0 ≤ slabCost L := sq_nonneg _

theorem slab_cut (hn : n ∈ slab L j) : n ∈ cut L :=
  (mem_sdiff.mp (mem_filter.mp hn).1).1

theorem slab_bounds (hn : n ∈ slab L j) :
    buffer L < n ∧ (n:ℝ) ≤ roof j ∧ roof j ≤ n*Real.exp 1 := by
  obtain ⟨h,hj⟩ := mem_filter.mp hn
  obtain ⟨h₁,h₂⟩ := mem_sdiff.mp h
  have hp := (mem_moduli.mp h₁).1
  have h₀ : (0:ℝ) < n := by positivity
  have hh := Real.log_nonneg (by exact_mod_cast hp : (1:ℝ) ≤ n)
  subst j
  refine ⟨lt_of_not_ge (fun he => h₂ (mem_moduli.mpr ⟨hp,he⟩)),?_,?_⟩
  · rw [← Real.log_le_log_iff h₀ (roof_pos _),roof,Real.log_exp]
    exact (Nat.lt_floor_add_one _).le
  · rw [roof,Real.exp_add]
    exact mul_le_mul_of_nonneg_right ((Real.exp_le_exp.mpr
      (Nat.floor_le hh)).trans_eq (Real.exp_log h₀)) (Real.exp_pos _).le

theorem slab_mass (hb : Admissible b) :
    ∀ᶠ L : ℕ in atTop, ∀ t : ℝ, ∀ j : ℕ,
      mass (slab L j) (exactCoeff b L t) ≤ slabCost L * X L / roof j := by
  filter_upwards [W_one hb] with L hL t j
  have hp := roof_pos j
  have hr := root_pos L
  let K := 1000*Real.exp 1*(L:ℝ)^2*root L/roof j
  have h (n : ℕ) (hn : n ∈ slab L j) : ‖exactCoeff b L t n‖ ≤ K := by
    have hu := slab_cut hn
    have hn' := (mem_moduli.mp hu).1
    have he := (slab_bounds hn).2.2
    rw [exact_norm]
    have hx := X_pos L
    refine (div_le_div_of_nonneg_right (mul_le_mul (cut_Λ hu) (hL hn')
      (norm_nonneg _) (by positivity)) hr.le).trans ?_
    have he' : 1/(n:ℝ) ≤ Real.exp 1/roof j := by
      rw [div_le_div_iff₀ (by positivity) hp]
      linarith
    have h₁ := mul_le_mul_of_nonneg_left he'
      (show 0 ≤ 1000*(L:ℝ)^2*root L by positivity)
    unfold K
    rw [← root_sq L]
    convert h₁ using 1
    · field_simp
    · ring
  have hs : slab L j ⊆ moduli (roof j) :=
    fun n hn => mem_moduli.mpr ⟨(mem_moduli.mp (slab_cut hn)).1,(slab_bounds hn).2.1⟩
  refine (sum_le_sum (fun n hn => pow_le_pow_left₀ (norm_nonneg _) (h n hn) 2)).trans ?_
  rw [sum_const,nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_right (moduli_size hp.le hs) (sq_nonneg _)).trans_eq ?_
  unfold K slabCost
  rw [div_pow,mul_pow,root_sq]
  field_simp


theorem slab_energy (hb : Admissible b) :
    ∀ᶠ L : ℕ in atTop, ∀ t : ℝ, ∀ j : ℕ,
      energy (Q b L) (poly (slab L j) (exactCoeff b L t)) ≤
        32*Q b L^2*slabCost L*X L / buffer L := by
  filter_upwards [slab_mass hb,buffer_le hb] with L hL hq t j
  have hp := Q_pos b L
  have hs := slabCost_nn L
  have hx := X_pos L
  have hu := roof_pos j
  have hb' := buffer_pos L
  by_cases hn : (slab L j).Nonempty
  · have hh : buffer L ≤ roof j := by
      obtain ⟨n,h⟩ := hn
      exact (slab_bounds h).1.le.trans (slab_bounds h).2.1
    have hc : 28*roof j+4*Q b L^2 ≤ 32*Q b L^2 * roof j / buffer L := by
      rw [le_div_iff₀ hb']
      linarith [mul_le_mul_of_nonneg_left hq hu.le,
        mul_le_mul_of_nonneg_left hh (sq_nonneg (Q b L))]
    refine (sieve hp.le (roof_one j) (fun _ hn => (slab_bounds hn).2.1)
      (exactCoeff b L t)).trans ?_
    exact (mul_le_mul hc (hL t j) (mass_nn _ _) (by positivity)).trans_eq (by field_simp)
  rw [not_nonempty_iff_eq_empty.mp hn]
  simp only [energy,poly,sum_empty,norm_zero,zero_pow (by decide : 2 ≠ 0),sum_const_zero]
  positivity

def blocks (L : ℕ) := range (1000*L+1)

theorem remote_poly (L : ℕ) (f : ℕ → ℂ) :
    poly (remoteSet L) f = ∑ j ∈ blocks L, poly (slab L j) f := by
  funext q χ
  rw [family_sum]
  have hm (n : ℕ) (hn : n ∈ remoteSet L) : ⌊Real.log n⌋₊ ∈ blocks L := by
    have hh := Nat.floor_le_of_le
      (show Real.log n ≤ ((1000*L:ℕ):ℝ) by simpa using cut_log (mem_sdiff.mp hn).1)
    exact mem_range.mpr (Nat.lt_succ_iff.mpr hh)
  exact (sum_fiberwise_of_maps_to hm (fun n => f n*χ n)).symm

theorem block_price :
    ∀ᶠ L : ℕ in atTop, ((blocks L).card:ℝ)^2*32*slabCost L*L ≤ X L^(0.3:ℝ) := by
  filter_upwards [le_Xpow (by norm_num : (0:ℝ) < 0.3)
    (1001^2 * 32 * (1000*Real.exp 1)^2) (↑(7:ℕ)),eventually_real 1] with L hL hl
  rw [Real.rpow_natCast] at hL
  have hc : ((blocks L).card:ℝ) ≤ 1001*L := by
    rw [blocks,card_range]
    push_cast
    linarith
  refine le_trans ?_ hL
  rw [show (1001:ℝ)^2 * 32 * (1000*Real.exp 1)^2 * L^7 =
      (1001*(L:ℝ))^2*32*slabCost L*L by unfold slabCost; ring]
  have := slabCost_nn L
  gcongr

theorem remote_energy (hb : Admissible b) :
    ∀ᶠ L : ℕ in atTop, ∀ t : ℝ,
      energy (Q b L) (poly (remoteSet L) (exactCoeff b L t)) ≤ Q b L^2/L := by
  filter_upwards [block_price,slab_energy hb,eventually_gt_atTop 0]
    with L he hL hp t
  rw [remote_poly]
  refine (energy_sum _ _ (fun j _ => hL t j)).trans ?_
  have h := mul_le_mul_of_nonneg_right he
    (mul_nonneg (sq_nonneg (Q b L)) (X_pos L).le)
  rw [← mul_div_assoc,div_le_div_iff₀ (buffer_pos _) (by positivity),
    buffer,show (1.3:ℝ)=0.3+1 by norm_num,Real.rpow_add (X_pos _),Real.rpow_one]
  linarith

end Mix

end
end EHWindow
