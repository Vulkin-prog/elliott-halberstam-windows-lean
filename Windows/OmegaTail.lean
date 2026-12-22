module

public import Windows.Omega
public import Mathlib.Analysis.PSeries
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

/-! # A harmonic tail for Ω without a prime Euler product

Write n = d² m with m squarefree. The exponential weight with
constant (log 2)/4 is at most √d times the number of divisors of m.
-/

theorem sum_by_witness {I J : Type*} (s : Finset I) (t : Finset J)
    (F : J → I) (f : I → ℝ) (g : J → ℝ)
    (hg : ∀ j ∈ t, 0 ≤ g j) (h : ∀ i ∈ s, ∃ j ∈ t, F j = i ∧ f i ≤ g j) :
    ∑ i ∈ s, f i ≤ ∑ j ∈ t, g j := by
  let t' := t.filter (fun j => F j ∈ s)
  have sub : t' ⊆ t := filter_subset _ _
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg sub fun j hj _ => hg j hj)
  have he : ∀ j ∈ t', F j ∈ s := fun j hj => (mem_filter.mp hj).2
  rw [← sum_fiberwise_of_maps_to he g]
  refine sum_le_sum fun i hi => ?_
  obtain ⟨j,hj,hf,hg'⟩ := h i hi
  exact hg'.trans (single_le_sum (f:=g)
    (fun a ha => hg _ (mem_filter.mp (mem_filter.mp ha).1).1)
    (mem_filter.mpr ⟨mem_filter.mpr ⟨hj,hf.symm ▸ hi⟩,hf⟩))

def cΩ := Real.log 2 / 4

theorem cΩ_pos : 0 < cΩ := div_pos (Real.log_pos (by norm_num)) (by norm_num)

theorem omega_split_weight {m d : ℕ} (hm : Squarefree m) (hd : 0 < d) :
    Real.exp (cΩ * (Ω (d^2*m) : ℝ)) ≤ √(d:ℝ) * τ m := by
  have he (k : ℕ) : Real.exp (Real.log 2 * k) = (2:ℝ)^k := by
    rw [mul_comm,Real.exp_natCast_mul,Real.exp_log (by norm_num)]
  rw [cardFactors_mul (pow_ne_zero _ hd.ne') hm.ne_zero,cardFactors_pow,
    Nat.cast_add,mul_add,Real.exp_add,τ_squarefree hm,← he]
  refine mul_le_mul ?_ ?_ (Real.exp_pos _).le (by positivity)
  · apply (Real.le_sqrt (Real.exp_pos _).le (Nat.cast_nonneg _)).mpr
    rw [← Real.exp_natCast_mul,show (↑(2:ℕ):ℝ) * (cΩ * ↑(2*Ω d)) =
        Real.log 2 * (Ω d:ℝ) by push_cast; unfold cΩ; ring,he]
    exact_mod_cast two_pow_omega hd
  · exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
      (show cΩ ≤ Real.log 2 by
        have h := cΩ_pos
        unfold cΩ at *
        linarith) (Nat.cast_nonneg _))

def omegaConstant : ℝ := ∑' n : ℕ, 1/(n:ℝ)^(3/2:ℝ)

theorem omegaConstant_nn : 0 ≤ omegaConstant := tsum_nonneg fun _ => by positivity

theorem omega_harmonic (hU : 1 ≤ U) :
    ∑ n ∈ moduli U, Real.exp (cΩ * (Ω n:ℝ)) / n ≤ omegaConstant * (1+Real.log U)^2 := by
  let f (n : ℕ) := 1/(n:ℝ)^(3/2:ℝ)
  let g (m : ℕ) := τ m / m
  have hf : ∑ d ∈ moduli U, f d ≤ omegaConstant :=
    Summable.sum_le_tsum _ (fun _ _ => by unfold f; positivity)
      (Real.summable_one_div_nat_rpow.mpr (by norm_num))
  have hg : ∑ m ∈ moduli U, g m ≤ (1+Real.log U)^2 := by
    simpa [g] using harmonic_τ hU 1
  refine le_trans ?_ (mul_le_mul hf hg (sum_nonneg fun m _ =>
    div_nonneg (τ_nn _) (Nat.cast_nonneg _)) omegaConstant_nn)
  rw [sum_mul_sum]
  let T := moduli U ×ˢ moduli U
  have ht := sum_by_witness (moduli U) T (fun p => p.1^2 * p.2)
    (fun n => Real.exp (cΩ * (Ω n:ℝ)) / n) (fun p => f p.1*g p.2)
    (fun p _ => mul_nonneg (by unfold f; positivity) (div_nonneg (τ_nn _) (Nat.cast_nonneg _)))
  rw [← sum_product']
  apply ht
  intro n hn
  obtain ⟨d,m,rfl,hm⟩ := exists_sq_mul_squarefree n
  have hd := divisor_mem hn (show d ∣ d^2*m by rw [sq]; exact dvd_mul_of_dvd_left (dvd_mul_right ..) _)
  have hp := (mem_moduli.mp hd).1
  refine ⟨(d,m),mem_product.mpr ⟨hd,divisor_mem hn (dvd_mul_left ..)⟩,rfl,?_⟩
  have hd' : 0 < (d:ℝ) := by exact_mod_cast hp
  apply (div_le_div_of_nonneg_right (omega_split_weight hm hp) (Nat.cast_nonneg _)).trans_eq
  have e : (d:ℝ)^(3/2:ℝ) * √(d:ℝ) = (d:ℝ)^2 := by
    rw [Real.sqrt_eq_rpow,← Real.rpow_add hd',show (3/2:ℝ)+1/2=2 by norm_num,Real.rpow_two]
  dsimp only [f,g]
  rw [Nat.cast_mul,Nat.cast_pow,← e]
  have hs := Real.sqrt_pos.mpr hd'
  have hm' : 0 < (m:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hm.ne_zero
  field_simp

end
end EHWindow
