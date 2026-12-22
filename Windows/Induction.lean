module

public import Windows.Progressions
public import Windows.DirSeries
import PrimeVariance.Conductors
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open Finset Filter
open scoped Real Classical ComplexConjugate Topology
noncomputable section
namespace EHWindow
@[expose] public section

open scoped ArithmeticFunction
open DirichletCharacter
variable {b t : ℝ} {q n L r : ℕ} {χ : DC q}


/-! # Conductor transfer and inversion

For a fixed reduced class, restrict it compatibly to all divisors.
This makes Möbius inversion applicable before the maximum is taken. -/

def down (a : UnitClass q) (r : ℕ) : UnitClass r :=
  if h : r ∣ q then ZMod.unitsMap h a else 1

theorem down_of_dvd (a : UnitClass q) (hr : r ∣ q) :
    down a r = ZMod.unitsMap hr a := by simp [down,hr]

@[simp] theorem down_self (a : UnitClass q) : down a q = a := by
  rw [down_of_dvd _ (dvd_refl q),ZMod.unitsMap_self]
  rfl

theorem down_down (a : UnitClass q) (hr : r ∣ q) (hn : n ∣ r) :
    down (down a r) n = down a n := by
  rw [down_of_dvd _ hr,down_of_dvd _ hn,down_of_dvd _ (hn.trans hr),
    ← MonoidHom.comp_apply,ZMod.unitsMap_comp]

def U (b : ℝ) (L : ℕ) (t : ℝ) (a : UnitClass q) :=
  ∑ r ∈ q.divisors, P b L t (down a r)

def Umax (b : ℝ) (L : ℕ) (t : ℝ) (q : ℕ) := maxNorm (U (q:=q) b L t)

theorem Umax_nn (b : ℝ) (L : ℕ) (t : ℝ) (q : ℕ) : 0 ≤ Umax b L t q := maxNorm_nn _

theorem Umax_le (b : ℝ) (L : ℕ) (t : ℝ) (q : ℕ) :
    Umax b L t q ≤ ∑ r ∈ q.divisors, Pmax b L t r := by
  refine maxNorm_le.mpr fun a => (norm_sum_le _ _).trans ?_
  exact sum_le_sum fun r _ => norm_le_maxNorm _ _

variable [NeZero q]

theorem P_inversion (b : ℝ) (L : ℕ) (t : ℝ) (a : UnitClass q) :
    P b L t a =
      ∑ r ∈ q.divisors, (ArithmeticFunction.moebius (q/r) : ℂ)*U b L t (down a r) := by
  let f := fun r => P b L t (down a r)
  let g := fun m : ℕ => ∑ r ∈ m.divisors, f r
  have he := (ArithmeticFunction.sum_eq_iff_sum_mul_moebius_eq (f:=f) (g:=g)).mp
    (fun _ _ => rfl) q (NeZero.pos _)
  rw [← Nat.sum_divisorsAntidiagonal' (fun d r =>
    (ArithmeticFunction.moebius d : ℂ) * U b L t (down a r))]
  change _ = ∑ p ∈ q.divisorsAntidiagonal,
    (ArithmeticFunction.moebius p.1 : ℂ) * U b L t (down a p.2)
  have he' : P b L t a = f q := by simp [f]
  rw [he',← he]
  refine sum_congr rfl fun p hp => ?_
  have hd : p.2 ∣ q := by
    rw [← (Nat.mem_divisorsAntidiagonal.mp hp).1]
    exact dvd_mul_left ..
  congr 1
  exact sum_congr rfl fun i hi => by rw [down_down a hd (Nat.dvd_of_mem_divisors hi)]

theorem Pmax_le (b : ℝ) (L : ℕ) (t : ℝ) :
    Pmax b L t q ≤ ∑ r ∈ q.divisors, Umax b L t r := by
  apply maxNorm_le.mpr
  intro a
  rw [P_inversion]
  refine (norm_sum_le _ _).trans (sum_le_sum fun r _ => ?_)
  rw [norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (PrimeVariance.norm_moebius_le _)).trans
    (norm_le_maxNorm _ _)

theorem φ_complex (q : ℕ) : (φ q:ℂ) = q.totient := by simp [φ]

theorem weighted_orthogonality (hb : Admissible b) (hL : 0 < L)
    (t : ℝ) (a : UnitClass q) :
    ∑ χ : DC q, conj (χ a.val) * primeTwist b L t χ =
      (φ q:ℂ)*D b L t a + pole b L t := by
  have hn : (φ q:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr φ_pos.ne'
  rw [D,mul_sub,mul_div_cancel₀ _ hn,sub_add_cancel,← tsum_mul_left]
  simp only [primeTwist,← tsum_mul_left]
  rw [← Summable.tsum_finsetSum (f:=fun (χ : DC q) (n : ℕ) => conj (χ a.val) *
    (χ n * primeTerm b L t n)) (fun χ _ => (char_summable hb hL t χ).mul_left _)]
  apply tsum_congr
  intro n
  simp only [← mul_assoc,← sum_mul]
  simp_rw [← show ∀ χ : DC q, χ a.val⁻¹ = conj (χ a.val) from
    fun χ => PrimeVariance.char_inv χ a.val a.isUnit]
  rw [sum_char_inv_mul_char_eq ℂ a.isUnit,φ_complex]
  unfold mark
  split <;> simp

theorem conductor_count :
    ∑ r ∈ q.divisors, ((prim r).card:ℝ) = φ q := by
  have h := PrimeVariance.sum_conductors (q:=q) (fun _ => (1:ℝ)) (fun _ _ => (1:ℝ))
    (fun _ _ _ _ => rfl)
  simpa only [sum_const,nsmul_eq_mul,mul_one,card_univ,card_DC,φ,prim,PrimeVariance.primitive]
    using h.symm

theorem pole_once (b : ℝ) (L : ℕ) (t : ℝ) (a : UnitClass q) :
    (∑ r ∈ q.divisors, ∑ χ ∈ prim r, conj (χ (down a r).val) *
      (if r = 1 then pole b L t else 0)) = pole b L t := by
  rw [sum_eq_single_of_mem 1 (Nat.one_mem_divisors.mpr (NeZero.ne _))]
  · have he : prim 1 = {1} := by
      ext χ
      rw [mem_prim,mem_singleton,Subsingleton.elim χ 1]
      simp [isPrimitive_def,conductor_one]
    rw [he,sum_singleton,MulChar.one_apply (down a 1).isUnit]
    simp
  · intro r _ hr
    simp [hr]

theorem transfer (hb : Admissible b) (hL : 0 < L) (t : ℝ) (a : UnitClass q)
    {E : ℝ} (he : ∀ r (hr : r ∣ q), ∀ χ ∈ prim r,
       ‖primeTwist b L t (changeLevel hr χ) -
         ((if r = 1 then pole b L t else 0) - root L * Z b L t χ)‖ ≤ E) :
    ‖(φ q : ℂ)*D b L t a + root L*U b L t a‖ ≤ φ q * E := by
  let f := fun χ : DC q => conj (χ a.val) * primeTwist b L t χ
  have hm (χ : DC q) (_ : χ ∈ univ) : χ.conductor ∈ q.divisors :=
    Nat.mem_divisors.mpr ⟨χ.conductor_dvd_level,NeZero.ne _⟩
  have ha : (φ q:ℂ)*D b L t a + root L*U b L t a =
      ∑ χ : DC q, f χ - pole b L t + root L*U b L t a := by
    rw [show (∑ χ, f χ) = _ from weighted_orthogonality hb hL t a,add_sub_cancel_right]
  rw [ha,← sum_fiberwise_of_maps_to hm f,← pole_once b L t a,U,mul_sum,← sum_sub_distrib,
    ← sum_add_distrib,← conductor_count,sum_mul]
  refine (norm_sum_le _ _).trans (sum_le_sum fun r hr => ?_)
  have hd := Nat.dvd_of_mem_divisors hr
  rw [PrimeVariance.sum_conductor hd f]
  change ‖(∑ χ ∈ prim r, f (changeLevel hd χ)) - _ + (root L:ℂ) * _‖ ≤ _
  rw [P,mul_sum,← sum_sub_distrib,← sum_add_distrib,← nsmul_eq_mul,← sum_const]
  refine (norm_sum_le _ _).trans (sum_le_sum fun χ hχ => ?_)
  have hv : f (changeLevel hd χ) =
      conj (χ (down a r).val) * primeTwist b L t (changeLevel hd χ) := by
    rw [down_of_dvd a hd,ZMod.unitsMap_val]
    unfold f
    rw [changeLevel_eq_cast_of_dvd]
  rw [hv,phased,mul_left_comm (root L:ℂ),← mul_sub,← mul_add,sub_add,
    norm_mul,Complex.norm_conj,χ.unit_norm_eq_one,one_mul]
  exact he r hd χ hχ

end
end EHWindow
