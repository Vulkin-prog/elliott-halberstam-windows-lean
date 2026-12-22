module

public import Windows.Gram
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open Finset Filter
open scoped Real Classical ComplexConjugate Topology
noncomputable section
namespace EHWindow
@[expose] public section

open PrimeVariance (phase phase_add phase_norm phase_sub phase_neg phase_eq_one phase_sum)

namespace Sieve

variable {c d k n m H D N M : ℕ} {x y : ℚ} {B Q : ℝ}
variable {s : Finset ℕ} {f g : ℕ → ℂ}

/-! # Orthogonal projection onto short lists of frequencies on blocks -/

abbrev VectorOn (s : Finset ℕ) := EuclideanSpace ℂ ↥s

def restrictTo (s : Finset ℕ) (f : ℕ → ℂ) : VectorOn s :=
  WithLp.toLp 2 (fun n : ↥s => f n)

def space (D : ℕ) (s : Finset ℕ) : Submodule ℂ (VectorOn s) where
  carrier := { v | ∃ b : ℚ → ℂ, ∀ n : ↥s, v n = synth (spectrum D) id b n }
  zero_mem' := ⟨0,fun _ => by simp [synth]⟩
  add_mem' := by
    rintro u v ⟨a,ha⟩ ⟨b,hb⟩
    exact ⟨a+b,fun n => by simp [ha,hb,synth,add_mul,sum_add_distrib]⟩
  smul_mem' := by
    rintro c u ⟨b,hb⟩
    exact ⟨c • b,fun n => by simp [hb,synth,mul_sum,mul_assoc]⟩

theorem tone_mem (s : Finset ℕ) (hx : x ∈ spectrum D) :
    restrictTo s (tone x) ∈ space D s := by
  refine ⟨fun y => if y=x then 1 else 0,fun n => ?_⟩
  simp [restrictTo,synth,ite_mul,hx]

def patch (D : ℕ) (s : Finset ℕ) (f : ℕ → ℂ) (n : ℕ) : ℂ :=
  if hn : n ∈ s then (space D s).starProjection (restrictTo s f) ⟨n,hn⟩ else 0

def project (D H : ℕ) (f : ℕ → ℂ) (n : ℕ) : ℂ := patch D (block H (idx H n)) f n

theorem patch_eq {j : ℕ} (hm : m ∈ block H j) (D : ℕ) (f : ℕ → ℂ) :
    project D H f m = patch D (block H j) f m := by rw [project,idx_eq hm]

theorem patch_restrict (D : ℕ) (s : Finset ℕ) (f : ℕ → ℂ) :
    restrictTo s (patch D s f) = (space D s).starProjection (restrictTo s f) := by
  ext n
  simp [restrictTo,patch]

theorem project_restrict (D H j : ℕ) (f : ℕ → ℂ) :
    restrictTo (block H j) (project D H f) =
      (space D (block H j)).starProjection (restrictTo (block H j) f) := by
  rw [← patch_restrict]
  ext n
  exact patch_eq n.property D f

theorem project_mem (D H j : ℕ) (f : ℕ → ℂ) :
    restrictTo (block H j) (project D H f) ∈ space D (block H j) := by
  rw [project_restrict]
  exact Submodule.starProjection_apply_mem _ _

theorem project_rep (D H j : ℕ) (f : ℕ → ℂ) :
    ∃ b : ℚ → ℂ, ∀ n ∈ block H j, project D H f n = synth (spectrum D) id b n := by
  obtain ⟨b,h⟩ := project_mem D H j f
  exact ⟨b,fun n hn => h ⟨n,hn⟩⟩

theorem project_orthogonal {j : ℕ} (hg : restrictTo (block H j) g ∈ space D (block H j))
    (f : ℕ → ℂ) :
    ∑ n ∈ block H j, (f n - project D H f n)*conj (g n) = 0 := by
  let s := block H j
  let K := space D s
  have he := (K.mem_orthogonal _).mp (K.sub_starProjection_mem_orthogonal (restrictTo s f))
    (restrictTo s g) hg
  rw [← project_restrict] at he
  rw [sum_subtype (block H j) (fun _ => Iff.rfl)]
  simpa only [PiLp.inner_apply,RCLike.inner_apply,PiLp.sub_apply,restrictTo,
    PiLp.toLp_apply] using he

theorem project_identity (D H j : ℕ) (f : ℕ → ℂ) :
    ∑ n ∈ block H j, f n * conj (project D H f n) =
      (mass (block H j) (project D H f) : ℂ) := by
  have he := project_orthogonal (project_mem D H j f) f
  simp only [sub_mul,sum_sub_distrib,sub_eq_zero] at he
  rw [he,mass,Complex.ofReal_sum]
  exact sum_congr rfl fun _ _ => by rw [Complex.mul_conj',Complex.ofReal_pow]

theorem mass_restrict (s : Finset ℕ) (f : ℕ → ℂ) :
    mass s f = ‖restrictTo s f‖^2 := by
  rw [EuclideanSpace.norm_sq_eq,mass,sum_subtype s (fun _ => Iff.rfl)]
  rfl

theorem project_contractive (h : H ∣ M) (D : ℕ) (f : ℕ → ℂ) :
    mass (Icc 1 M) (project D H f) ≤ mass (Icc 1 M) f := by
  rw [mass,mass,sum_blocks h,sum_blocks h]
  refine sum_le_sum fun j _ => ?_
  change mass _ _ ≤ mass _ _
  rw [mass_restrict,mass_restrict,project_restrict]
  exact pow_le_pow_left₀ (norm_nonneg _) (Submodule.norm_starProjection_apply_le _ _) 2

def BlockZero (D H : ℕ) (g : ℕ → ℂ) : Prop :=
  ∀ j, ∀ x ∈ spectrum D, ∑ n ∈ block H j, g n * conj (tone x n) = 0

theorem residual_zero (D H : ℕ) (f : ℕ → ℂ) : BlockZero D H (f - project D H f) :=
  fun _ _ hx => project_orthogonal (tone_mem _ hx) f

theorem BlockZero.coarse {D' H' : ℕ} (h : BlockZero D' H' g)
    (hd : D ≤ D') (hh : H' ∣ H) : BlockZero D H g := by
  intro j x hx
  obtain ⟨hr,hx⟩ := mem_spectrum.mp hx
  rw [sum_subblocks hh]
  exact sum_eq_zero fun _ _ => h _ x (mem_spectrum.mpr ⟨hr,hx.trans hd⟩)

theorem BlockZero.sub (hf : BlockZero D H f) (hg : BlockZero D H g) :
    BlockZero D H (f-g) := by
  intro j x hx
  simp only [Pi.sub_apply,sub_mul,sum_sub_distrib,hf j x hx,hg j x hx,sub_self]

theorem nested_zero {D' H' : ℕ} (hd : D ≤ D') (hh : H' ∣ H) (f : ℕ → ℂ) :
    BlockZero D H (project D' H' f - project D H f) := by
  have he := (residual_zero D H f).sub ((residual_zero D' H' f).coarse hd hh)
  rwa [sub_sub_sub_cancel_left] at he

theorem BlockZero.freq (hf : BlockZero D H f) (hm : H ∣ M) {x : ℚ} (hx : x ∈ spectrum D) :
    ∑ n ∈ Icc 1 M, f n * conj (tone x n) = 0 := by
  rw [sum_blocks hm]
  exact sum_eq_zero fun _ _ => hf _ x hx

theorem BlockZero.progression (hf : BlockZero D H f) {c : ℕ} (hc : 0 < c) (hd : c ≤ D)
    (j n : ℕ) :
    ∑ m ∈ block H j, f m * (if c ∣ delta m n then (1:ℂ) else 0) = 0 := by
  apply mul_left_cancel₀ (show (c:ℂ) ≠ 0 by exact_mod_cast hc.ne')
  rw [mul_zero,mul_sum]
  have h (m : ℕ) : (c:ℂ) * (f m * (if c ∣ delta m n then (1:ℂ) else 0)) =
      ∑ x ∈ mesh c, (f m * conj (tone x m)) * tone x n := by
    conv_rhs =>
      arg 2; ext x; rw [mul_assoc,mul_comm (conj _)]
    rw [← mul_sum,mesh_orthogonal hc,delta_comm n m]
    split <;> ring
  simp_rw [h]
  rw [sum_comm]
  apply sum_eq_zero
  intro x hx
  have hx' : x ∈ spectrum D := mem_biUnion.mpr ⟨c,mem_Icc.mpr ⟨hc,hd⟩,hx⟩
  rw [← sum_mul,hf j x hx',zero_mul]

end Sieve

end
end EHWindow
