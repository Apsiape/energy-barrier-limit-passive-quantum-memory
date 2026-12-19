import Barrier.SmoothFloor
noncomputable section
open Matrix TwoD TwoD.B Set MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace Barrier.Multi
open SquareTrace Schatten
set_option linter.unusedSectionVars false
variable {A B D : Type} [Fintype A] [Fintype B] [Fintype D]
  [DecidableEq A] [DecidableEq B] [DecidableEq D]
variable {ρ σ τ X Y T U V : Op A} {a b c u v s t p q r : ℝ}
variable {f g : ℝ → Op A}

open Block Propagation
variable {S : Type} [Fintype S] [DecidableEq S] {d : Sites S}
variable {H η ξ : Alg d} {B₀ : Block.Circuit d} {m T₀ : ℝ}

open Thermal Thermal.Visible
open scoped ComplexConjugate
variable {I : Type} [Fintype I] {P Q R : Finset S} {z : ℂ}
variable {J K : I → Alg d} {W G L M N : Alg d}

open Example
variable {A₁ A₂ F D₁ : Alg d}

open Thermal.Band Schedule
variable {μ : Micro} {n w : ℕ} {loc : S → Point μ n} {periodic : Bool}
variable {ℓ : S → ℕ} {h : Interaction d}

variable {δ : ℝ}


theorem affine_power (h : X.PosSemidef) (hp : 0 ≤ p)
    (he : ∀ x : ℝ, 0 ≤ x → (a*x+b)^p ≤ x^p+c) :
    positivePower (a • X + b • (1:Op A)) p ≤ positivePower X p + c • (1:Op A) := by
  let F := fun x : ℝ => x^p
  let G := fun x : ℝ => a*x+b
  have hf : Continuous F := continuous_id.rpow_const fun _ => Or.inr hp
  have hg : Continuous G := by unfold G; fun_prop
  have hm : cfc G X = a • X + b • (1:Op A) := by
    erw [show G = fun x => a*x+b from rfl, cfc_add_const b (a * ·) X
      (Houghton.spec_continuousOn _ _) h.isHermitian,cfc_const_mul_id a X h.isHermitian,
      Algebra.algebraMap_eq_smul_one]
  have hn : cfc (fun x => F x+c) X = positivePower X p + c • (1:Op A) := by
    erw [cfc_add_const c F X hf.continuousOn h.isHermitian,Algebra.algebraMap_eq_smul_one]
    rfl
  erw [← hm,← hn,positivePower,← cfc_comp' F G X hf.continuousOn hg.continuousOn h.isHermitian]
  exact (cfc_le_iff _ _ _ (Houghton.spec_continuousOn _ _) (Houghton.spec_continuousOn _ _)
    h.isHermitian).mpr fun x hx => he x (spectrum_nonneg_of_nonneg h.nonneg hx)

theorem dust_power (h : State ρ) (hp : 1 ≤ p) (hδ : 0 ≤ δ) (ht : δ ≤ 1) :
    positivePower (dust ρ δ) p ≤ positivePower ρ p + δ • (1:Op A) := by
  have := h.inhabited
  let D := (Fintype.card A:ℝ)⁻¹
  have hd : 0 ≤ D := by unfold D; positivity
  have hd' : D ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast Fintype.card_pos)
  rw [dust,white,smul_smul]
  apply affine_power h.1 (zero_le_one.trans hp)
  intro x hx
  have he := (convexOn_rpow hp).2 (show x ∈ Ici (0:ℝ) from hx)
    (show D ∈ Ici (0:ℝ) from hd) (sub_nonneg.mpr ht) hδ (sub_add_cancel 1 δ)
  simp only [smul_eq_mul] at he
  apply he.trans
  exact add_le_add (mul_le_of_le_one_left (Real.rpow_nonneg hx _) (by linarith))
    (mul_le_of_le_one_right hδ (Real.rpow_le_one hd hd' (zero_le_one.trans hp)))

theorem shift_power (h : X.PosSemidef) (hp : 0 ≤ p) (hp' : p ≤ 1) (ht : 0 ≤ t) :
    positivePower (X+t • (1:Op A)) p ≤ positivePower X p + (t^p) • (1:Op A) := by
  simpa only [one_smul] using affine_power (a := 1) (b := t) (c := t^p) h hp
    (fun x hx => by rw [one_mul]; exact Real.rpow_add_le_add_rpow hx ht hp hp')


end Barrier.Multi


