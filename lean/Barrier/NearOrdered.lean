import Barrier.NearBound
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

def functional (P : Finset S) (η W H F : Alg d) (s t : ℝ) : Alg d →L[ℂ] ℂ :=
  LinearMap.toContinuousLinearMap {
    toFun := fun Y => sample P η W H F Y s (t*Complex.I)
    map_add' := by intros; simp only [sample,Matrix.mul_add,trace_add]
    map_smul' := by intros; simp only [sample,Matrix.mul_smul,trace_smul,RingHom.id_apply] }

theorem fee (h : State η) (hp : η.PosDef) (hw : W ∈ unitary (Alg d))
    (hH : State H) (hh : H.PosDef) (hxy : Supported d Rᶜ H)
    (s t : ℝ) (hc : 0 ≤ c) (he : averageOut P (averageOut R (sqr η F)) ≤ c • averageOut P H) :
    Fee R P (functional P η W H F s t) (Real.sqrt c) :=
  fun _ _ hL hR => dominated_test h hp hw hH hh hxy hL hR s t hc he

theorem full_cost (hl : Supported d Rᶜ L) (hr : Supported d Pᶜ A₂)
    (hu : L ∈ unitary (Alg d)) (hv : A₂ ∈ unitary (Alg d))
    (he : ∀ M : ℝ, 0 ≤ M → Cost R P M (N-L*A₂) c) :
    ∀ M : ℝ, 0 ≤ M → Cost R P M N (1+c) := by
  have := config_ne d
  intro M hm
  have ha : Cost R P M (L*A₂) 1 := by
    intro φ hφ
    exact (hφ.atom _ _ hl hr).trans_eq (by
      rw [CStarRing.norm_of_mem_unitary hu,CStarRing.norm_of_mem_unitary hv,one_mul])
  simpa only [add_sub_cancel] using ha.add (he M hm)

theorem sample_diff (P : Finset S) (η W H F V N T : Alg d) (s t : ℝ) :
    sample P η W H F N s (t*Complex.I) - sample P η W H V T s (t*Complex.I) =
      sample P η W H (F-V) N s (t*Complex.I) + sample P η W H V (N-T) s (t*Complex.I) := by
  simp only [sample,Matrix.mul_sub,avg_sub,Matrix.sub_mul,trace_sub]
  abel

theorem ordered_change {V : Alg d}
    (h : State η) (hp : η.PosDef) (hw : W ∈ unitary (Alg d))
    (hH : State H) (hh : H.PosDef) (hxy : Supported d Rᶜ H)
    (s t : ℝ) (ha : 0 < a) (hb : 0 < b)
    (h₁ : averageOut P (averageOut R (sqr η (F-V))) ≤ a • averageOut P H)
    (h₂ : averageOut P (averageOut R (sqr η V)) ≤ b • averageOut P H)
    (hl : Supported d Rᶜ L) (hr : Supported d Pᶜ A₂)
    (hu : L ∈ unitary (Alg d)) (hv : A₂ ∈ unitary (Alg d))
    (he : ∀ M : ℝ, 0 ≤ M → Cost R P M (N-L*A₂) c) :
    ‖sample P η W H F N s (t*Complex.I) - sample P η W H V (L*A₂) s (t*Complex.I)‖ ≤
      Real.sqrt a * (1+c) + Real.sqrt b * c := by
  rw [sample_diff]
  apply (norm_add_le _ _).trans
  exact add_le_add ((fee h hp hw hH hh hxy s t ha.le h₁).use (Real.sqrt_pos.mpr ha)
    (full_cost hl hr hu hv he)) ((fee h hp hw hH hh hxy s t hb.le h₂).use
      (Real.sqrt_pos.mpr hb) he)

end Barrier.Multi


