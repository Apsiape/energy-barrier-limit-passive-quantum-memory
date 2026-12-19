import Barrier.MixedSteer

noncomputable section
open Matrix TwoD Set
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace Barrier
set_option linter.unusedSectionVars false
variable {A B S : Type} [Fintype A] [Fintype B] [Fintype S]
  [DecidableEq A] [DecidableEq B] [DecidableEq S]

open Filter Topology SquareTrace
variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

variable {C D E F : Type} [Fintype C] [Fintype D] [Fintype E] [Fintype F]
  [DecidableEq C] [DecidableEq D] [DecidableEq E] [DecidableEq F]

variable {M : Type} [Fintype M] [DecidableEq M]


variable {U : Type} [Fintype U] [DecidableEq U]

def projectAU (X : Op ((A × M) × S × U)) := ends (regroup (ends X))

def amsuEquiv (A M S U B : Type) : (((A × M) × S × U) × B) ≃ A × M × S × U × B :=
  ⟨fun i => (i.1.1.1,i.1.1.2,i.1.2.1,i.1.2.2,i.2),
    fun i => (((i.1,i.2.1),i.2.2.1,i.2.2.2.1),i.2.2.2.2),fun _ => rfl,fun _ => rfl⟩

def amsuPure (ψ : Op (A × M × S × U × B)) :=
  ψ.submatrix (amsuEquiv A M S U B) (amsuEquiv A M S U B)

theorem project_read (ψ : Op (A × M × S × U × B)) (R : Op B) :
    projectAU (steer (amsuPure ψ) R) = branch (ends (ends ψ)) R := by
  ext i j
  simp only [projectAU,ends,regroup,amsuPure,steer,branch,of_apply,submatrix_apply,
    amsuEquiv,Equiv.coe_fn_mk,Equiv.prodAssoc_symm_apply,Finset.mul_sum]
  have hr {C D E : Type} [Fintype C] [Fintype D] [Fintype E] (f : C → D → E → ℂ) :
      (∑ c, ∑ d, ∑ e, f c d e) = ∑ e, ∑ c, ∑ d, f c d e := by
    conv_lhs =>
      arg 2; ext
      rw [Finset.sum_comm]
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  rw [hr]
  exact Finset.sum_congr rfl fun _ _ => hr _

theorem contribution_null : contribution (0 : Op (A × U)) = 0 := by
  simpa using contribution_smul (Matrix.PosSemidef.zero (n := A × U) (R := ℂ)) (0:ℝ)

/-- A finite decomposition of the whole complementary marginal, including
mixed branches, is attainable by a single measurement on B. -/
theorem read_on_one {ψ : Op (A × M × S × U × B)} (h : Pure ψ)
    {X : I → Op ((A × M) × S × U)} (hx : ∀ i, (X i).PosSemidef)
    (hs : ∑ i, X i = amsu ψ) :
    ∃ P : POVM B, cmi (observe P (ends (ends ψ))) = ∑ i, contribution (projectAU (X i)) := by
  have hp : Pure (amsuPure ψ) := h.relabel _
  obtain ⟨P,e,he,hz⟩ := mixed_on_purifier hp hx hs
  refine ⟨P,?_⟩
  rw [measured_sum h.1.outer.outer,← e.symm.sum_comp,Fintype.sum_option]
  simp_rw [← project_read,he,hz]
  have h0 : projectAU (0 : Op ((A × M) × S × U)) = 0 := by
    ext i j
    simp [projectAU,ends,regroup]
  rw [h0,contribution_null,zero_add]

end Barrier


