import Barrier.ScoreRead
noncomputable section
open Matrix Filter Topology
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
open TwoD TwoD.B
namespace Barrier.Uniform
open Assembly
set_option linter.unusedSectionVars false
variable {A B E F Y Z I : Type} [Fintype A] [Fintype B] [Fintype E] [Fintype F]
  [Fintype Y] [Fintype Z] [Fintype I] [DecidableEq A] [DecidableEq B] [DecidableEq E]
  [DecidableEq F] [DecidableEq Y] [DecidableEq Z] [DecidableEq I]



variable {C D S : Type} [Fintype C] [Fintype D] [Fintype S] [DecidableEq C] [DecidableEq D] [DecidableEq S]

variable {n : ℕ}

def draw (p : Prior n) (M : Fin n → POVM E) :
    Table E (Σ i, Fin (M i).count) where
  effect z := p.p z.1 • (M z.1).effect z.2
  pos z := (smul_nonneg (p.nonneg z.1) ((M z.1).pos z.2).nonneg).posSemidef
  complete := by
    rw [Fintype.sum_sigma]
    simp only [← Finset.smul_sum,POVM.complete,← Finset.sum_smul,p.norm,one_smul]

theorem lottery (p : Prior n) (M : Fin n → POVM E) {ψ : Op (A × B × E)} (h : State ψ) :
    cmi (observe (draw p M).pack ψ) =
      ∑ i, p.p i * cmi (observe (M i) ψ) := by
  rw [measured_sum h]
  let e := Fintype.equivFin (Σ i, Fin (M i).count)
  have ht := e.symm.sum_comp (fun z => contribution (branch ψ ((draw p M).effect z)))
  apply ht.trans
  rw [Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [measured_sum h,Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by
    change contribution (branch ψ (p.p i • (M i).effect j)) = _
    rw [branch_smul,contribution_smul (branch_psd h (M i) j)]

end Barrier.Uniform

