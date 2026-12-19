import Barrier.AuxBound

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


theorem optimal_branches {ρ : Op (A × B)} (h : State ρ) :
    ∃ (n : ℕ) (X : Fin n → Op (A × B)), (∀ i, (X i).PosSemidef) ∧
      (∑ i, X i) = ρ ∧ (∑ i, branchH (dropL (X i))) = EF ρ := by
  obtain ⟨n,p,φ,hp,hm,he⟩ := h.EF_minimum.1
  refine ⟨n,fun i => p.p i • φ i,fun i =>
    (smul_nonneg (p.nonneg i) (hp i).1.1.nonneg).posSemidef,hm,?_⟩
  rw [he]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [show dropL (p.p i • φ i) = p.p i • dropL (φ i) from QIT.ptrL_rsmul _ _,
    branchH_scale (hp i).1.right.1,(hp i).1.right.branchH_eq,(hp i).equal_entropy]

def auxPurifier (ψ : Op (A × M × E)) :=
  ψ.submatrix ((Equiv.prodAssoc A E M).trans (Equiv.prodCongr (Equiv.refl A) (Equiv.prodComm E M)))
    ((Equiv.prodAssoc A E M).trans (Equiv.prodCongr (Equiv.refl A) (Equiv.prodComm E M)))

theorem read_aux (Q : POVM M) {ψ : Op (A × M × E)} (h : State ψ) :
    remaining Q (leftTwo ψ) = readCost Q (auxPurifier ψ) := by
  have hp : State (auxPurifier ψ) := h.relabel _
  rw [readCost_sum hp,remaining]
  refine Finset.sum_congr rfl fun i _ => ?_
  have he : steer (leftTwo ψ) (Q.effect i) = dropR (steer (auxPurifier ψ) (Q.effect i)) := by
    ext a b
    simp only [steer,leftTwo,dropR,of_apply,Finset.mul_sum]
    conv_lhs =>
      arg 2; ext
      rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    rfl
  rw [he,branchH,mass]
  exact congrArg (fun z : ℂ => H (dropR (steer (auxPurifier ψ) (Q.effect i))) -
    Real.negMulLog z.re) (QIT.trace_ptrR _)

theorem optimal_auxiliary {ψ : Op (A × M × E)} (h : Pure ψ) :
    ∃ Q : POVM M, remaining Q (leftTwo ψ) = EF (ends ψ) := by
  have hp : Pure (auxPurifier ψ) := h.relabel _
  obtain ⟨Q,hQ⟩ := optimal_readCost hp
  exact ⟨Q,(read_aux Q h.1).trans hQ⟩

theorem Pure.copied {ψ : Op (A × B)} (h : Pure ψ) (q : ℕ) : Pure (copies ψ q) := by
  refine ⟨h.1.copied q,?_⟩
  obtain ⟨_,v,rfl⟩ := h
  refine ⟨fun x => ∏ i, v (x.1 i,x.2 i),?_⟩
  ext x y
  simp [copies,vecMulVec_apply,Finset.prod_mul_distrib,star_prod]

def auxCopies (ψ : Op (A × M × E)) (q : ℕ) :=
  localPerm (copies ψ q) (Equiv.refl _) (zipReg M E q)

theorem auxCopies_left (ψ : Op (A × M × E)) (q : ℕ) :
    leftTwo (auxCopies ψ q) = copies (leftTwo ψ) q := by
  ext a b
  exact (Fintype.prod_sum (fun i e => ψ (a.1 i,a.2 i,e) (b.1 i,b.2 i,e))).symm

theorem auxCopies_ends (ψ : Op (A × M × E)) (q : ℕ) :
    ends (auxCopies ψ q) = copies (ends ψ) q := by
  ext a b
  exact (Fintype.prod_sum (fun i m => ψ (a.1 i,m,a.2 i) (b.1 i,m,b.2 i))).symm

theorem optimal_aux_block {ψ : Op (A × M × E)} (h : Pure ψ) (q : ℕ) :
    ∃ Q : POVM (Fin q → M), remaining Q (copies (leftTwo ψ) q) = EF (copies (ends ψ) q) := by
  have hp : Pure (auxCopies ψ q) := (h.copied q).relabel _
  rw [← auxCopies_left,← auxCopies_ends]
  exact optimal_auxiliary hp

end Barrier


