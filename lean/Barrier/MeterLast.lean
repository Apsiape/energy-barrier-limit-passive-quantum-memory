import Barrier.MeterTable
noncomputable section
open Matrix Filter Topology
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
open TwoD TwoD.B
namespace Barrier.Assembly
open Shell
set_option linter.unusedSectionVars false
variable {A B E F Y Z I : Type} [Fintype A] [Fintype B] [Fintype E] [Fintype F]
  [Fintype Y] [Fintype Z] [Fintype I] [DecidableEq A] [DecidableEq B] [DecidableEq E]
  [DecidableEq F] [DecidableEq Y] [DecidableEq Z] [DecidableEq I]

namespace Table


def read (P : Table E Z) (ρ : Op (A × B × E)) : Op (A × B × Z) :=
  regroup (P.scan (joinLeft ρ))

theorem read_state (P : Table E Z) {ρ : Op (A × B × E)} (h : State ρ) :
    State (P.read ρ) := (P.scan_state h.joinLeft).relabel _

theorem read_le (P : Table E Z) {ρ : Op (A × B × E)} (h : State ρ) :
    cmi (P.read ρ) ≤ cmi ρ := by
  let e : Z ≃ Fin P.pack.count := Fintype.equivFin Z
  have he : P.read ρ = localPerm (answered P.pack ρ) (Equiv.refl A)
      ((Equiv.refl B).prodCongr e) := by
    ext ⟨a,b,i⟩ ⟨c,d,j⟩
    change (if i = j then ∑ u, ∑ v, P.effect i u v * ρ (a,b,v) (c,d,u) else 0) =
      observe P.pack ρ (a,e i,b) (c,e j,d)
    rw [observe_entry]
    simp only [show e i = e j ↔ i = j from e.injective.eq_iff,
      show P.pack.effect (e i) = P.effect i from congrArg P.effect
        ((Fintype.equivFin Z).symm_apply_apply i)]
    simp [trace,Matrix.mul_apply]
  rw [he,cmi_relabel (h.answered P.pack)]
  exact cmi_answered P.pack h

/-- Keep the near factor F of the endpoint while measuring the far factor E. -/
def keep (P : Table E Z) (ρ : Op (A × B × F × E)) :=
  (P.read (moveRight ρ)).submatrix
    ((Equiv.refl A).prodCongr (Equiv.prodAssoc B F Z).symm)
    ((Equiv.refl A).prodCongr (Equiv.prodAssoc B F Z).symm)

theorem keep_state (P : Table E Z) {ρ : Op (A × B × F × E)} (h : State ρ) :
    State (P.keep ρ) := (P.read_state h.moveRight).relabel _

theorem keep_drop (P : Table E Z) (ρ : Op (A × B × F × E)) :
    thinRight (P.keep ρ) = thinRight ρ := by
  ext ⟨a,b,x⟩ ⟨c,d,y⟩
  exact congrArg (fun X => X (a,b,x) (c,d,y)) (P.forget (joinLeft (moveRight ρ)))

theorem keep_le (P : Table E Z) {ρ : Op (A × B × F × E)} (h : State ρ) :
    cmi (P.keep ρ) ≤ cmi ρ := by
  rw [cmi_chain_right (P.keep_state h),cmi_chain_right h,keep_drop]
  exact add_le_add le_rfl (P.read_le h.moveRight)

end Table

end Barrier.Assembly


