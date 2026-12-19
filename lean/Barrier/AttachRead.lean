import Barrier.GridDensity

noncomputable section
open Matrix TwoD Set
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace Barrier
set_option linter.unusedSectionVars false
variable {A B S : Type} [Fintype A] [Fintype B] [Fintype S]
  [DecidableEq A] [DecidableEq B] [DecidableEq S]

open TwoD.B Schatten
namespace Ancilla
variable {d : Sites S} {P Q : Finset S} {h : Interaction d}
variable {μ : Micro} {L : ℕ} {periodic : Bool} {loc : S → Point μ L}
variable [Nonempty A]


open Shell Shell.Register Shell.Plane Assembly
variable {ρ : Op (A × Config d)} {p : ℝ}

def sysRead (A : Type) [Fintype A] [Nonempty A] (d : Sites S) :
    Register (sites A d) (here Finset.univ) (Config d) where
  read u := (split A d u).2
  onto v := by
    obtain ⟨a⟩ := ‹Nonempty A›
    exact ⟨(split A d).symm (a,v),congrArg Prod.snd ((split A d).apply_symm_apply (a,v))⟩
  same x y := by
    constructor
    · rintro e (_|i) hi
      · exact (none_out hi).elim
      exact congrFun e i
    · exact fun e => funext fun i => e (some i) (mem_here.mpr (Finset.mem_univ i))

def refRead (A : Type) [Fintype A] [Nonempty A] (d : Sites S) :
    Register (sites A d) (here Finset.univ)ᶜ A where
  read u := (split A d u).1
  onto v := by
    let t : Config d := fun i => ⟨0,d.pos i⟩
    exact ⟨(split A d).symm (v,t),congrArg Prod.fst ((split A d).apply_symm_apply (v,t))⟩
  same x y := by
    constructor
    · rintro e (_|i) hi
      · exact (Fintype.equivFin A).symm.injective e
      exact False.elim (Finset.mem_compl.mp hi (mem_here.mpr (Finset.mem_univ i)))
    · exact fun e => congrArg (Fintype.equivFin A).symm (e none (Finset.mem_compl.mpr none_out))

theorem ref_equiv (A : Type) [Fintype A] [Nonempty A] (d : Sites S) :
    reference (sysRead A d) (refRead A d) = (split A d).symm := by
  apply Equiv.ext
  intro x
  apply (split A d).injective
  rw [Equiv.apply_symm_apply]
  exact (reference (sysRead A d) (refRead A d)).symm_apply_apply x

theorem ref_restore (ρ : Op (A × Config d)) :
    let k := reference (sysRead A d) (refRead A d)
    (QIT.reindexHom (split A d) ρ).submatrix k k = ρ := by
  dsimp only
  rw [ref_equiv]
  ext x y
  change ρ (split A d ((split A d).symm x)) (split A d ((split A d).symm y)) = _
  simp

end Ancilla
end Barrier

