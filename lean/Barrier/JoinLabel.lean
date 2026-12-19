import Barrier.JoinTrace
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


open Register
namespace Joined
variable {S J : Type} [Fintype S] [DecidableEq S] [Fintype J] [DecidableEq J]
  {d : Sites S} {m : Sites J} {U V : Finset S} {W H₀ : Finset J}

def whole (m : Sites J) : Register m Finset.univ (Config m) where
  read := id
  onto := Function.surjective_id
  same a b := by simp [funext_iff]

def single (m : Sites J) (i : J) : Register m {i} (Local m i) where
  read a := a i
  onto z := ⟨Function.update (fun j => (⟨0,m.pos j⟩ : Local m j)) i z,
    Function.update_self _ _ _⟩
  same a b := by simp

def others (m : Sites J) (i : J) :
    Register m ({i}ᶜ : Finset J) ((j : {j : J // j ≠ i}) → Local m j.val) where
  read a j := a j.val
  onto f := by
    let e := Equiv.piSplitAt i (Local m)
    refine ⟨e.symm (⟨0,m.pos i⟩,f),?_⟩
    exact congrArg Prod.snd (e.apply_symm_apply (⟨0,m.pos i⟩,f))
  same a b := by
    constructor
    · intro h j hj
      exact congrFun h ⟨j,by simpa using hj⟩
    exact fun h => funext fun j => h j.val (by simpa using j.property)

end Joined

end Barrier.Assembly


