import Barrier.GridBatch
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

def sites (d : Sites S) (m : Sites J) : Sites (S ⊕ J) where
  dim := Sum.elim d.dim m.dim
  pos x := by cases x with
    | inl a => exact d.pos a
    | inr a => exact m.pos a

def split (d : Sites S) (m : Sites J) : Config (sites d m) ≃ Config d × Config m where
  toFun x := (fun i => x (Sum.inl i), fun j => x (Sum.inr j))
  invFun x := fun i => match i with
    | .inl k => x.1 k
    | .inr k => x.2 k
  left_inv x := by funext i; cases i <;> rfl
  right_inv _ := rfl

def left (J : Type) [DecidableEq J] (U : Finset S) : Finset (S ⊕ J) :=
  U.image Sum.inl

def right (S : Type) [DecidableEq S] (W : Finset J) : Finset (S ⊕ J) :=
  W.image Sum.inr

@[simp] theorem left_mem {x : S} : Sum.inl x ∈ left J U ↔ x ∈ U := by simp [left]
@[simp] theorem right_mem {x : J} : Sum.inr x ∈ right S W ↔ x ∈ W := by simp [right]
@[simp] theorem left_out {x : J} : Sum.inr x ∉ left J U := by simp [left]
@[simp] theorem right_out {x : S} : Sum.inl x ∉ right S W := by simp [right]

def liftL (m : Sites J) (a : Register d U A) :
    Register (sites d m) (left J U) A where
  read x := a.read ((split d m x).1)
  onto y := by
    obtain ⟨x,rfl⟩ := a.onto y
    let t : Config m := fun i => ⟨0,m.pos i⟩
    exact ⟨(split d m).symm (x,t),rfl⟩
  same x y := by
    rw [a.same]
    constructor
    · rintro h (i|j) hi
      · exact h i (left_mem.mp hi)
      · exact False.elim (left_out hi)
    exact fun h i hi => h _ (left_mem.mpr hi)

def liftR (d : Sites S) (a : Register m W A) :
    Register (sites d m) (right S W) A where
  read x := a.read ((split d m x).2)
  onto y := by
    obtain ⟨x,rfl⟩ := a.onto y
    let t : Config d := fun i => ⟨0,d.pos i⟩
    exact ⟨(split d m).symm (t,x),rfl⟩
  same x y := by
    rw [a.same]
    constructor
    · rintro h (i|j) hi
      · exact False.elim (right_out hi)
      · exact h j (right_mem.mp hi)
    exact fun h i hi => h _ (right_mem.mpr hi)

end Joined

end Barrier.Assembly


