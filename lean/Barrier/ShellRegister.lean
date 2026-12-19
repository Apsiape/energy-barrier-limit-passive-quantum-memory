import Barrier.ShellCompare
noncomputable section
open Matrix MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
open TwoD TwoD.B
namespace Barrier.Shell
open Schatten Propagation SquareTrace
set_option linter.unusedSectionVars false
variable {S : Type} [Fintype S] [DecidableEq S] {d : Sites S} {h : Interaction d}
variable {μ : Micro} {L : ℕ} {periodic : Bool} {loc : S → Point μ L}
variable {R P X Y Q F : Finset S} {w u v : ℝ} {i j m : ℕ} {ρ σ : Alg d}

variable {A B C D : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D]

/-- A register is a relabelling of exactly the sites in X. -/
structure Register (d : Sites S) (X : Finset S) (A : Type) where
  read : Config d → A
  onto : Function.Surjective read
  same : ∀ x y, read x = read y ↔ ∀ i ∈ X, x i = y i

namespace Register

def basic (d : Sites S) (X : Finset S) : Register d X (Piece d X) where
  read := restrictCfg X
  onto a := ⟨extendCfg X a,by funext i; simp [restrictCfg,extendCfg,i.property]⟩
  same x y := by
    constructor
    · exact fun h i hi => congrFun h ⟨i,hi⟩
    · exact fun h => funext fun i => h i i.property

def pair (a : Register d X A) (b : Register d Y B)
    (hd : Disjoint X Y) (hu : ∀ i, i ∈ P ↔ i ∈ X ∨ i ∈ Y) : Register d P (A × B) where
  read x := (a.read x,b.read x)
  onto p := by
    obtain ⟨x,hx⟩ := a.onto p.1
    obtain ⟨y,hy⟩ := b.onto p.2
    let z : Config d := fun i => if i ∈ X then x i else y i
    refine ⟨z,Prod.ext (((a.same z x).mpr ?_).trans hx) (((b.same z y).mpr ?_).trans hy)⟩
    · intro i hi
      simp [z,hi]
    · intro i hi
      simp [z,Finset.disjoint_right.mp hd hi]
  same x y := by
    rw [Prod.mk.injEq, a.same, b.same]
    constructor
    · intro h i hi
      exact (hu i |>.mp hi).elim (h.1 i) (h.2 i)
    · exact fun h => ⟨fun i hi => h i ((hu i).mpr (Or.inl hi)),
        fun i hi => h i ((hu i).mpr (Or.inr hi))⟩

def naming (a : Register d X A) : Piece d X ≃ A :=
  Equiv.ofBijective (fun i => a.read (extendCfg X i)) (by
    constructor
    · intro i j hij
      funext k
      simpa [extendCfg,k.property] using (a.same _ _).mp hij k k.property
    · intro i
      obtain ⟨x,hx⟩ := a.onto i
      exact ⟨restrictCfg X x,((a.same _ x).mpr (by
        intro k hk
        simp [restrictCfg,extendCfg,hk])).trans hx⟩)

theorem naming_read (a : Register d X A) (x : Config d) :
    a.naming (restrictCfg X x) = a.read x := by
  apply (a.same _ _).mpr
  intro i hi
  simp [extendCfg,restrictCfg,hi]

def total (a : Register d Finset.univ A) : Config d ≃ A :=
  Equiv.ofBijective a.read ⟨fun x y he => funext fun i =>
    (a.same x y).mp he i (Finset.mem_univ _),a.onto⟩

end Register

end Barrier.Shell


