import Barrier.TapRegisters
noncomputable section
open Matrix MeasureTheory Filter Topology Set
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
open TwoD TwoD.B
namespace Barrier.Grid
open Shell Shell.Plane Propagation
set_option linter.unusedSectionVars false
variable {μ : Micro} {L n h w r : ℕ} {periodic : Bool} {x y : Fin L} {i j : Fin n}
  {p q : Point μ L} {V U : Set (Point μ L)} {c b : Bool}

namespace Layout
open Schatten
variable {S : Type} [Fintype S] [DecidableEq S] {d : Sites S} {H : Interaction d}
  {loc : S → Point μ L} {R : Finset S} {z : S}
variable {G : Layout μ L h w}

open Register RingRecord DoubleCut
variable {ρ : Alg d} {C₀ c₀ : ℝ}

open Assembly Assembly.Tap
variable (periodic : Bool) (loc : S → Point μ L) (R : Finset S) (a : G.Block) (d : Sites S)

def layoutEquiv :=
  ((innerRegister periodic loc R a d).division
    ((basic d _).extend ((basic d _).extend ((basic d _).extend
      (outerRegister periodic loc R a d) (nest periodic loc R a).fifth)
      (nest periodic loc R a).fourth) (nest periodic loc R a).third)).symm

def finalPair :=
  joinGap (nest periodic loc R a).fifth (last periodic loc R a) (basic d _) (basic d _)

def corePair :=
  (innerRegister periodic loc R a d).expand (basic d _) (nest periodic loc R a).third

def insideSix :=
  (corePair periodic loc R a d).expand (basic d _) (nest periodic loc R a).fourth

def pad :=
  (insideSix periodic loc R a d).expand (finalPair periodic loc R a d)
    ((nest periodic loc R a).fifth.trans (last periodic loc R a))

def unused :=
  Tap.relabel (Tap.omitBand (nest periodic loc R a).fourth
    ((nest periodic loc R a).fifth.trans (last periodic loc R a))
    (corePair periodic loc R a d) (finalPair periodic loc R a d)) (reorderIdle _ _ _ _)

def margin :=
  let r := nest periodic loc R a
  let u := joinGap r.first r.second (basic d _) (basic d _)
  let v := joinGap r.fourth (r.fifth.trans (last periodic loc R a)) (basic d _)
    (finalPair periodic loc R a d)
  Tap.relabel (joinGap (r.first.trans r.second)
    (r.third.trans (r.fourth.trans (r.fifth.trans (last periodic loc R a)))) u
    (joinGap r.third (r.fourth.trans (r.fifth.trans (last periodic loc R a))) (basic d _) v))
    (reorderRest _ _ _ _ _ _)

theorem view_eq (ρ : Alg d) : view periodic loc R a ρ =
    ρ.submatrix (layoutEquiv periodic loc R a d) (layoutEquiv periodic loc R a d) := rfl

theorem margin_read (b : Config d) :
    patchOf ((basic d (body loc R a)).read b) ((margin periodic loc R a d).read b) =
      (pad periodic loc R a d).read b := rfl

theorem pad_read (b : Config d) :
    fromPatch ((pad periodic loc R a d).read b) (restrictCfg (buffer periodic loc R a)ᶜ b) =
      (layoutEquiv periodic loc R a d).symm b := rfl

end Layout

end Barrier.Grid


