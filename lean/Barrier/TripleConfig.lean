import Barrier.MoveFee

noncomputable section
open Matrix TwoD Set
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace Barrier
set_option linter.unusedSectionVars false
variable {A B S : Type} [Fintype A] [Fintype B] [Fintype S]
  [DecidableEq A] [DecidableEq B] [DecidableEq S]

open TwoD.B Schatten
namespace Propagation
variable {d : Sites S} {F X Y : Finset S}
variable {H K J V W U R P T : Alg d}
variable {u v t p c M : ℝ}

open Filter Topology
variable {b C N τ : ℝ} {w : S → ℝ}

variable {a : Bounds} {β : ℝ} {h : Interaction d}

variable {μ : Micro} {L : ℕ} {periodic : Bool} {loc : S → Point μ L}

open SquareTrace
variable {φ : Alg d →L[ℂ] ℂ}


abbrev Triple (d : Sites S) (F X : Finset S) :=
  Piece d F × Piece d (F ∪ X)ᶜ × Piece d X

def defaultPiece (d : Sites S) (X : Finset S) : Piece d X :=
  fun x => ⟨0,d.pos x⟩

def assemble (d : Sites S) (F X : Finset S) (i : Triple d F X) : Config d :=
  fun x => if hf : x ∈ F then i.1 ⟨x,hf⟩ else
    if hx : x ∈ X then i.2.2 ⟨x,hx⟩ else i.2.1 ⟨x,by simp [hx,hf]⟩

def siteGrouping (d : Sites S) (hx : Disjoint X F) : Triple d F X ≃ Config d where
  toFun := assemble d F X
  invFun a := (restrictCfg F a,restrictCfg (F ∪ X)ᶜ a,restrictCfg X a)
  left_inv i := by
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · funext x
      simp [restrictCfg,assemble,x.property]
    · funext x
      obtain ⟨ha,hb⟩ := (show x.val ∉ F ∧ x.val ∉ X by simpa using x.property)
      simp [restrictCfg,assemble,ha,hb]
    · funext x
      simp [restrictCfg,assemble,x.property,Finset.disjoint_left.mp hx x.property]
  right_inv a := by
    funext x
    simp [assemble,restrictCfg]

theorem agree_right (d : Sites S) (hx : Disjoint X F) (i j : Triple d F X) :
    (∀ x ∉ Xᶜ, siteGrouping d hx i x = siteGrouping d hx j x) ↔ i.2.2 = j.2.2 := by
  constructor
  · intro h
    funext x
    simpa [siteGrouping,assemble,x.property,Finset.disjoint_left.mp hx x.property] using
      h x (by simp)
  intro h x hx'
  have he : x ∈ X := by simpa using hx'
  simp [siteGrouping,assemble,he,Finset.disjoint_left.mp hx he,h]

theorem agree_left (d : Sites S) (hx : Disjoint X F) (i j : Triple d F X) :
    (∀ x ∉ Fᶜ, siteGrouping d hx i x = siteGrouping d hx j x) ↔ i.1 = j.1 := by
  constructor
  · intro h
    funext x
    simpa [siteGrouping,assemble,x.property] using h x (by simp)
  intro h x hx'
  have he : x ∈ F := by simpa using hx'
  simp [siteGrouping,assemble,he,h]

end Propagation
end Barrier

