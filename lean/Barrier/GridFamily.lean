import Barrier.GridFace
noncomputable section
open Matrix MeasureTheory Filter Topology Set
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
open TwoD TwoD.B
namespace Barrier.Grid
open Shell Shell.Plane Propagation
set_option linter.unusedSectionVars false
variable {μ : Micro} {L n h w r : ℕ} {periodic : Bool} {x y : Fin L} {i j : Fin n}
  {p q : Point μ L} {V U : Set (Point μ L)} {c b : Bool}

variable {a d : Fin μ.D → Fin n} {s t : ℕ} {k l : Fin μ.D}

inductive Member (μ : Micro) (L n w : ℕ) : Bool → Set (Point μ L) → Prop
  | layer (a : Fin μ.D → Fin n) (s : ℕ) : Member μ L n w (colour s) (shell w s a)
  | panelFace (a : Fin μ.D → Fin n) (k : Fin μ.D) : Member μ L n w false (panel w k a)

def pieces (μ : Micro) (L n w : ℕ) (c : Bool) := {V | Member μ L n w c V}

theorem member_shape (hl : 300*w ≤ L/n) (hu : L/n+1 ≤ 2*h)
    (hv : V ∈ pieces μ L n w c) (hne : V.Nonempty) :
    PieceShape μ L w (2+h) V := by
  change Member μ L n w c V at hv
  obtain ⟨p,hp⟩ := hne
  cases hv with
  | layer a s => exact shell_shape hu hp
  | panelFace a k => exact panel_shape hl hu hp

theorem member_unique (hw : 0 < w) (hl : 300*w ≤ L/n)
    (hv : V ∈ pieces μ L n w c) (hu : U ∈ pieces μ L n w b)
    (hp : p ∈ V) (hq : p ∈ U) : c = b ∧ V = U := by
  change Member μ L n w c V at hv
  change Member μ L n w b U at hu
  cases hv <;> cases hu
  · obtain ⟨rfl,rfl⟩ := same_shell hw hp hq (Close.refl p) (.inl rfl)
    exact ⟨rfl,rfl⟩
  · exact False.elim (different hq hp)
  · exact False.elim (different hp hq)
  · obtain ⟨rfl,rfl⟩ := same_panel hw hl hp hq ((Close.refl p).mono (Nat.zero_le _))
    exact ⟨rfl,rfl⟩

theorem member_apart (hw : 0 < w) (hl : 300*w ≤ L/n)
    (hv : V ∈ pieces μ L n w c) (hu : U ∈ pieces μ L n w b)
    (hp : p ∈ V) (hq : q ∈ U) (hc : Close (20*w) p q) (he : c = b) : V = U := by
  change Member μ L n w c V at hv
  change Member μ L n w b U at hu
  cases hv <;> cases hu
  · obtain ⟨rfl,rfl⟩ := same_shell hw hp hq hc (.inr ⟨rfl,he⟩)
    rfl
  · exact False.elim (separated hq hp he hc.symm)
  · exact False.elim (separated hp hq he.symm hc)
  · obtain ⟨rfl,rfl⟩ := same_panel hw hl hp hq hc
    rfl

end Barrier.Grid


