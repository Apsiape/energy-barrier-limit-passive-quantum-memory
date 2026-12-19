import Barrier.SpatialLayers

noncomputable section
open Matrix TwoD Set
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace Barrier
set_option linter.unusedSectionVars false
variable {A B S : Type} [Fintype A] [Fintype B] [Fintype S]
  [DecidableEq A] [DecidableEq B] [DecidableEq S]


open SquareTrace
namespace Schatten
variable {p q : ℝ} {X Y : Op A}

open NormedSpace


open TwoD.B
variable {d : Sites S} {P U : Finset S}

variable {μ : Micro} {L : ℕ} {periodic : Bool} {loc : S → Point μ L}
variable {h : Interaction d} {Q I : Finset S} {w s v : ℝ}

variable {m : ℕ}

variable {R : Finset S}

/-- This auxiliary parameter only supplies a finite bound when applying
lemmas whose constants are independent of the site dimension. -/
def wide (μ : Micro) (d : Sites S) : Micro :=
  { μ with dim := Finset.univ.sup d.dim }

/-- R consists of the physical sites. Other sites carry only the reference,
and have no interaction terms and no prescribed dimension bound. -/
structure Physical (μ : Micro) (L : ℕ) (periodic : Bool) (loc : S → Point μ L)
    (h : Interaction d) (R : Finset S) : Prop where
  bounds : LocalBounds (wide μ d) L periodic loc h
  dim : ∀ x ∈ R, d.dim x ≤ μ.dim
  live : ∀ i, h.supp i ⊆ R

theorem physical_all (hl : LocalBounds μ L periodic loc h) :
    Physical μ L periodic loc h Finset.univ := by
  exact ⟨⟨hl.1,fun x => ⟨Finset.le_sup (f := d.dim) (Finset.mem_univ x),
    (hl.2.1 x).2⟩,hl.2.2⟩,fun x _ => (hl.2.1 x).1,fun _ => Finset.subset_univ _⟩

theorem clip_contains (periodic : Bool) (loc : S → Point μ L) (hp : P ⊆ R)
    (hw : 0 ≤ w) : P ⊆ region periodic loc P w ∩ R :=
  Finset.subset_inter (region_contains _ _ _ hw) hp

def clip_layers (hf : ∀ i, h.supp i ⊆ R) {j : ℕ} (l : Layers h P U j) :
    Layers h P (U ∩ R) j where
  layer k := l.layer k ∩ R
  start i hp hd := Finset.subset_inter (l.start i hp hd) (hf i)
  mono _ _ hk := Finset.inter_subset_inter (l.mono hk) (Finset.Subset.refl _)
  nextLayer k i hd := Finset.subset_inter
    (l.nextLayer k i (fun e => hd (Disjoint.mono_right Finset.inter_subset_left e))) (hf i)
  stop := Finset.inter_subset_inter l.stop (Finset.Subset.refl _)

theorem physical_boundary (hp : 1 < p) (hl : Physical μ L periodic loc h R)
    (hs : 1/p ≤ s₀ (uniformBounds μ)) (F : Tests d) (M : Alg d)
    (xs : List S) (hx : xs.Nodup) (hR : xs.toFinset ⊆ R)
    (hv : ∀ ys zs : List S, xs = ys ++ zs →
      boundary h μ.β xs.toFinset + boundary (internal h xs.toFinset) μ.β zs.toFinset ≤ v) :
    avoid p (μ.β • energy h) xs.toFinset M ≤
      (μ.dim : ℝ)^3 * Real.sqrt xs.toFinset.card *
      patchCost p F (μ.β • energy h) xs.toFinset M * Real.exp (12 * v * (1/p)) :=
  boundary_on hp hl.bounds.toBounded hs F M xs hx (fun x h => hl.dim x (hR h)) hv

end Schatten
end Barrier

