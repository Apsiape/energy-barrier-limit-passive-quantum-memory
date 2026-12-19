import Barrier.AxisBins

noncomputable section
open Matrix TwoD TwoD.B
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace Barrier.Planar
variable {S : Type} [Fintype S] [DecidableEq S] {d : Sites S}
set_option linter.unusedSectionVars false

variable {μ : Micro} {L : ℕ} {periodic : Bool} {loc : S → Point μ L}

variable {τ : Type} [Fintype τ]
variable {M : ℕ} {root : τ → Point μ L}


def NearAxes (periodic : Bool) (root : τ → Point μ L)
    (lines : Finset (Bool × Fin L)) (r : ℕ) :=
  ∀ i, ∃ u ∈ lines, distAxis periodic u.2 (root i (fixed μ u.1)) ≤ r

def nearby (r : ℕ) (u : Bool × Fin L) : Finset (Bool × Fin L) :=
  Finset.univ.image fun a : Offsets r =>
    (u.1,if h : candidate u.2 a < L then ⟨candidate u.2 a,h⟩ else u.2)

theorem nearby_card (r : ℕ) (u : Bool × Fin L) :
    (nearby r u).card ≤ 4*(r+1) := by
  apply Finset.card_image_le.trans
  simp [Offsets,← mul_assoc]

theorem widen {lines : Finset (Bool × Fin L)} {r N : ℕ}
    (hl : NearAxes periodic root lines r) (hn : lines.card ≤ N) :
    ∃ W : Finset (Bool × Fin L), OnAxes root W ∧ W.card ≤ N*(4*(r+1)) := by
  refine ⟨lines.biUnion (nearby r),fun i => ?_,?_⟩
  · obtain ⟨u,hu,hx⟩ := hl i
    obtain ⟨a,ha⟩ := axis_candidate hx
    let y := root i (fixed μ u.1)
    refine ⟨(u.1,y),Finset.mem_biUnion.mpr ⟨u,hu,Finset.mem_image.mpr
      ⟨a,Finset.mem_univ _,?_⟩⟩,rfl⟩
    refine Prod.ext rfl ?_
    simp [ha,y]
  exact (Finset.card_biUnion_le_card_mul _ _ _ (fun u _ => nearby_card r u)).trans
    (Nat.mul_le_mul_right _ hn)

def loadBound (N r M : ℕ) (C : ℝ) := binBudget (N*(4*(r+1))) M C

theorem loadBound_nonneg (N r M : ℕ) {C : ℝ} (h : 0 ≤ C) :
    0 ≤ loadBound N r M C := by unfold loadBound binBudget; positivity

/-- A generator expanded about roots of multiplicity M in a fixed-width
neighborhood of at most N axial lines. The costs are per root. -/
def SegmentList (periodic : Bool) (loc : S → Point μ L) (N r M : ℕ)
    (C D Q : ℝ) (H : Alg d) : Prop :=
  ∃ (τ ι : Type) (_ : Fintype τ) (_ : Fintype ι)
    (root : τ → Point μ L) (lines : Finset (Bool × Fin L))
    (A : τ → ι → Alg d) (w : τ → ι → ℕ),
    H = ∑ i, ∑ j, A i j ∧ Multiplicity root M ∧
    NearAxes periodic root lines r ∧ lines.card ≤ N ∧
    (∀ i j, Supported d (radius periodic loc (root i) (w i j)) (A i j)) ∧
    (∀ i, ∑ j, ‖A i j‖ ≤ C) ∧
    ∀ i, ∑ j, Real.exp ((2*Q+1)*(3*(w i j:ℝ))) * ‖A i j‖ ≤ D

theorem SegmentList.projection {N r : ℕ} {C D Q : ℝ} {H : Alg d}
    (h : SegmentList periodic loc N r M C D Q H)
    (hD : μ.D = 2) (hc : 0 ≤ C) (hd : 0 ≤ D) (z : Point μ L) (steep : Bool) :
    Projected (profile periodic loc z steep) H (loadBound N r M C) (loadBound N r M D) Q := by
  obtain ⟨τ,ι,hτ,hι,root,lines,A,w,rfl,hm,hl,hn,hs,h₀,h₁⟩ := h
  obtain ⟨W,hW,hW'⟩ := widen hl hn
  exact axes_projected hD hm hW hW' steep z hc hd A w hs h₀ h₁

end Barrier.Planar

