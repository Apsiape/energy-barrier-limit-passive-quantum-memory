import Barrier.ShellMetric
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

theorem sep_trim {τ : Op (A × B × C)} (hτ : τ ∈ separableStates A (B × C)) :
    leftTwo τ ∈ separableStates A B := by
  obtain ⟨I,hi,p,f,hp,hs,hf,rfl⟩ := mem_convexHull_iff_exists_fintype.mp hτ
  refine mem_convexHull_iff_exists_fintype.mpr ⟨I,hi,p,fun i => leftTwo (f i),hp,hs,?_,?_⟩
  · intro i
    obtain ⟨⟨x,y⟩,⟨hx,hy⟩,he⟩ := hf i
    dsimp only
    rw [← he]
    have hy' : State y := hy
    refine ⟨(x,dropR y),⟨hx,hy'.left⟩,?_⟩
    ext a b
    simp [leftTwo,dropR,Finset.mul_sum]
  · ext a b
    simp only [leftTwo,dropR,of_apply,submatrix_apply,Matrix.sum_apply,Matrix.smul_apply,Finset.smul_sum]
    exact Finset.sum_comm

theorem fOne_trim {τ : Op (A × B × C)} (h : State τ) :
    fOne (leftTwo τ) ≤ fOne τ := by
  obtain ⟨ω,hw,he,_⟩ := fOne_minimum h
  obtain ⟨_,_,_,hl⟩ := fOne_minimum h.pair
  rw [he]
  apply (hl _ (sep_trim hw)).trans
  have g := sep_state hw
  exact pow_le_pow_left₀ (by unfold purified; positivity)
    ((purified_dropR h.joinLeft g.joinLeft).trans (purified_relabel h g (Equiv.prodAssoc A B C))) _

end Barrier.Shell


