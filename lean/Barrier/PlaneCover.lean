import Barrier.PlaneCells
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

namespace Plane
open Thermal.Band.PlanarScale
variable {H C c p : ℝ} {W : ℕ} {U : Finset S}

open Thermal.Band Planar _root_.Barrier.Thermal.Band.Frame
variable {a b : Point μ L} {s u : ℕ} {x : S} {y : Point μ L}

theorem axis_repr (hD : μ.D = 2) (k : Fin μ.D) :
    ∃ i, k = fixed μ i := by
  rcases axis_cases hD k with h|h
  · exact ⟨true,h⟩
  · exact ⟨false,h⟩

theorem layer_tests (hD : μ.D = 2) (ho : ∀ i, (a i).val ≤ (b i).val)
    (hs : 0 < s) (hu : standard W ≤ u) :
    frame periodic loc R (endsAt a b) (standard W) u ⊆
      tests periodic loc R (layer a b s) u := by
  intro x hx
  obtain ⟨hr,i,⟨j,hj⟩,ht⟩ := mem_frame.mp hx
  have hm (k : Fin μ.D) : ∃ v : Fin L, (a k).val ≤ v.val ∧ v.val ≤ (b k).val ∧
      distAxis periodic v (loc x k) ≤ u ∧ (k = fixed μ i → v = endsAt a b i j) := by
    by_cases hk : k = fixed μ i
    · subst k
      refine ⟨endsAt a b i j,?_,?_,hj,fun _ => rfl⟩ <;>
        cases j <;> simp [endsAt,ho]
    have hk' := (axes_pair hD i k).resolve_left hk
    rcases ht with ⟨q,hq⟩|⟨h₁,h₂⟩
    · subst k
      refine ⟨endsAt a b (!i) q,?_,?_,hq.trans hu,fun h => (hk h).elim⟩ <;>
        cases q <;> simp [endsAt,ho]
    · subst k
      exact ⟨_,h₁,h₂,by simp [distAxis,cycleDist],fun h => (hk h).elim⟩
  choose y hy using hm
  refine Finset.mem_filter.mpr ⟨hr,y,⟨fun k => ⟨(hy k).1,(hy k).2.1⟩,fixed μ i,?_⟩,
    fun k => (hy k).2.2.1⟩
  rw [(hy _).2.2.2 rfl]
  cases j <;> simp [endsAt,hs]

theorem side_enclosure (hD : μ.D = 2) (ho : ∀ i, (a i).val ≤ (b i).val)
    {n : ℕ} (he : ∀ i, (b i).val ≤ (a i).val+n) (hn : (n:ℝ) ≤ 4*H)
    (hs : 0 < s) (hs' : s ≤ 200*W) :
    Enclosure periodic loc R W H (occupied loc R (layer a b s))
      (tests periodic loc R (layer a b s) (transverse W H)) :=
  .sides (endsAt a b) n (fun i => ho (fixed μ i)) (fun i => he (fixed μ i)) hn
    (layer_frame hD hs') (layer_tests hD ho hs (transverse_ge _ _))

end Plane

end Barrier.Shell


