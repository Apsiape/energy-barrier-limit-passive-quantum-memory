import Barrier.TripleLifts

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


theorem split_sites (hx : Disjoint X F) (hX : Separate h X F)
    (β : ℝ) {G : Alg d} (hg : Supported d F G) :
    Kim.Split (QIT.reindexHom (siteGrouping d hx) (β • energy h+G)) := by
  obtain ⟨L,_,hl⟩ := lift_left hx (endpoint_rest hg hx h β)
  obtain ⟨R,_,hr⟩ := lift_right hx (endpoint_support h β hX)
  exact ⟨L,R,by rw [← hl,← hr,← map_add,sub_add_cancel]⟩

theorem site_test (hx : Disjoint X F)
    {ψ : Kim.Test (Piece d F) (Piece d (F ∪ X)ᶜ) (Piece d X)} (hp : Kim.Admissible ψ) :
    Fee X F (ψ.comp (QIT.reindexHom (siteGrouping d hx)).toLinearMap.toContinuousLinearMap) 1 := by
  intro L R hL hR
  obtain ⟨L',hl',he⟩ := lift_left hx hL
  obtain ⟨R',hr',he'⟩ := lift_right hx hR
  change ‖ψ (QIT.reindexHom (siteGrouping d hx) (L*R))‖ ≤ _
  rw [map_mul,he,he',one_mul]
  exact (hp _ _).trans (mul_le_mul hl' hr' (norm_nonneg _) (norm_nonneg _))

theorem site_evolution (ha : ActiveBound a β h) (hdim : ∀ x ∈ X, d.dim x ≤ a.d₀) {l : S → ℝ} {r : ℝ} (hL : Buffer h F l r)
    (hl : ∀ x ∈ X, r < l x) {G : Alg d} (hg : Supported d F G) (hG : G.IsHermitian)
    (hx : Disjoint X F) (t : ℝ) (hy : Y ⊆ X) :
    Kim.Ordered (flow (-(QIT.reindexHom (siteGrouping d hx) (β • energy h+G))) (t*Complex.I))
      (Real.exp ((∑ x ∈ Y, Kim.price (coefficient a) r⁻¹ (velocity a) t (l x)) +
        ((X \ Y).card:ℝ)*movePrice a.d₀)) := by
  rw [← map_neg,flow_map]
  intro ψ hψ
  exact moved_price ha hdim hL hl hg hG t hy (site_test hx hψ)

end Propagation
end Barrier

