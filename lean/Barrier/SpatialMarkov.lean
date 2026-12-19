import Barrier.OrderedSites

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


def markovScale (a : Bounds) :=
  2 * Kim.factor (coefficient a) (movePrice a.d₀) (velocity a)

def markovRate (a : Bounds) (r : ℝ) := Kim.decay r⁻¹ (velocity a)

theorem markov_pos (a : Bounds) {r : ℝ} (hr : 0 < r) :
    0 < markovScale a ∧ 0 < markovRate a r := by
  have hc := coefficient_pos a
  have hv := velocity_pos a
  have hm := movePrice_nonneg a.d₀
  exact ⟨by unfold markovScale Kim.factor; positivity,Kim.decay_pos (inv_pos.mpr hr) hv.le⟩

theorem distance_cmi (ha : ActiveBound a β h) (hdim : ∀ x ∈ X, d.dim x ≤ a.d₀) {l : S → ℝ} {r : ℝ} (hL : Buffer h F l r)
    (hl : ∀ x ∈ X, r < l x) {G : Alg d} (hg : Supported d F G) (hG : G.IsHermitian)
    (hx : Disjoint X F) :
    cmi (gibbs 1 (QIT.reindexHom (siteGrouping d hx) (β • energy h+G))) ≤
      markovScale a * Kim.distanceSum X l (markovRate a r) := by
  have : Nonempty (Piece d F) := ⟨defaultPiece d _⟩
  have : Nonempty (Piece d X) := ⟨defaultPiece d _⟩
  have : Nonempty (Piece d (F ∪ X)ᶜ) := ⟨defaultPiece d _⟩
  have hh : (QIT.reindexHom (siteGrouping d hx) (β • energy h+G)).IsHermitian :=
    ((energy_herm _ _).add hG).isSelfAdjoint.map _
  exact Kim.distance_bound hh (split_sites hx (hL.separate hl).1 β hg) X l
    (fun _ _ => hL.nonneg _) (coefficient_pos a).le (movePrice_nonneg a.d₀)
    (inv_pos.mpr hL.pos).le (velocity_pos a).le (fun t _ hy => by
      convert! site_evolution ha hdim hL hl hg hG hx t hy using 1
      congr!)

theorem gibbs_reindex (e : B ≃ A) (H : Op A) :
    gibbs 1 (QIT.reindexHom e H) = (gibbs 1 H).submatrix e e := by
  have he : boltz 1 (QIT.reindexHom e H) = (boltz 1 H).submatrix e e := by
    have hh := flow_map (QIT.reindexHom e) H ((-1:ℝ):ℂ)
    rw [flow_real,flow_real,neg_neg] at hh
    exact hh
  rw [gibbs,partition,he,QIT.trace_submatrix_equiv',gibbs,partition]
  rfl

/-- Section 7, distance sum, with an arbitrary Hermitian term on F. -/
theorem spatial_markov (hl : LocalBounds μ L periodic loc h)
    (hx : Disjoint X F) (hd : ∀ x ∈ X, μ.r < depth periodic loc F x)
    {G : Alg d} (hg : Supported d F G) (hG : G.IsHermitian) :
    let ρ := gibbs 1 (μ.β • energy h + G)
    let e := siteGrouping d hx
    let a := uniformBounds μ
    cmi (ρ.submatrix e e) ≤
      markovScale a * Kim.distanceSum X (depth periodic loc F) (markovRate a μ.r) := by
  have he := distance_cmi (active_of_bounded hl.toBounded) (fun x _ => (hl.2.1 x).1) (buffer hl F) hd hg hG hx
  rwa [gibbs_reindex] at he

end Propagation
end Barrier

