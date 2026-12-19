import Barrier.StripRec
noncomputable section
open Matrix MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
open TwoD TwoD.B
namespace Barrier.Thermal.Band
open Planar Schatten Visible
set_option linter.unusedSectionVars false
variable {S : Type} [Fintype S] [DecidableEq S] {d : Sites S} {h : Interaction d}
variable {μ : Micro} {L : ℕ} {periodic : Bool} {loc : S → Point μ L}
variable {R P U : Finset S} {i : Bool} {a b x y : Fin L} {r s t u k g w : ℕ}

variable {p V : ℝ} {l n m j c : ℕ} {J : Finset S}

theorem restrict_tree {K : Alg d} {C : ℝ}
    (tree : PartitionTree U m p K C P j l) (hs : J ⊆ P) (hl : l ≤ c) :
    PartitionTree U m p K C J j c := by
  cases tree with
  | leaf hi hc => exact .leaf (hs.trans hi) ((Finset.card_le_card hs).trans (hc.trans hl))
  | node I F D Λ cov hi hc fan sub sep maps children =>
    exact .node I F D Λ (hs.trans cov) hi (hc.trans hl) fan sub sep maps children

theorem Parameters.slab_tree (q : Parameters μ w p V) (hh : Physical μ L periodic loc h R)
    (hm : 2 ≤ m) (hs : s+j*w ≤ u) (hn : L-1 ≤ 2^j)
    (ht : ∀ z ∈ R, distAxis periodic a (loc z (fixed μ i)) ≤ u → z ∈ U)
    (hv : (volume μ (u+2*w) (L+2*w):ℝ)*μ.z ≤ V)
    (hJ : ∀ z ∈ J, z ∈ R ∧ distAxis periodic a (loc z (fixed μ i)) ≤ s) :
    PartitionTree U m p (μ.β • energy h) 32 J j ((j+1)*charge μ u w) := by
  apply restrict_tree (P := strip periodic loc R i a s 0 (L-1)) _ _ le_rfl
  · have := a.isLt
    apply q.strip_tree hh hm (by omega) hs hn
    · intro z hz
      exact ht z (mem_strip.mp hz).1 (mem_strip.mp hz).2.1
    · apply le_trans _ hv
      gcongr
      exact volume_mono _ le_rfl (by omega)
  · intro z hz
    exact mem_strip.mpr ⟨(hJ z hz).1,(hJ z hz).2,Nat.zero_le _,by omega⟩

end Barrier.Thermal.Band


