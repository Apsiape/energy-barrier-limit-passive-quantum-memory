import Barrier.StripCharge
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

variable {p V : ℝ} {l n m j : ℕ}

theorem Parameters.strip_tree (q : Parameters μ w p V) (hh : Physical μ L periodic loc h R)
    (hm : 2 ≤ m) (hl : l+n < L) (hs : s+j*w ≤ u) (hn : n ≤ 2^j)
    (ht : strip periodic loc R i a u l n ⊆ U)
    (hv : (volume μ (u+2*w) (n+2*w):ℝ)*μ.z ≤ V) :
    PartitionTree U m p (μ.β • energy h) 32 (strip periodic loc R i a s l n) j
      ((j+1)*charge μ u w) := by
  have hw := q.width
  induction j generalizing n l s with
  | zero =>
    simp only [pow_zero] at hn
    exact short_strip q hh hl (by omega) (by omega) ht
  | succ j ih =>
    by_cases he : n ≤ 8*w
    · exact short_strip q hh hl (by omega) he ht
    rw [Nat.succ_mul] at hs
    rw [pow_succ] at hn
    let t := n/4-2*w
    let F (k : Bool) := box periodic loc R i a (center hl k) s t
    let D (k : Bool) := box periodic loc R i a (center hl k) (s+w) (t+w)
    let P := strip periodic loc R i a s l n ∩ trimmings periodic loc R i a s w hl
    have hv' : (volume μ (s+2*w) (t+2*w):ℝ)*μ.z ≤ V := by
      apply le_trans _ hv
      have ht' : t ≤ n := by dsimp [t]; omega
      gcongr
      exact volume_mono _ (by omega) (by omega)
    choose Λ hΛ using fun k => q.rectangle hh i a (center hl k) s t hv'
    refine .node (P := P) (k := (j+1)*charge μ u w) Finset.univ F D Λ ?_ ?_ ?_ ?_
      (fun _ _ => box_mono (Nat.le_add_right _ _) (Nat.le_add_right _ _))
      (fun _ _ _ _ hk => split_disjoint hl (by omega) hw _ _ hk) (fun k _ => hΛ k) ?_
    · intro z hz
      rcases Finset.mem_union.mp (trim_cover hl hw hz) with hz'|hz'
      · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hz,hz'⟩)
      · exact Finset.mem_union_right _ hz'
    · exact Finset.inter_subset_left.trans ((strip_mono (by omega : s ≤ u) le_rfl le_rfl).trans ht)
    · have hc : P.card ≤ charge μ u w :=
        (Finset.card_le_card Finset.inter_subset_right).trans (trim_count q hh hl (by omega))
      rw [Nat.succ_mul (j+1)]
      omega
    · simpa
    intro k _
    have hb : l+(t+w) ≤ (center hl k).val ∧ (center hl k).val+(t+w) ≤ l+n :=
      center_inside hl (by omega) k
    unfold D
    rw [box_strip (by omega : t+w ≤ (center hl k).val) (by omega)]
    have hn' : 2*(t+w) ≤ 2^j ∧ 2*(t+w) ≤ n := by dsimp [t]; omega
    apply ih (by omega) (by omega) hn'.1
    · exact (strip_mono le_rfl (by omega) (by omega)).trans ht
    · apply le_trans _ hv
      gcongr
      exact volume_mono _ le_rfl (by omega)

end Barrier.Thermal.Band


