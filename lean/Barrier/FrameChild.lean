import Barrier.FrameFaces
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

variable {p V : ℝ} {l n m j : ℕ} {J : Finset S}

namespace Frame
variable {E : Bool → Bool → Fin L} {d₁ d₂ : Bool} {z : S}

def sizes (E : Bool → Bool → Fin L) (n : ℕ) :=
  ∀ i, ((E i) true).val ≤ ((E i) false).val+n

variable {v : Bool × Bool}

theorem radius_le (hE : sizes E n) (i : Bool) (s w : ℕ) : radius (E i) s w ≤ n := by
  have := hE i
  unfold radius half
  omega

theorem face_map (q : Parameters μ w p V) (hh : Physical μ L periodic loc h R)
    (hE : sizes E n) (hu : reach s w ≤ u)
    (hv : (volume μ (u+2*w) (n+2*w):ℝ)*μ.z ≤ V) (v : Bool × Bool) :
    ∃ Λ, Removes (face periodic loc R E s w 0 v) (face periodic loc R E s w w v)
      p (1/p) (μ.β • energy h) 32 Λ := by
  apply q.rectangle hh
  have ht := (breadth_le periodic (E v.1) s w).trans hu
  have hr := radius_le hE (!v.1) s w
  apply le_trans _ hv
  gcongr
  exact volume_mono _ (by omega) (by omega)

theorem face_tree (q : Parameters μ w p V) (hh : Physical μ L periodic loc h R)
    (hE : sizes E n) (hu : reach s w+(j+1)*w ≤ u) (hn : n ≤ 2^j)
    (ht : frame periodic loc R E s u ⊆ U)
    (hv : (volume μ (u+2*w) (n+2*w):ℝ)*μ.z ≤ V)
    (hi : v ∈ indices periodic E s w) :
    PartitionTree U 4 p (μ.β • energy h) 32 (face periodic loc R E s w w v) j
      ((j+1)*charge μ u w) := by
  let e := E (!v.1)
  have ha : trim s w ≤ half e := (Finset.mem_filter.mp hi).2.2
  have hb := mid_inside q.width ha
  have he : (e true).val ≤ (e false).val+n := hE _
  have := (e true).isLt
  have hm : 2*(radius e s w+w) ≤ n := by omega
  have hl : radius e s w+w ≤ (mid e).val := by omega
  have hr : (mid e).val+(radius e s w+w) < L := by omega
  unfold face
  rw [box_strip hl hr]
  apply q.strip_tree hh (by decide) (by omega) _ (hm.trans hn)
  · intro z hz
    obtain ⟨h₁,h₂,h₃,h₄⟩ := mem_strip.mp hz
    apply ht
    exact mem_frame.mpr ⟨h₁,v.1,⟨v.2,h₂⟩,Or.inr
      (show (e false).val ≤ (loc z (fixed μ (!v.1))).val ∧
        (loc z (fixed μ (!v.1))).val ≤ (e true).val from by omega)⟩
  · apply le_trans _ hv
    gcongr
    exact volume_mono _ le_rfl (by omega)
  · rw [Nat.succ_mul] at hu
    have := breadth_le periodic (E v.1) s w
    omega

end Frame

end Barrier.Thermal.Band


