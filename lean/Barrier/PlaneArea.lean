import Barrier.PlaneChoices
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

open Planar _root_.Barrier.Thermal.Band.Frame
variable {E : Bool → Bool → Fin L} {a : Fin L} {i₀ : Bool}
theorem outer_frame (w : ℕ) (hP : P ⊆ frame periodic loc R E (200*w) (200*w)) :
    region periodic loc P (16*w) ∩ R ⊆ frame periodic loc R E (standard w) (standard w) := by
  intro y hy
  obtain ⟨h₁,h₂⟩ := Finset.mem_inter.mp hy
  obtain ⟨x,hx,hxy⟩ := mem_region.mp h₁
  obtain ⟨_,i,he,hs⟩ := mem_frame.mp (hP hx)
  have hd (j : Fin μ.D) : distAxis periodic (loc x j) (loc y j) ≤ 16*w := by exact_mod_cast hxy j
  have hu : 200*w+16*w ≤ standard w := by unfold standard; omega
  exact mem_frame.mpr ⟨h₂,i,edge_close hu he (hd _),span_close hu hs (hd _)⟩

theorem outer_slab (w : ℕ) (hP : P ⊆ slab periodic loc R i₀ a (200*w)) :
    region periodic loc P (16*w) ∩ R ⊆ slab periodic loc R i₀ a (standard w) := by
  intro y hy
  obtain ⟨h₁,h₂⟩ := Finset.mem_inter.mp hy
  obtain ⟨x,hx,hxy⟩ := mem_region.mp h₁
  have hd : distAxis periodic (loc x (fixed μ i₀)) (loc y (fixed μ i₀)) ≤ 16*w := by
    exact_mod_cast hxy (fixed μ i₀)
  have he := (Finset.mem_filter.mp (hP hx)).2
  exact Finset.mem_filter.mpr ⟨h₂,(axis_tri _ _ _ _).trans
    ((Nat.add_le_add he hd).trans (by unfold standard; omega))⟩


theorem patch_area (q : Valid μ W p H c) (hh : Physical μ L periodic loc h R)
    (he : Enclosure periodic loc R W H P U) :
    ((zone periodic loc R P W 16).card:ℝ) ≤ area μ*H^2 := by
  have hc : zone periodic loc R P W 16 = region periodic loc P (16*W) ∩ R := by
    simp [zone]
  rw [hc]
  cases he with
  | sides E n ho hx hn hp _ =>
    have hi := (outer_frame W hp).trans (frame_mono (transverse_ge W H))
    exact (Nat.cast_le.mpr (Finset.card_le_card hi)).trans
      (frame_area q.parameters.plane hh ho hx (transverse_ge _ _) hn q.fits)
  | whole i a hL hp _ =>
    exact (Nat.cast_le.mpr (Finset.card_le_card (outer_slab W hp))).trans
      (slab_area q.parameters.plane hh hL _ _ _)

theorem Choices.count {N : ℕ} (q : Choices μ C c H N)
    (hh : Physical μ L periodic loc h R)
    (he : Enclosure periodic loc R (width c H) H P U) :
    ((zone periodic loc R P (width c H) 16).card:ℝ) ≤ H^(μ.D+1) := by
  apply (patch_area q.valid hh he).trans
  rw [q.valid.parameters.plane,pow_succ]
  exact (mul_le_mul_of_nonneg_right q.area_le (sq_nonneg H)).trans_eq (mul_comm _ _)

end Plane

end Barrier.Shell


