import Barrier.PlanarSlab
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

namespace PlanarScale
open _root_.Barrier.Thermal.Band.Frame
variable {E : Bool → Bool → Fin L} {z : S} {H C : ℝ}

theorem edge_close {e : Bool → Fin L} (hs : s+t ≤ u)
    (hx : edge periodic e s x) (hy : distAxis periodic x y ≤ t) :
    edge periodic e u y := by
  obtain ⟨j,hj⟩ := hx
  exact ⟨j,(axis_tri _ _ x _).trans ((Nat.add_le_add hj hy).trans hs)⟩

theorem span_close {e : Bool → Fin L} (hs : s+t ≤ u)
    (hx : span periodic e s x) (hy : distAxis periodic x y ≤ t) :
    span periodic e u y := by
  rcases hx with he|⟨hl,hr⟩
  · exact Or.inl (edge_close hs he hy)
  by_cases h : (e false).val ≤ y.val ∧ y.val ≤ (e true).val
  · exact Or.inr h
  left
  by_contra hn
  have h₁ : u < distAxis periodic (e false) y := lt_of_not_ge (fun h => hn ⟨false,h⟩)
  have h₂ : u < distAxis periodic (e true) y := lt_of_not_ge (fun h => hn ⟨true,h⟩)
  cases periodic <;> simp only [distAxis,cycleDist,Bool.false_eq_true,ite_false,ite_true] at h₁ h₂ hy
    <;> omega

theorem patch_frame (w : ℕ) (hP : P ⊆ frame periodic loc R E (200*w) (200*w)) :
    region periodic loc P (15*w) ∩ R ⊆ frame periodic loc R E (standard w) (standard w) := by
  intro y hy
  obtain ⟨h₁,h₂⟩ := Finset.mem_inter.mp hy
  obtain ⟨x,hx,hxy⟩ := mem_region.mp h₁
  obtain ⟨_,i,he,hs⟩ := mem_frame.mp (hP hx)
  have hd (j : Fin μ.D) : distAxis periodic (loc x j) (loc y j) ≤ 15*w := by exact_mod_cast hxy j
  have hu : 200*w+15*w ≤ standard w := by unfold standard; omega
  exact mem_frame.mpr ⟨h₂,i,edge_close hu he (hd _),span_close hu hs (hd _)⟩

theorem patch_slab (w : ℕ) (hP : P ⊆ slab periodic loc R i a (200*w)) :
    region periodic loc P (15*w) ∩ R ⊆ slab periodic loc R i a (standard w) := by
  intro y hy
  obtain ⟨h₁,h₂⟩ := Finset.mem_inter.mp hy
  obtain ⟨x,hx,hxy⟩ := mem_region.mp h₁
  have hd : distAxis periodic (loc x (fixed μ i)) (loc y (fixed μ i)) ≤ 15*w := by
    exact_mod_cast hxy (fixed μ i)
  have he := (Finset.mem_filter.mp (hP hx)).2
  exact Finset.mem_filter.mpr ⟨h₂,(axis_tri _ _ _ _).trans
    ((Nat.add_le_add he hd).trans (by unfold standard; omega))⟩

end PlanarScale

end Barrier.Thermal.Band


