import Barrier.ResolutionRate
noncomputable section
open Matrix MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
open TwoD TwoD.B
namespace Barrier.Resolution
open Shell Shell.Plane Nested.Growth Wide Broad
open Thermal Thermal.Band Propagation
open Planar Schatten Visible
set_option linter.unusedSectionVars false
variable {S : Type} [Fintype S] [DecidableEq S] {d : Sites S} {h : Interaction d}
variable {μ : Micro} {L : ℕ} {periodic : Bool} {loc : S → Point μ L}
variable {R P U : Finset S} {i j : Fin μ.D} {a b : Point μ L} {x y : S} {M N : Finset S} {r s t u k g w m n l : ℕ} {p : ℝ}


open Thermal.Band.PlanarScale
variable {V : Set (Point μ L)} {c C H : ℝ}

structure Valid (μ : Micro) (C c H : ℝ) : Prop where
  coefficient : threshold μ ≤ C
  pos : 0 < c
  amount_le : amount μ ≤ H
  collar : Rate.collar μ (4*(μ.D+4)) ≤ c
  scale : Rate.thresholds μ H (Plane.width c H)
  lower : patchThreshold μ (Plane.width c H) ≤ (multiple μ C (Plane.width c H):ℝ)
  upper : (multiple μ C (Plane.width c H):ℝ) ≤ H^(μ.D+1)
  fits : wide μ C c H ≤ ⌊4*H⌋₊
  data : Prepared μ H (Plane.width c H) (multiple μ C (Plane.width c H))

theorem valid (hC : threshold μ ≤ C) (hc : Wide.minimum μ ≤ c) :
    ∀ᶠ H : ℝ in atTop, Valid μ C c H := by
  have hc' := (Wide.minimum_pos μ).trans_le hc
  have hp := ceiling_pos hC
  filter_upwards [prepared hC ((le_max_left _ _).trans hc),eventually_ge_atTop (amount μ),
    eventually_ge_atTop (ceiling μ C),Nested.Growth.width_limits μ hc',
    Rate.thresholds_eventually μ hc',wide_fits hC hc'] with H hr ha he hw ht hf
  have hw' := μ.range_ge.trans hw.1
  have hn := bounds hC hw'
  refine ⟨hC,hc',ha,(le_max_right _ _).trans hc,ht,(moments hw' hn.1).1,?_,hf,hr⟩
  apply hn.2.trans
  rw [pow_succ']
  exact mul_le_mul he (pow_le_pow_left₀ (by positivity) hw.2 _) (by positivity)
    (zero_le_one.trans hr.positive)

theorem Valid.maps (q : Valid μ C c H) (hh : Physical μ L periodic loc h R)
    (hv : PieceShape μ L (Plane.width c H) H V) :
    Available periodic loc h R (tests periodic loc R V (radius μ C c H))
      (span μ C c H) (Plane.exponent μ C c H) :=
  q.data.available hh hv rfl q.fits

end Barrier.Resolution


