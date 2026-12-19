import Barrier.ResolutionBound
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
def fan (μ : Micro) (C c : ℝ) := μ.D+1+rate μ C c*Real.log (treeFan μ.D Remote.bill)
def slope (μ : Micro) (C c : ℝ) := treeRate (uniformBounds μ) (rate μ C c)

theorem Valid.patch (q : Valid μ C c H)
    (hh : Physical μ L periodic loc h R) (hv : PieceShape μ L (Plane.width c H) H V)
    (T : Tests d) {ρ : Alg d} (hρ : State ρ) :
    let p := Plane.exponent μ C c H
    let U := tests periodic loc R V (radius μ C c H)
    let P := occupied loc R V
    Rate.distance periodic loc R P (Plane.width c H) ((multiple μ C (Plane.width c H))) h ρ ≤
      (μ.dim:ℝ)^3 * H^(fan μ C c) * Real.exp (slope μ C c * (1/p) * Wide.growth μ H) *
        patchCost p T (μ.β • energy h) U (target p (μ.β • energy h) ρ) := by
  have ht := certificate hh hv q.data.positive q.span_pos q.fits (q.maps hh hv)
  have h₁ := zero_lt_one.trans_le q.data.positive
  obtain ⟨hk,hs,_⟩ := patch_conditions μ q.width_pos q.lower
  have hp : 1 < Plane.exponent μ C c H := by unfold Plane.exponent; linarith
  have he : 1/Plane.exponent μ C c H ≤ 1/2 := by
    rw [div_le_div_iff₀ (by linarith) (by norm_num),Plane.exponent]
    linarith
  have hu : Real.sqrt (tests periodic loc R V (radius μ C c H)).card ≤ 1*H^((μ.D:ℝ)+1) := by
    rw [one_mul,← Nat.cast_one (R := ℝ),← Nat.cast_add,Real.rpow_natCast]
    apply Real.sqrt_le_iff.mpr
    exact ⟨by positivity,(q.count hh hv).trans (le_self_pow₀ (one_le_pow₀ q.data.positive) (by decide))⟩
  simpa only [mul_one] using! ((ht.broad_bound hp hh he ((le_abs_self _).trans hs)
    Remote.bill_nn (Finset.filter_subset _ _) T hρ h₁ q.depth q.charge hu).trans (min_le_right _ _))

end Barrier.Resolution


