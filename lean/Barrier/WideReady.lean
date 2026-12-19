import Barrier.WideRate
noncomputable section
open Matrix MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
open TwoD TwoD.B
namespace Barrier.Wide
open Thermal Thermal.Band Propagation
open Planar Schatten Visible
set_option linter.unusedSectionVars false
variable {S : Type} [Fintype S] [DecidableEq S] {d : Sites S} {h : Interaction d}
variable {μ : Micro} {L : ℕ} {periodic : Bool} {loc : S → Point μ L}
variable {R P U : Finset S} {i j : Fin μ.D} {a b : Point μ L} {x y : S} {M N : Finset S} {r s t u k g w m n l : ℕ} {p : ℝ}


open Shell Shell.Plane Thermal.Band.PlanarScale
variable {V : Set (Point μ L)} {c H : ℝ}

def index (μ : Micro) (c H : ℝ) := Nested.Growth.moment μ (Plane.width c H)
def exponent (μ : Micro) (c H : ℝ) := 2*(index μ c H:ℝ)

structure Conditions (μ : Micro) (c H : ℝ) : Prop where
  pos : 0 < c
  large : 1 ≤ H
  log : 1 ≤ Real.log H
  amount_le : amount μ ≤ H
  collar : Rate.collar μ (4*(μ.D+4)) ≤ c
  scale : Rate.thresholds μ H (Plane.width c H)
  lower : patchThreshold μ (Plane.width c H) ≤ (index μ c H:ℝ)
  upper : (index μ c H:ℝ) ≤ H^(μ.D+1)
  fits : wide μ c H ≤ ⌊4*H⌋₊
  maps : ∀ {S : Type} [Fintype S] [DecidableEq S] {d : Sites S} {n : ℕ}
    {periodic : Bool} {loc : S → Point μ n} {h : Interaction d}
    {R : Finset S} {V : Set (Point μ n)},
    Physical μ n periodic loc h R → PieceShape μ n (Plane.width c H) H V →
    Available periodic loc h R (tests periodic loc R V (radius μ c H)) (span μ c H)
      (exponent μ c H)

def minimum (μ : Micro) := max (Nested.Growth.width μ μ.D) (Rate.collar μ (4*(μ.D+4)))

theorem minimum_pos (μ : Micro) : 0 < minimum μ :=
  (Nested.Growth.width_pos μ μ.D).trans_le (le_max_left _ _)

theorem conditions (hc : minimum μ ≤ c) :
    ∀ᶠ H : ℝ in atTop, Conditions μ c H := by
  have hc' := (minimum_pos μ).trans_le hc
  have hl := Nested.Growth.floorRate_pos μ
  filter_upwards [eventually_ge_atTop (1:ℝ),eventually_ge_atTop (amount μ),
    eventually_ge_atTop (Nested.Growth.floorRate μ+1),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop 1),
    Nested.Growth.width_limits μ hc',Rate.thresholds_eventually μ hc',wide_fits μ hc',
    Remote.uniform μ μ.D (amount μ) ((le_max_left _ _).trans hc)]
    with H hH ha he hlog hw ht hf hr
  have hw' := μ.range_ge.trans hw.1
  have hn := Nested.Growth.moments (μ := μ) (k := index μ c H) hw' (Nat.le_ceil _)
  refine ⟨hc',hH,hlog,ha,(le_max_right _ _).trans hc,ht,hn.1,?_,hf,?_⟩
  · apply (Nested.Growth.moment_le μ hw').trans
    rw [pow_succ']
    exact mul_le_mul he (pow_le_pow_left₀ (by positivity) hw.2 _) (by positivity)
      (zero_le_one.trans hH)
  intro S iS dS d n periodic loc h R V hh hv
  have hu := (shape_budget hh hv hH hf).2
  apply available (Finset.filter_subset _ _) (Nat.le_floor hu)
  intro ℓ hl hn
  exact hr hh hl ((Nat.cast_le.mpr hn).trans
    (Nat.floor_le (mul_nonneg (amount_nn μ) (pow_nonneg (zero_le_one.trans hH) _))))

end Barrier.Wide


