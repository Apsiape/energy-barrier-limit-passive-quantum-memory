import Barrier.VisibleGlobal
noncomputable section
open Matrix MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
open TwoD TwoD.B
namespace Barrier.Thermal
open LightCone
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {S : Type} [Fintype S] [DecidableEq S] {d : Sites S}

set_option linter.unusedSectionVars false

open Propagation
variable {h : Interaction d} {P U R : Finset S}
variable {b : Bounds} {r a t q j : ℝ}
variable {μ : Micro} {L : ℕ} {periodic : Bool} {loc : S → Point μ L}


open Schatten
variable {Z : ℕ → Finset S} {X : Alg d}


variable {m : ℕ} {ν : Measure ℝ} {f : ℝ → Alg d} {g : ℝ → ℝ}
variable {k : ℝ → ℂ} {H : Alg d}

variable {y v : ℝ} {h' : Interaction d}

open Planar SquareTrace
variable {τ : Type} [Fintype τ] {root : τ → Point μ L}
variable {N w M e : ℕ} {J Q : ℝ} {lines : Finset (Bool × Fin L)}
variable {T : τ → Finset S} {V : τ → Alg d}




variable {A₀ B₀ G₀ : ℝ → Alg d} {C D : ℝ}

variable {K K' : Alg d}

variable {z z' : Point μ L} {Y : Alg d} {u s : ℝ}

variable {A₁ B₁ G₁ : ℝ → Alg d} {C₁ D₁ q₁ q₂ p E F : ℝ}

variable {n : ℕ}

variable {g₀ : Interaction d} {H' : Alg d}

namespace Visible
variable {B : Layout} {M₀ : Alg d} {Z₀ : Finset S} {c u₀ : ℝ}

/-- Order formulation of the two estimates, stable under tracing away
sites outside the band. -/
structure OnBand (B : Layout) (periodic : Bool) (loc : S → Point μ L) (Z₀ : Finset S)
    (u₀ : ℝ) (W : Alg d) : Prop where
  positive : W.PosDef
  whole : ∀ X, Supported d Z₀ X → Control W X (Real.exp (2*u₀*absoluteMoment)*‖X‖)
  ball : ∀ z e X, Supported d Z₀ X → Supported d (Planar.radius periodic loc z e) X →
    Control W X (perRoot B μ e * ‖X‖)

theorem OnBand.average (hb : OnBand B periodic loc Z₀ u₀ H) (hd : Disjoint P Z₀) :
    OnBand B periodic loc Z₀ u₀ (averageOut P H) :=
  ⟨avg_positive _ hb.positive,
    fun X hx => (hb.whole X hx).average (disjoint_outer hd hx),
    fun z e X hx hy => (hb.ball z e X hx hy).average (disjoint_outer hd hx)⟩

theorem OnBand.global_twist (hb : OnBand B periodic loc Z₀ u₀ H)
    (hx : Supported d Z₀ X) (pos : Bool) :
    ‖twist H pos X‖ ≤ Real.exp (2*u₀*absoluteMoment)*‖X‖ := by
  have : Nonempty (Config d) := config_ne d
  have hh := hb.whole _ (support_adj hx)
  rw [Matrix.l2_opNorm_conjTranspose] at hh
  exact twist_bound hb.positive (hb.whole X hx) hh (by positivity) pos

theorem OnBand.local_twist (hb : OnBand B periodic loc Z₀ u₀ H)
    (hx : Supported d Z₀ X) (hy : Supported d (Planar.radius periodic loc z e) X)
    (pos : Bool) : ‖twist H pos X‖ ≤ perRoot B μ e * ‖X‖ := by
  have : Nonempty (Config d) := config_ne d
  have hh := hb.ball _ _ _ (support_adj hx) (support_adj hy)
  rw [Matrix.l2_opNorm_conjTranspose] at hh
  exact twist_bound hb.positive (hb.ball _ _ _ hx hy) hh
    (mul_nonneg (amp_nonneg _ _ _ _ _ _) (norm_nonneg _)) pos

theorem end_control {G F : Alg d} (hc : Commute X G) (hu : F * F⁻¹ = 1)
    (h : ‖F⁻¹ * X * F‖ ≤ C) : Control (G * F * (G * F)ᴴ) X C := by
  refine move rfl ?_ h
  rw [← mul_assoc,hc.eq,mul_assoc G F,mul_assoc F⁻¹,← mul_assoc F F⁻¹,hu,one_mul,mul_assoc]

theorem band_bound (hD : μ.D = 2)
    (hr : CutRoots periodic loc R B.N B.w B.M B.e (uniformBounds μ).m₀ B.J V T)
    (hk : K.IsHermitian) (hv : (∑ i, V i).IsHermitian)
    (hl : Runs periodic loc R K (∑ i, V i)) (hu : ‖∑ i, V i‖ ≤ u₀)
    (hH : Supported d Z₀ᶜ H) :
    OnBand B periodic loc Z₀ u₀ (omega H K (∑ i, V i)) := by
  have hh := boltz_support hH (1/2)
  have : Nonempty (Config d) := config_ne d
  have hp : IsUnit (endFactor H K (∑ i, V i)) :=
    (Matrix.isUnit_exp _).mul (right_unit (genB_cont hk hv) _)
  exact ⟨gram_strict hp,fun X hx =>
    end_control (commute_outside hx hh) (Layout.right_cancel hk hv) (global_F hk hv hu X),
    fun _ _ X hx hy => end_control (commute_outside hx hh) (Layout.right_cancel hk hv)
      (local_F hD hr hk hv hl hy)⟩

end Visible
end Barrier.Thermal

