import Barrier.BlockAgreement
noncomputable section
open Matrix MeasureTheory Filter Topology NormedSpace
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
open TwoD TwoD.B
namespace Barrier.Block
open Propagation Schatten SquareTrace
set_option linter.unusedSectionVars false
variable {S : Type} [Fintype S] [DecidableEq S] {d : Sites S} {h : Interaction d}
variable {P Q X F : Finset S} {A B T V : Alg d} {a : Bounds} {β u v c b r t : ℝ}
variable {φ : Alg d →L[ℂ] ℂ} {n k : ℕ}

open Thermal Thermal.Band LightCone
variable {μ : Micro} {L : ℕ} {periodic : Bool} {loc : S → Point μ L}
variable {R : Finset S} {ℓ : S → ℕ} {w m : ℕ} {i l : Fin h.count}
variable {I J : Finset (Fin h.count)}

def circuit (hh : Physical μ L periodic loc h R) (hl : Lipschitz periodic loc R ℓ)
    (hw : 2*⌊μ.r⌋₊ ≤ w) : Circuit d where
  full := μ.β • energy h
  cut := total h μ.β (cuts h ℓ w)ᶜ
  band := total h μ.β (bands h ℓ w)
  thin := total h μ.β (bands h ℓ w \ cuts h ℓ w)
  balance := by rw [total_compl,total_diff _ (cuts_sub hh hl hw),sub_sub_cancel,sub_sub_cancel]

def layout (hh : Physical μ L periodic loc h R) (hl : Lipschitz periodic loc R ℓ)
    (hw : 2*⌊μ.r⌋₊ ≤ w) :
    (circuit hh hl hw).Layout (uniformBounds μ) μ.β (orders μ w) (cuts h ℓ w) where
  cuts := partialList hh (cuts h ℓ w)ᶜ
  bands := partialList hh (bands h ℓ w)
  restricted := partialList hh (bands h ℓ w \ cuts h ℓ w)
  cut_eq := by simp only [circuit,partial_total]
  band_eq := by simp only [circuit,partial_total]
  thin_eq := by simp only [circuit,partial_total]
  cut_ok := physical_active (partial_physical hh _)
  band_ok := physical_active (partial_physical hh _)
  thin_ok := physical_active (partial_physical hh _)
  roots := sets h _
  terms := terms h μ.β _
  small := fun i => (physical_active hh).small i
  supp := fun i => supported_scale (h.localTerm i) _
  size := fun i => ((physical_active hh).2 i).2
  total := by simp only [circuit,terms_eq,total_compl,sub_sub_cancel]
  agreement := fun i _ hn => agreement hh hl hw i.property hn

def price (μ : Micro) (N w : ℕ) :=
  Circuit.charge (uniformBounds μ) (N*μ.z) (orders μ w)

theorem disk (hh : Physical μ L periodic loc h R) (hl : Lipschitz periodic loc R ℓ)
    (hw : 2*⌊μ.r⌋₊ ≤ w) {z : ℂ}
    (hs : price μ R.card w * Circuit.radius (uniformBounds μ) ≤ 1/2)
    (hz : ‖z‖ ≤ Circuit.radius (uniformBounds μ)) :
    let q := circuit hh hl hw
    Circuit.Close q.error z (price μ R.card w) (Circuit.radius (uniformBounds μ)) ∧
    Circuit.Close q.back z (price μ R.card w) (Circuit.radius (uniformBounds μ)) := by
  apply (layout hh hl hw).disk _ hs hz
  have := termCost_pos (uniformBounds μ)
  unfold price Circuit.charge
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (count hh)) (by positivity)

end Barrier.Block


