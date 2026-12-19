import Barrier.RemoteGap
noncomputable section
open Matrix MeasureTheory Filter Topology NormedSpace
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
open TwoD TwoD.B
namespace Barrier.Remote
open Block Broad
open Propagation Schatten SquareTrace
set_option linter.unusedSectionVars false
variable {S : Type} [Fintype S] [DecidableEq S] {d : Sites S} {h : Interaction d}
variable {P Q X F : Finset S} {A B T V : Alg d} {a : Bounds} {β u v c b r t : ℝ}
variable {φ : Alg d →L[ℂ] ℂ} {n k : ℕ}

open Thermal Thermal.Band Thermal.Visible LightCone
variable {μ : Micro} {L : ℕ} {periodic : Bool} {loc : S → Point μ L}
variable {R : Finset S} {ℓ : S → ℕ} {w m : ℕ} {i l : Fin h.count}
variable {I J : Finset (Fin h.count)}


theorem agree_cut (hh : Physical μ L periodic loc h R) (hl : Lipschitz periodic loc R ℓ)
    (hw : 2*⌊μ.r⌋₊ ≤ w) (hw' : 0 < w) (hi : i ∈ cuts h ℓ w) (hn : n < orders μ w) :
    (ad (total h μ.β (cuts h ℓ w)ᶜ)^n) (μ.β • h.term i) =
    (ad (total h μ.β (kept h ℓ w \ cuts h ℓ w))^n) (μ.β • h.term i) := by
  rw [← partial_total hh,← partial_total hh]
  refine iterate_agree (j := (w:ℝ)) (partial_physical hh _) (partial_agree hh ?_)
    (hh.live i) (supported_scale (h.localTerm i) _) (Nat.cast_le.mpr (orders_le hn))
  intro l hne
  have h₀ : l ∈ kept h ℓ w := bands_kept hw' (near_bands hh hl hw hi hne)
  simp only [Finset.mem_compl,Finset.mem_sdiff,h₀,true_and]

def bridge (hh : Physical μ L periodic loc h R) (hl : Lipschitz periodic loc R ℓ)
    (hw : 2*⌊μ.r⌋₊ ≤ w) (hw' : 0 < w) : Circuit d where
  full := μ.β • energy h
  cut := total h μ.β (cuts h ℓ w)ᶜ
  band := total h μ.β (kept h ℓ w)
  thin := total h μ.β (kept h ℓ w \ cuts h ℓ w)
  balance := by rw [total_compl,total_diff _ ((cuts_sub hh hl hw).trans (bands_kept hw')),sub_sub_cancel,sub_sub_cancel]

def bridge_layout (hh : Physical μ L periodic loc h R) (hl : Lipschitz periodic loc R ℓ)
    (hw : 2*⌊μ.r⌋₊ ≤ w) (hw' : 0 < w) :
    (bridge hh hl hw hw').Layout (uniformBounds μ) μ.β (orders μ w) (cuts h ℓ w) where
  cuts := partialList hh (cuts h ℓ w)ᶜ
  bands := partialList hh (kept h ℓ w)
  restricted := partialList hh (kept h ℓ w \ cuts h ℓ w)
  cut_eq := by simp only [bridge,partial_total]
  band_eq := by simp only [bridge,partial_total]
  thin_eq := by simp only [bridge,partial_total]
  cut_ok := physical_active (partial_physical hh _)
  band_ok := physical_active (partial_physical hh _)
  thin_ok := physical_active (partial_physical hh _)
  roots := sets h _
  terms := terms h μ.β _
  small := fun i => (physical_active hh).small i
  supp := fun i => supported_scale (h.localTerm i) _
  size := fun i => ((physical_active hh).2 i).2
  total := by simp only [bridge,terms_eq,total_compl,sub_sub_cancel]
  agreement := fun i _ hn => agree_cut hh hl hw hw' i.property hn


end Barrier.Remote


