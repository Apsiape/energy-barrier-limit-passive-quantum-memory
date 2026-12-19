import Barrier.CarryCut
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


variable {A B G A' B' G' : ℝ → Op ι}

variable {A₀ B₀ G₀ : ℝ → Alg d} {C D : ℝ}

variable {K K' : Alg d}

/-- Explicit coefficient before the number of original roots and the
exponential gain in the separation from the new cuts. -/
def factorCost (μ : Micro) (N w M e m : ℕ) (J q : ℝ) :=
  errorCost μ N w M e m J (lowB μ e m J) (highB μ N w M e m J) q (1/2) 0

theorem factorCost_nonneg (μ : Micro) (N w M e m : ℕ) (hJ : 0 ≤ J) (q : ℝ) :
    0 ≤ factorCost μ N w M e m J q := errorCost_nonneg _ _ _ _ _ _ hJ _ _ _ _ _

/-- First relative product in the localization lemma. -/
theorem localize_F (hD : μ.D = 2) (hk : K.IsHermitian) (hk' : K'.IsHermitian)
    (hv : (∑ i, V i).IsHermitian)
    (hr : CutRoots periodic loc R N w M e m J V T) (hJ : 0 ≤ J)
    (hl : Across periodic loc R T j K K' (∑ i, V i)) (hj : 0 ≤ j)
    (hq : loss N w M (lowB μ e m J) ≤ q)
    (hs : Fintype.card τ * factorCost μ N w M e m J q * Real.exp (-q*j) ≤ 1/2) :
    ‖(rightFlow (genB K (∑ i, V i)) 1)⁻¹ * rightFlow (genB K' (∑ i, V i)) 1 - 1‖ ≤
      2*(Fintype.card τ * factorCost μ N w M e m J q * Real.exp (-q*j)) := by
  have : Nonempty (Config d) := config_ne d
  have ha := right_path (genB_cont hk hv)
  have hb := right_path (genB_cont hk' hv)
  have hc : 0 ≤ lowB μ e m J := rootCost_nonneg _ _ _ hJ _ _
  have hd : 0 ≤ highB μ N w M e m J := rootCost_nonneg _ _ _ hJ _ _
  have hf := factorCost_nonneg μ N w M e m hJ q
  refine ha.endpoint hb (by positivity) hs ?_
  intro t ht
  obtain ⟨h,h',hh,hh',he,he',hg⟩ := hl t ht
  rw [Pi.neg_apply,Pi.neg_apply,genB,genB,generator_B (segment_herm hk' hv t),
    generator_B (segment_herm hk hv t),neg_neg,neg_neg,he',he]
  apply (ha.carry_cut hD hc hd (segments_B hk hv hr hJ hl) ht hq hh' hh hr
    (by norm_num : |(1/2:ℝ)| ≤ 1/2) hj hg).trans_eq
  simp only [factorCost,errorCost,mul_zero,Real.exp_zero]
  ring

end Barrier.Thermal

