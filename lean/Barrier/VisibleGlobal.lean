import Barrier.VisibleSigns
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

def absoluteMoment := LightCone.moment volume (lineK (1/2)) 1

theorem absoluteMoment_nonneg : 0 ≤ absoluteMoment := line_nonneg _ _

theorem genB_bound {K Y : Op ι} (hk : K.IsHermitian) (hy : Y.IsHermitian) (t : ℝ) :
    ‖genB K Y t‖ ≤ ‖Y‖ * absoluteMoment := by
  have he := segment_herm hk hy t
  have hs : |(1/2:ℝ)| ≤ 1/2 := by norm_num
  rw [genB,generator_B he,norm_neg,cutIntegral,absoluteMoment,LightCone.moment,
    ← integral_const_mul]
  apply (norm_integral_le_integral_norm _).trans
  refine integral_mono (pulse_integrable he Y hs).norm
    ((cutKernel_moment hs 1).const_mul ‖Y‖) fun u => ?_
  apply (pulse_majorized he Y _ _).trans
  rw [one_mul]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (by linarith [Real.add_one_le_exp |u|] : |u| ≤ Real.exp |u|) (norm_nonneg _))
    (norm_nonneg _)

theorem global_F {K Y : Op ι} (hk : K.IsHermitian) (hy : Y.IsHermitian)
    (hu : ‖Y‖ ≤ u₀) (X : Op ι) :
    let F := rightFlow (genB K Y) 1
    ‖F⁻¹ * X * F‖ ≤ Real.exp (2*u₀*absoluteMoment) * ‖X‖ := by
  have hc := mul_nonneg ((norm_nonneg _).trans hu) absoluteMoment_nonneg
  have h : ∀ t ∈ Set.uIcc (0:ℝ) 1, ‖genB K Y t‖ ≤ u₀ * absoluteMoment := fun t _ =>
    (genB_bound hk hy t).trans (mul_le_mul_of_nonneg_right hu absoluteMoment_nonneg)
  have hf := (flow_norm hc h).2
  have hi := (inverse_norm (genB_cont hk hy) hc h).2
  apply (quad_bound _ _ _ hi (le_refl ‖X‖) hf).trans_eq
  rw [abs_one,mul_one,two_mul,add_mul,Real.exp_add]
  ring

def perRoot (B : Layout) (μ : Micro) (e : ℕ) :=
  amp B.N B.w B.M e (lowB μ B.e (uniformBounds μ).m₀ B.J)
    (highB μ B.N B.w B.M B.e (uniformBounds μ).m₀ B.J)

def Runs (periodic : Bool) (loc : S → Point μ L) (R : Finset S) (K X : Alg d) :=
  ∀ t ∈ Set.Icc (0:ℝ) 1, ∃ h : Interaction d, Physical μ L periodic loc h R ∧
    K+t • X = μ.β • energy h

theorem local_F (hD : μ.D = 2)
    (hr : CutRoots periodic loc R B.N B.w B.M B.e (uniformBounds μ).m₀ B.J V T)
    (hk : K.IsHermitian) (hv : (∑ i, V i).IsHermitian)
    (hl : Runs periodic loc R K (∑ i, V i))
    (hx : Supported d (Planar.radius periodic loc z e) X) :
    let F := rightFlow (genB K (∑ i, V i)) 1
    ‖F⁻¹ * X * F‖ ≤ perRoot B μ e * ‖X‖ := by
  have he : Across periodic loc R T 0 K K (∑ i, V i) := by
    intro t ht
    obtain ⟨h,hh,hk'⟩ := hl t ht
    exact ⟨h,h,hh,hh,hk',hk',fun _ => rfl⟩
  have hp := right_path (genB_cont hk hv)
  have hc : 0 ≤ lowB μ B.e (uniformBounds μ).m₀ B.J := rootCost_nonneg _ _ _ B.nonneg _ _
  have hd : 0 ≤ highB μ B.N B.w B.M B.e (uniformBounds μ).m₀ B.J :=
    rootCost_nonneg _ _ _ B.nonneg _ _
  have hn := hp.norm hD hc hd (segments_B hk hv hr B.nonneg he) hx
    (t := 0) ⟨le_rfl,zero_le_one⟩ (u := 1) ⟨zero_le_one,le_rfl⟩
  rw [carry,hp.initial,hp.back,mul_one,one_mul] at hn
  exact hn

end Visible
end Barrier.Thermal

