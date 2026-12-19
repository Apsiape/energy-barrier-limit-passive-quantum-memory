import Barrier.RecoverEnds
/- Adapted from the LaneB recovery proofs of the square-tori formalization, DOI 10.5281/zenodo.25365332. -/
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

open SquareTrace
variable {K D E Y : Alg d} {G G' : ℝ → Alg d} {Q : Finset S}

namespace Visible
variable {A W J T V M F : Alg d} {e c u : ℝ} {B : Layout}

/-- The component Q contains the exit. The remaining contribution to
the Hamiltonian acts outside that component. -/
def AfterCut (H : Alg d) (Q : Finset S) :=
  ∃ A X : Alg d, A.IsHermitian ∧ Supported d Qᶜ A ∧ Supported d Q X ∧ H = A + X

def link (H W : Alg d) (P : Finset S) :=
  linkRec (boltz (1/2) H) (half (averageOut P W)) (half W)

def quick (H W : Alg d) (P : Finset S) :=
  shortRec (boltz (1/2) H) (half (averageOut P W)) (half W)

def recovery (A H W : Alg d) (P : Finset S) :=
  smoothRec A H (priorRec (boltz (1/2) H) (half (averageOut P W)) (half W))

theorem AfterCut.end_support (h : AfterCut H Q)
    (hs : Supported d Q W) (P : Finset S) :
    Supported d Q (link H W P) ∧ Supported d Q (quick H W P) := by
  have : Nonempty (Config d) := config_ne d
  obtain ⟨A,X,ha,ht,hx,rfl⟩ := h
  rw [link,quick,boltz_out ht (by rwa [compl_compl])]
  exact rec_far (boltz_pd ha _) (Matrix.isUnit_exp _) (half_pd _) (half_pd _)
    (boltz_support ht _) (boltz_support hx _) (half_support hs)
    (half_support (avg_inside _ hs)) disjoint_compl_left

theorem after_change (hh : H.IsHermitian) (hk : K.IsHermitian)
    (hH : Supported d Pᶜ H) (hK : Supported d Pᶜ K) (hw : W.PosDef)
    (hv : ‖zPolar (dressed H (half W)) - zPolar (dressed K (half W))‖ ≤ c)
    (hy : ‖zPolar (dressed H (half (averageOut P W))) -
      zPolar (dressed K (half (averageOut P W)))‖ ≤ c) :
    ‖link H W P - link K W P‖ ≤ 2*c ∧ column P (quick H W P - quick K W P) ≤ 2*c := by
  have : Nonempty (Config d) := config_ne d
  have hp := half_gram hw P
  have hf := half_pd W
  have hg := half_pd (averageOut P W)
  have hG := (boltz_pd hh (1/2)).isUnit
  have hG' := (boltz_pd hk (1/2)).isUnit
  rw [hf.isHermitian.eq,hg.isHermitian.eq] at hp
  rw [two_mul]
  constructor
  · exact (link_compare (zPolar_unitary (hG'.mul hf.isUnit))
      (zPolar_unitary (hG.mul hg.isUnit))).trans (add_le_add hv hy)
  refine (short_change hG hG' hg.isUnit hf.isUnit hg.isHermitian hf.isHermitian
    (boltz_support hH _) (boltz_support hK _) (half_support (avg_support P W)) ?_).trans
    (add_le_add hv hy)
  rwa [hg.isHermitian.eq,hf.isHermitian.eq]

theorem recovery_support (ha : A.IsHermitian) (hh : H.IsHermitian)
    (hs : Supported d R A) (ht : Supported d R H) (hw : Supported d R W)
    (P : Finset S) : Supported d R (recovery A H W P) := by
  have : Nonempty (Config d) := config_ne d
  have h₀ := half_support (avg_inside P hw)
  have h₁ := half_support hw
  have h₂ := boltz_support ht (1/2)
  exact smooth_support ha hh hs ht (support_prod (support_prod h₁
    (support_prod (support_adj (polar_supported (support_prod h₂ h₁)))
      (polar_supported (support_prod h₂ h₀)))) (supported_inverse h₀ (half_pd _).isUnit))

end Visible
end Barrier.Thermal


