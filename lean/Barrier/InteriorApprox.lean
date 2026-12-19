import Barrier.InteriorRate
noncomputable section
open Matrix TwoD TwoD.B Set MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace Barrier.Nested
open Multi
open SquareTrace Schatten
set_option linter.unusedSectionVars false
variable {A B D : Type} [Fintype A] [Fintype B] [Fintype D]
  [DecidableEq A] [DecidableEq B] [DecidableEq D]
variable {ρ σ τ X Y T U V : Op A} {a b c u v s t p q r : ℝ}
variable {f g : ℝ → Op A}

open Block Propagation
variable {S : Type} [Fintype S] [DecidableEq S] {d : Sites S}
variable {H η ξ : Alg d} {B₀ : Block.Circuit d} {m : ℝ} {k : ℕ}

open Thermal Thermal.Visible
open scoped ComplexConjugate
variable {I : Type} [Fintype I] {P Q R : Finset S} {z : ℂ}
variable {J K : I → Alg d} {W G L M N : Alg d}

open Example
variable {Φ Ψ : ChannelSpace d}

open Thermal.Band Schedule
variable {μ : Micro} {n w : ℕ} {loc : S → Point μ n} {periodic : Bool}
variable {ℓ : S → ℕ} {h : Interaction d} {F U D₀ : Finset S}

theorem interior_approx (hh : Physical μ n periodic loc h R) (hs : Scale μ F R t k)
    (hp : P ⊆ R) (hf : F ⊆ R) (hq : Q ⊆ R)
    (hi : region periodic loc F t ∩ R ⊆ P) (hj : region periodic loc Q μ.r ∩ R ⊆ F)
    (hy : Supported d Pᶜ N) (hm : M.PosDef)
    (hg : let G := boltz (-(1/(2*(k:ℝ)))) (centered h μ.β R)
          M = G*N*G)
    (hl : ‖QIT.mlog M‖ ≤ margin μ R t) :
    ∃ T : Alg d, T.IsHermitian ∧ Supported d Qᶜ (T-centered h μ.β R) ∧
      ‖QIT.mlog (M^k) - T‖ ≤ drift μ F R t k := by
  have hk := hs.moment
  have hs' : |-(1/(2*(k:ℝ)))| = 1/(2*(k:ℝ)) := by
    rw [abs_neg,abs_of_pos (by positivity)]
  obtain ⟨Z,hz,hZ,he⟩ := spatial_log hh hp hs.deep (hs'.trans_le hs.localTime) hs.time
    (by rw [hs']; exact hs.short) (by rw [hs']; exact hs.volume) hf hq hi hj hy hm hg hl hs.near
  exact log_scale hk hm (centered_herm _ _ _) hz hZ he

theorem base_factor (hh : H.IsHermitian) (hw : W.PosDef) (k : ℕ)
    (hs : Supported d Pᶜ W) :
    let G := boltz (-(1/(2*(k:ℝ)))) H
    ∃ N, Supported d Pᶜ N ∧ base H W k = G*N*G := by
  intro G
  refine ⟨(cost H W k)⁻¹ • W⁻¹,
    support_scalar (supported_inverse hs hw.isUnit) _,?_⟩
  rw [base,test_inverse hh hw,flow_real,Matrix.mul_smul,Matrix.smul_mul]

end Barrier.Nested


