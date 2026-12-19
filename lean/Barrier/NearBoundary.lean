import Barrier.NearOrdered
noncomputable section
open Matrix TwoD TwoD.B Set MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace Barrier.Multi
open SquareTrace Schatten
set_option linter.unusedSectionVars false
variable {A B D : Type} [Fintype A] [Fintype B] [Fintype D]
  [DecidableEq A] [DecidableEq B] [DecidableEq D]
variable {ρ σ τ X Y T U V : Op A} {a b c u v s t p q r : ℝ}
variable {f g : ℝ → Op A}

open Block Propagation
variable {S : Type} [Fintype S] [DecidableEq S] {d : Sites S}
variable {H η ξ : Alg d} {B₀ : Block.Circuit d} {m T₀ : ℝ}

open Thermal Thermal.Visible
open scoped ComplexConjugate
variable {I : Type} [Fintype I] {P Q R : Finset S} {z : ℂ}
variable {J K : I → Alg d} {W G L M N : Alg d}

open Example
variable {A₁ A₂ F D₁ : Alg d}

open Thermal.Band Schedule
variable {μ : Micro} {n w : ℕ} {loc : S → Point μ n} {periodic : Bool}
variable {ℓ : S → ℕ} {h : Interaction d}

theorem edge_factor {B : Circuit d} (hξ : QIT.mlog ξ = B.full+G) (s u t : ℝ) :
    stripFactor B ξ s u (t*Complex.I) =
    inverseQ B s (u+t) * flow (B.full+G) ((((1-2*s)*t:ℝ):ℂ)*Complex.I) * phase B.full s u := by
  rw [stripFactor,stripInverse,clock_near,mpow,hξ,inverseQ]
  push_cast
  rw [mul_assoc (1-2*(s:ℂ))]

theorem near_physical (hh : Physical μ n periodic loc h R) (hl : Lipschitz periodic loc R ℓ)
    (e : Ready μ R.card w s) (hg : Supported d (below R ℓ (60*w))ᶜ G) (hG : G.IsHermitian)
    (hu : |u| ≤ windowSize μ*w) (ht : |t| ≤ windowSize μ*w)
    (hη : State η) (hp : η.PosDef) (hH : State H) (hh' : H.PosDef)
    (hxy : Supported d (below R ℓ (30*w)) H)
    (hξ : QIT.mlog ξ = μ.β • energy h + G) (ha : 0 < a) (hb : 0 < b) :
    let X := below R ℓ (10*w)
    let Z := (below R ℓ (30*w))ᶜ
    let B := circuit hh hl e.wide
    let L := first h μ.β X Z t
    let D := (shifts (Schatten.inside h μ.β Xᶜ) G s u t)ᴴ
    let c := 2*bill μ R.card w
    averageOut X (averageOut Z (sqr η (gapPath B s (u+t)))) ≤ a • averageOut X H →
    averageOut X (averageOut Z (sqr η (phase B.full s (u+t)))) ≤ b • averageOut X H →
    ‖stripValue B X η H ξ s u (t*Complex.I) -
      sample X η (phase B.full s u) H (phase B.full s (u+t)) (L*D) s (t*Complex.I)‖ ≤
        Real.sqrt a*(1+c)+Real.sqrt b*c := by
  intro X Z B L D c h₁ h₂
  have hk : B.full.IsHermitian := energy_herm _ _
  have hz : Supported d Xᶜ G := support_mono hg (compl_le_compl (below_mono R ℓ (by omega)))
  have he : ∀ M : ℝ, 0 ≤ M → Cost Z X M (stripFactor B ξ s u (t*Complex.I)-L*D) c := by
    intro M hM
    rw [edge_factor (B := B) (G := G) hξ]
    exact (first_factor hh hl e hg hG hu ht hM).1
  rw [gapPath_eq] at h₁
  rw [stripValue,clock_near]
  exact ordered_change hη hp (phase_unit hk s u) hH hh' (show Supported d Zᶜ H by
      simpa only [Z,compl_compl]) s t ha hb h₁ h₂ (first_support _ _ _ _ _)
    (shifts_support (inside_support _ _ _) hz s u t) (first_unitary _ _ _ _ _)
    (shifts_unitary (energy_herm (internal _ _) _) hG s u t) he

end Barrier.Multi


