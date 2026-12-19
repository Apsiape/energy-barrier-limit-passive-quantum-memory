import Barrier.EntropyTest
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

def pulse (H : Alg d) (s u : ℝ) (z : ℂ) :=
  flow H (-2*(s:ℂ)*(u*Complex.I+z))

def middle (P : Finset S) (η H : Alg d) (s u : ℝ) (z : ℂ) :=
  averageOut P ((phase H s u)ᴴ * mpow η (1+2*(s:ℂ)*z) * pulse H s u z)

def matchLeft (P : Finset S) (H : Alg d) (L : ℂ → Alg d) (z : ℂ) :=
  mpow (averageOut P H) (z-1) * averageOut P (mpow H (1-z) * L z)

theorem common_support (hh : Supported d P H) (hg : Supported d P G) (s u : ℝ) (z : ℂ) :
    Supported d P (commonRight H G s u z) :=
  support_prod (support_prod (flow_support hh _) (flow_support (support_add hh hg) _))
    (flow_support hh _)

theorem model_trace (h : Interaction d) (β : ℝ) (P R : Finset S) (hg : Supported d Pᶜ G)
    (η H : Alg d) (s u : ℝ) :
    let K := β • energy h
    let J := Schatten.inside h β Pᶜ
    let τ := localState η (phase K s u) P
    companion h β P R G η H s u =
      fun z => trace (mpow τ (-z) * middle P η K s u z *
        matchLeft P H (commonLeft h β P R) z * commonRight J G s u z) := by
  intro K J τ
  funext z
  let C := commonLeft h β P R z
  have hx := support_prod (support_prod (power_support (avg_support P (sqr η (phase K s u))) (-z))
    (show Supported d Pᶜ (middle P η K s u z) from avg_support _ _))
    (power_support (avg_support P H) (z-1))
  have hy := common_support (show Supported d Pᶜ J from inside_support _ _ _) hg s u z
  have he := avg_product hx hy (mpow H (1-z) * C)
  simpa only [K,J,τ,C,companion,sample,petz_adj,localState,middle,pulse,matchLeft,
    Matrix.mul_assoc] using he


end Barrier.Multi


