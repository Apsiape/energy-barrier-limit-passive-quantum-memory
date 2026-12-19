import Barrier.FarValue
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

open Thermal.Band
variable {μ : Micro} {D₀ : Finset S} {n w : ℕ} {periodic : Bool} {loc : S → Point μ n}
variable {ℓ : S → ℕ} {h : Interaction d}

def Upper (P D₀ : Finset S) (η H : Alg d) (p s r : ℝ) :=
  ∀ {I : Type} [Fintype I] (K : I → Alg d), Discards P D₀ K →
    value p (testInput η (flow H (-(s:ℂ))) s) (flow H s) K ≤ r

theorem far (hh : Physical μ n periodic loc h R) (hl : Lipschitz periodic loc R ℓ)
    (hw : 2*⌊μ.r⌋₊ ≤ w) (hw' : 0 < w)
    (ha : P ⊆ below R ℓ (5*w)) (hd : below R ℓ (45*w) ⊆ D₀)
    (hp : η.PosDef) (hg : State ξ) (hg' : ξ.PosDef)
    (hH : H.PosDef) (hxy : Supported d (below R ℓ (30*w)) H)
    (hpq : p.HolderConjugate q) (hp₁ : 1 < p) (hq₁ : 1 < q) (he : 1/q = 1/2-s)
    (hr : Upper P D₀ η (μ.β • energy h) p s r) (u t : ℝ) :
    ‖stripValue (circuit hh hl hw) (below R ℓ (10*w)) η H ξ s u (edgePoint t)‖ ≤ r := by
  let X := below R ℓ (10*w)
  obtain ⟨I,hI,K,hK⟩ := eraser d X
  have hz : (clock s u (edgePoint t)).re = 0 := by rw [clock_far]; simp
  have hu := gate_unitary hh hl hw hz
  have hb : (circuit hh hl hw).full.IsHermitian := energy_herm _ _
  apply (exact_pair hb hK hu hp hg hg' hpq hp₁ hq₁ he).trans
  apply hr
  exact exact_channel hh hl hw hw' hz ha hd
    (hK.channel (below_mono _ _ (by omega)) (petz_support hxy _ _) (petz_normal hH _ _))

end Barrier.Multi


