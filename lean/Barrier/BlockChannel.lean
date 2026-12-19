import Barrier.BlockGates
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

open Thermal Thermal.Band Thermal.Visible LightCone
variable {μ : Micro} {L : ℕ} {periodic : Bool} {loc : S → Point μ L}
variable {R : Finset S} {ℓ : S → ℕ} {w m : ℕ} {i l : Fin h.count}
variable {I J : Finset (Fin h.count)}

variable {ι : Type} [Fintype ι] {U : Alg d} {K : ι → Alg d} {z : ℂ}

def dual (K : ι → Alg d) (M : Alg d) := ∑ i, (K i)ᴴ * M * K i

def act (K : ι → Alg d) (M : Alg d) := ∑ i, K i * M * (K i)ᴴ

/-- A channel with local Kraus operators whose adjoint avoids the discarded region. -/
structure Discards (P X : Finset S) (K : ι → Alg d) : Prop where
  unital : dual K 1 = 1
  localOp : ∀ i, Supported d X (K i)
  avoids : ∀ M, Supported d Pᶜ (dual K M)

theorem rotate_dual (U : Alg d) (K : ι → Alg d) (M : Alg d) :
    dual (fun i => rotate U (K i)) M = rotate U (dual K (rotate Uᴴ M)) := by
  simp only [dual,rotate,conjTranspose_mul,conjTranspose_conjTranspose,
    Matrix.mul_sum,Matrix.sum_mul,Matrix.mul_assoc]

theorem Discards.rotate (hk : Discards P X K) (hu : U ∈ unitary (Alg d))
    (hi : ∀ T, Supported d X T → Supported d F (Block.rotate U T))
    (ho : ∀ T, Supported d Pᶜ T → Supported d Qᶜ (Block.rotate U T)) :
    Discards Q F (fun i => Block.rotate U (K i)) := by
  refine ⟨?_,fun i => hi _ (hk.localOp i),fun M => ?_⟩
  · have he : Block.rotate Uᴴ 1 = 1 := by
      rw [Block.rotate,Matrix.mul_one,Matrix.conjTranspose_conjTranspose]
      exact hu.1
    rw [rotate_dual,he,hk.unital,Block.rotate,Matrix.mul_one]
    exact hu.2
  · rw [rotate_dual]
    exact ho _ (hk.avoids _)

theorem exact_channel (hh : Physical μ L periodic loc h R) (hl : Lipschitz periodic loc R ℓ)
    (hw : 2*⌊μ.r⌋₊ ≤ w) (hw' : 0 < w) (hz : z.re = 0)
    (hp : P ⊆ below R ℓ (5*w)) (hf : below R ℓ (45*w) ⊆ F)
    (hk : Discards (below R ℓ (10*w)) (below R ℓ (30*w)) K) :
    Discards P F (fun i => rotate ((circuit hh hl hw).transform z) (K i)) :=
  hk.rotate (gate_unitary hh hl hw hz)
    (fun _ ht => support_mono (rotate_in hh hl hw hw' hz ht) hf)
    (fun _ ht => support_mono (rotate_out hh hl hw hw' hz ht) (compl_le_compl hp))

end Barrier.Block


