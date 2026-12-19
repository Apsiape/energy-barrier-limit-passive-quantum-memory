import Barrier.FarBridge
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

theorem edge_formula (t : ℝ) : edgePoint t = (1:ℂ)/2 + (t:ℂ)*Complex.I := by
  apply Complex.ext <;> norm_num [edgePoint]

def tilted (η : Op A) (s t : ℝ) := mpow η (1/2 + 2*(s:ℂ)*t*Complex.I)

def inputRoot (η : Op A) (s : ℝ) := mpow η (1/2 + (s:ℂ))

theorem tilted_gram (h : ρ.PosDef) (s t : ℝ) : tilted ρ s t * (tilted ρ s t)ᴴ = ρ := by
  rw [tilted,mpow_adj,← mpow_add]
  convert! mpow_one h using 2
  simp [map_ofNat]
  ring

theorem tilted_input (ρ : Op A) (s t : ℝ) :
    tilted ρ s t * (inputRoot ρ s)ᴴ = mpow ρ (1+2*(s:ℂ)*edgePoint t) := by
  rw [tilted,inputRoot,mpow_adj,← mpow_add]
  congr 1
  simp [map_ofNat,edge_formula]
  ring

theorem input_gram (ρ : Op A) (s : ℝ) :
    inputRoot ρ s * (inputRoot ρ s)ᴴ = mpow ρ (1+2*(s:ℂ)) := by
  rw [inputRoot,mpow_adj,← mpow_add]
  congr 1
  simp [map_ofNat]
  ring

def localState (η V : Alg d) (P : Finset S) := averageOut P (sqr η V)

theorem local_pd (hp : η.PosDef) (hv : W ∈ unitary (Alg d)) (P : Finset S) :
    (localState η W P).PosDef := by
  apply avg_positive
  exact hp.conjTranspose_mul_mul_same (Matrix.mulVec_injective_of_isUnit
    (isUnit_iff_exists.mpr ⟨Wᴴ,hv.2,hv.1⟩))

theorem Erase.coiso (hk : Erase P K) (hp : η.PosDef) (hv : W ∈ unitary (Alg d)) (s t : ℝ) :
    rowSq (family K (W * mpow (localState η W P) (-edgePoint t)) (Wᴴ*tilted η s t)) = 1 := by
  apply hk.unit
  have hτ := mpow_cancel (local_pd hp hv P) t
  unfold localState sqr at hτ
  rw [conjTranspose_mul Wᴴ,conjTranspose_conjTranspose,conjTranspose_mul W,
    Matrix.mul_assoc Wᴴ,← Matrix.mul_assoc (tilted η s t), tilted_gram hp,
    ← Matrix.mul_assoc Wᴴ,Matrix.mul_assoc W,Matrix.mul_assoc W,
    ← Matrix.mul_assoc (mpow _ _ * _) _ _,localState,sqr]
  rw [hτ,Matrix.one_mul]
  exact hv.2

end Barrier.Multi


