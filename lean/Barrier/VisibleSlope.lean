import Barrier.VisibleEnds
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

variable {G G' A A' : ℝ → Op ι} {pos : Bool} {I : Finset S}

def relativeWave (K H : Op ι) (t : ℝ) := wave K (-t) * wave H t

def drive (K H : Op ι) (t : ℝ) := (-Complex.I) • LightCone.evolve K (K-H) (-t)

theorem wave_pair (K : Op ι) (t : ℝ) : wave K t * wave K (-t) = 1 := by
  rw [wave_eq,wave_eq,← flow_add,Complex.ofReal_neg,neg_mul,add_neg_cancel,flow_zero]

theorem relative_zero (K H : Op ι) : relativeWave K H 0 = 1 := by simp [relativeWave,wave_zero]

theorem relative_unitary {K H : Op ι} (hk : K.IsHermitian) (hh : H.IsHermitian)
    (t : ℝ) : relativeWave K H t ∈ unitary (Op ι) :=
  Submonoid.mul_mem _ (wave_unitary hk _) (wave_unitary hh _)

theorem relative_slope (K H : Op ι) (t : ℝ) :
    HasDerivAt (relativeWave K H) (drive K H t * relativeWave K H t) t := by
  convert! (wave_deriv_neg K t).mul (wave_deriv H t) using 1
  simp only [drive,relativeWave,LightCone.evolve,neg_neg,neg_smul,neg_mul,
    mul_smul_comm,smul_mul_assoc,mul_assoc]
  rw [← mul_assoc (wave K t) (wave K (-t)),wave_pair,one_mul,sub_mul,
    mul_sub,smul_sub]
  abel

theorem drive_cont (K H : Op ι) : Continuous (drive K H) := by
  have hc : Continuous (LightCone.evolve K (K-H)) :=
    continuous_iff_continuousAt.mpr fun t => (evolve_deriv _ _ t).continuousAt
  exact (continuous_const (y := -Complex.I)).smul (hc.comp continuous_id.neg)

theorem drive_skew {K H : Op ι} (hk : K.IsHermitian) (hh : H.IsHermitian)
    (t : ℝ) : (drive K H t)ᴴ = -drive K H t := by
  have he (u : ℝ) : (wave K u)ᴴ = wave K (-u) := by
    have hu := wave_unitary hk u
    exact (Matrix.inv_eq_left_inv hu.1).symm.trans
      (Matrix.inv_eq_right_inv (wave_pair _ _))
  simp [drive,LightCone.evolve,conjTranspose_smul,he,(hk.sub hh).eq,
    Matrix.mul_assoc]

end Visible
end Barrier.Thermal

