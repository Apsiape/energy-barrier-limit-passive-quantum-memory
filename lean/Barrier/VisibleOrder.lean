import Barrier.TubeWeight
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
variable {C : ℝ} {T M : Alg d}

def Control (T M : Op ι) (C : ℝ) := M*T*Mᴴ ≤ C^2 • T

theorem right_gram (X : Op ι) (C : ℝ) (hc : ‖X‖ ≤ C) :
    X * Xᴴ ≤ C^2 • (1 : Op ι) := by
  simpa only [conjTranspose_conjTranspose] using
    gram_bound Xᴴ C (by rwa [Matrix.l2_opNorm_conjTranspose])

theorem move {T M D X : Op ι} (ht : T = D * Dᴴ)
    (hm : M * D = D * X) (hx : ‖X‖ ≤ C) : Control T M C := by
  have h := amp_mono D (right_gram X C hx)
  rw [← mul_assoc,← hm,mul_assoc (M*D),← conjTranspose_mul,← hm,conjTranspose_mul,
    mul_smul_comm,mul_one,smul_mul_assoc] at h
  rw [Control,ht,← mul_assoc,mul_assoc (M*D)]
  exact h

theorem estimate {T M D R : Op ι} (ht : T = D * Dᴴ)
    (hr : R * D = 1) (hc : 0 ≤ C) (h : Control T M C) :
    ‖R * M * D‖ ≤ C := by
  have he := amp_mono R h
  have hu : R * (C^2 • T) * Rᴴ = C^2 • (1 : Op ι) := by
    rw [ht,mul_smul_comm,smul_mul_assoc,← mul_assoc R D,hr,one_mul,← conjTranspose_mul,
      hr,conjTranspose_one]
  rw [hu,ht] at he
  rw [← Matrix.l2_opNorm_conjTranspose]
  apply norm_of_gram _ C hc
  rw [conjTranspose_conjTranspose,conjTranspose_mul,conjTranspose_mul]
  simpa only [mul_assoc,conjTranspose_mul] using he

end Visible
end Barrier.Thermal

