import Barrier.RelativeWaveBound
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

theorem twist_slope [Nonempty ι] (T : Op ι) (pos : Bool)
    (hd : ∀ u, HasDerivAt A (G u * A u) u) (u : ℝ) :
    HasDerivAt (fun v => twist T pos (A v)) (twist T pos (G u) * twist T pos (A u)) u := by
  rw [← twist_mul]
  exact ((hd u).const_mul _).mul_const _

theorem twist_zero [Nonempty ι] (T : Op ι) (pos : Bool) : twist T pos 1 = 1 := by
  simp only [twist,mul_one,flow_redo]

theorem twist_wave [Nonempty ι] {K H : Op ι} (hk : K.IsHermitian) (hh : H.IsHermitian)
    (T : Op ι) (pos : Bool) (hc : 0 ≤ C) (hs : |t| *C ≤ 1/2)
    (hb : ∀ u, |u| ≤ |t| → ‖twist T pos (drive K H u) - drive K H u‖ ≤ C) :
    ‖twist T pos (relativeWave K H t) - relativeWave K H t‖ ≤ 2*(|t| *C) := by
  refine relative_compare (A' := fun v => twist T pos (relativeWave K H v))
    (relative_zero _ _) ?_ (relative_slope K H) (twist_slope T pos (relative_slope K H))
    (relative_unitary hk hh) (drive_skew hk hh) hc hs hb
  rw [relative_zero,twist_zero]

theorem local_wave (hk : K.IsHermitian) (hh : H.IsHermitian)
    (hc : 0 ≤ C) (hs : |t| *C ≤ 1/2)
    (hb : ∀ u, |u| ≤ |t| → ‖averageOut Iᶜ (drive K H u) - drive K H u‖ ≤ C) :
    ∃ U ∈ unitary (Alg d), Supported d I U ∧ ‖U - relativeWave K H t‖ ≤ 2*(|t| *C) := by
  have : Nonempty (Config d) := config_ne d
  let L := fun u => averageOut Iᶜ (drive K H u)
  have hl : Continuous L := (averageMap d Iᶜ).continuous.comp (drive_cont K H)
  have hs' (u) : (L u)ᴴ = -L u := by
    unfold L
    rw [avg_adj,drive_skew hk hh,← avg_apply,map_neg,avg_apply]
  have hu (u) : Supported d I (L u) := by
    simpa only [compl_compl] using avg_support Iᶜ (drive K H u)
  exact ⟨_,left_unitary hl hs' t,supported_left hl hu t,
    relative_compare (relative_zero K H) (left_zero _) (relative_slope K H)
      (left_deriv hl) (relative_unitary hk hh) (drive_skew hk hh) hc hs hb⟩

def twistMap (T : Op ι) (pos : Bool) : Op ι →L[ℂ] Op ι :=
  let L := if pos then QIT.mlog T else -QIT.mlog T
  ((ContinuousLinearMap.mul ℂ (Op ι)).flip (flow (-L) (1/2))).comp
    (ContinuousLinearMap.mul ℂ (Op ι) (flow L (1/2)))

theorem twist_apply (T : Op ι) (pos : Bool) (X : Op ι) :
    twistMap T pos X = twist T pos X := rfl

end Visible
end Barrier.Thermal

