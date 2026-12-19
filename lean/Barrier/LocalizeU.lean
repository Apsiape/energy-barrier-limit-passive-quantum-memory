import Barrier.DriveGap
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

namespace Layout
variable {B : Layout}

def limitA (B : Layout) (μ : Micro) (q : ℝ) :=
  min (min (1/2) (B.echoTime μ 0)) (min (B.echoTime μ (B.finalRate μ)) (B.pairTime μ q))

theorem limitA_pos (B : Layout) (μ : Micro) (q : ℝ) : 0 < B.limitA μ q :=
  lt_min (lt_min (by norm_num) (B.echoTime_pos _ _))
    (lt_min (B.echoTime_pos _ _) (B.pairTime_pos _ _))

theorem path_A {K X : Op ι} (hk : K.IsHermitian) (hx : X.IsHermitian)
    (H : Op ι) (s : ℝ) :
    Path (kickedA H s K X) (fun u => kick H s (leftFlow (genA K X) u))
      (fun u => kick H s ((leftFlow (genA K X) u)ᴴ)) := by
  have he : (fun u => (leftFlow (genA K X) u)ᴴ) = rightFlow (-genA K X) := by
    funext u
    rw [← left_inv (genA_cont hk hx)]
    exact (Matrix.inv_eq_left_inv (cut_unitary hk hx u).1).symm
  have hp : Path (genA K X) (leftFlow (genA K X)) (fun u => (leftFlow (genA K X) u)ᴴ) := by
    rw [he]
    exact left_path (genA_cont hk hx)
  exact hp.kicked H s

/-- Second relative product of §8, in the prescribed multiplication order. -/
theorem localize_U (hD : μ.D = 2)
    (hr : B.Interfaces periodic loc R g₀ K K' j root lines V T)
    (hk : K.IsHermitian) (hk' : K'.IsHermitian) (hv : (∑ i, V i).IsHermitian)
    (hs : 0 ≤ s) (ht : s ≤ B.limitA μ q) (hq : B.lossA μ ≤ q) (hj : 0 ≤ j)
    (he : Fintype.card τ * B.gainA μ q * Real.exp (-q*j) ≤ 1/2) :
    ‖kick (μ.β • energy g₀) s
      (leftFlow (genA K' (∑ i, V i)) 1 * (leftFlow (genA K (∑ i, V i)) 1)ᴴ) - 1‖ ≤
      2*(Fintype.card τ * B.gainA μ q * Real.exp (-q*j)) := by
  have : Nonempty (Config d) := config_ne d
  simp only [limitA,le_min_iff] at ht
  have h₁ := path_A hk' hv (μ.β • energy g₀) s
  have h₂ := path_A hk hv (μ.β • energy g₀) s
  have hn := B.gainA_nonneg μ q
  rw [kick_product]
  exact h₁.endpoint h₂ (by positivity) he fun _ hu =>
    hr.change hD h₁ ⟨hs,ht.1.1⟩ ht.1.2 ht.2.1 ht.2.2 hq hj hu

end Layout
end Barrier.Thermal

