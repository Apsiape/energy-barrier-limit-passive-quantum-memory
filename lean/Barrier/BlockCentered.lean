import Barrier.BlockDecay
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

theorem active_physical (hh : Physical μ L periodic loc h R) :
    Physical μ L periodic loc (active h R) R :=
  ⟨active_local hh.bounds R,hh.dim,hh.live⟩

theorem full_inside (hh : Physical μ L periodic loc h R) :
    Schatten.inside h β R = β • energy h := by
  rw [inside_eq,energy,Finset.smul_sum]
  exact Finset.sum_congr rfl fun i _ => ite_eq_left (hh.live i)

theorem active_norm (hh : Physical μ L periodic loc h R) :
    ‖μ.β • energy (active h R)‖ ≤ (R.card:ℝ)*μ.z*(uniformBounds μ).J₀ := by
  let I := Finset.univ.filter fun i => (h.supp i).Nonempty
  have he : μ.β • energy (active h R) = total h μ.β I := by
    rw [energy,Finset.smul_sum,total,Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro i _
    simp [active,hh.live i,smul_ite]
  rw [he]
  exact total_norm hh fun i hi => (Finset.mem_filter.mp hi).2

theorem active_shift (hh : Physical μ L periodic loc h R)
    (ht : Supported d F T) (hh' : T.IsHermitian) :
    ∃ W, Supported d F W ∧ W.IsHermitian ∧
      β • energy h + T = β • energy (active h R) + W := by
  refine ⟨Schatten.inside h β ∅ + T,support_add (support_mono (inside_support _ _ _) (Finset.empty_subset _)) ht,
    (energy_herm (internal h ∅) β).add hh',?_⟩
  rw [active_center,centered,full_inside hh]
  abel

end Barrier.Block


