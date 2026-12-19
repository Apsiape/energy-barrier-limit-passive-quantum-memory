import Barrier.InterfaceWeight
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

theorem support_comm {P Q : Finset S} (hp : Supported d P X)
    (hq : Supported d Q Y) (hd : Disjoint P Q) : Commute X Y := by
  obtain ⟨A,rfl⟩ := hp
  obtain ⟨B,rfl⟩ := hq
  exact local_commute (embed_local _ A) hd _

theorem supported_left (hg : Continuous G) (hs : ∀ u, Supported d P (G u))
    (t : ℝ) : Supported d P (leftFlow G t) := by
  apply support_iff_miss.mpr
  intro x hx i j
  let M := unitAt d x i j
  have hh (u : ℝ) : HasDerivAt (fun v => rightFlow (-G) v * M * leftFlow G v) 0 u := by
    have h : G u * M = M * G u := (support_iff_miss.mp (hs u) x hx i j).eq
    convert! ((right_deriv hg.neg u).mul_const M).mul (left_deriv hg u) using 1
    simp only [Pi.neg_apply,mul_neg,neg_mul,mul_assoc]
    rw [← mul_assoc (G u) M,h]
    simp [mul_assoc]
  have ht := at_zero_of_const hh t
  rw [right_zero,left_zero,one_mul,mul_one] at ht
  have he := congrArg (fun W => leftFlow G t * W) ht
  rw [← mul_assoc,← mul_assoc,mul_eq_one_comm.mp (inverse_flow hg t),one_mul] at he
  exact he.symm

theorem supported_right (hg : Continuous G) (hs : ∀ u, Supported d P (G u))
    (t : ℝ) : Supported d P (rightFlow G t) := by
  apply support_iff_miss.mpr
  intro x hx i j
  let M := unitAt d x i j
  have hh (u : ℝ) : HasDerivAt (fun v => rightFlow G v * M * leftFlow (-G) v) 0 u := by
    have h : G u * M = M * G u := (support_iff_miss.mp (hs u) x hx i j).eq
    convert! ((right_deriv hg u).mul_const M).mul (left_deriv hg.neg u) using 1
    simp only [Pi.neg_apply,mul_neg,neg_mul,mul_assoc]
    rw [← mul_assoc (G u) M,h]
    simp [mul_assoc]
  have ht := at_zero_of_const hh t
  rw [right_zero,left_zero,one_mul,mul_one] at ht
  have he := congrArg (fun W => W * rightFlow G t) ht
  have hu := mul_eq_one_comm.mp (inverse_flow hg.neg t)
  rw [neg_neg] at hu
  rw [mul_assoc _ (leftFlow (-G) t),hu,mul_one] at he
  exact he

theorem flow_left_split (hg : Continuous G) (hg' : Continuous G')
    (hs : ∀ u, Supported d P (G u)) (hs' : ∀ u, Supported d Q (G' u))
    (hd : Disjoint P Q) (t : ℝ) :
    leftFlow (G+G') t = leftFlow G t * leftFlow G' t := by
  let f := fun u => rightFlow (-(G+G')) u * leftFlow G u * leftFlow G' u
  have hf (u) : HasDerivAt f 0 u := by
    have he := (support_comm (supported_left hg hs u) (hs' u) hd).eq
    convert! ((right_deriv (hg.add hg').neg u).mul (left_deriv hg u)).mul (left_deriv hg' u) using 1
    simp only [Pi.mul_apply,Pi.neg_apply,Pi.add_apply]
    simp only [mul_neg,neg_mul,mul_add,add_mul,mul_assoc]
    rw [← mul_assoc (G' u) (leftFlow G u),← he]
    simp only [mul_assoc]
    abel
  have hi := at_zero_of_const hf t
  unfold f at hi
  rw [right_zero,left_zero,left_zero,one_mul,mul_one] at hi
  have h := congrArg (fun W => leftFlow (G+G') t * W) hi
  rw [← mul_assoc,← mul_assoc,mul_eq_one_comm.mp (inverse_flow (hg.add hg') t),one_mul,mul_one] at h
  exact h.symm

end Barrier.Thermal

