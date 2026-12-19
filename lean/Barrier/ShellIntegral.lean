import Barrier.RealLocalization
noncomputable section
open Matrix MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
open TwoD TwoD.B
namespace Barrier.LightCone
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



def shellMap (d : Sites S) (Z : ℕ → Finset S) (j : ℕ) : Alg d →L[ℂ] Alg d :=
  Nat.casesOn (motive := fun _ => Alg d →L[ℂ] Alg d) j (averageMap d (Z 0)ᶜ)
    (fun n => averageMap d (Z (n+1))ᶜ - averageMap d (Z n)ᶜ)

theorem shell_apply (Z : ℕ → Finset S) (X : Alg d) (j : ℕ) :
    shellMap d Z j X = shell Z X j := by cases j <;> rfl

theorem shell_smul (Z : ℕ → Finset S) (X : Alg d) (c : ℂ) (q : ℝ) (m : ℕ) :
    shellCost Z (c • X) q m = ‖c‖ * shellCost Z X q m := by
  unfold shellCost
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun n _ => by
    rw [← shell_apply,map_smul,norm_smul,mul_left_comm,shell_apply]

theorem integral_support (hf : Integrable f ν) (hh : ∀ t, Supported d P (f t)) :
    Supported d P (∫ t, f t ∂ν) := by
  have he : averageOut Pᶜ (∫ t, f t ∂ν) = ∫ t, f t ∂ν := by
    have ha := (averageMap d Pᶜ).integral_comp_comm hf
    have hg (t) : averageOut Pᶜ (f t) = f t := avg_fixed (by rw [compl_compl]; exact hh t)
    simpa only [avg_apply,hg] using ha.symm
  simpa only [compl_compl,he] using avg_support Pᶜ (∫ t, f t ∂ν)

theorem integral_shell_bound (hf : Integrable f ν) (hg : Integrable g ν)
    (hh : ∀ t, shellCost Z (f t) q m ≤ g t) :
    shellCost Z (∫ t, f t ∂ν) q m ≤ ∫ t, g t ∂ν := by
  let u := fun (n : ℕ) t => Real.exp (q*n) * ‖shellMap d Z n (f t)‖
  have hu (n : ℕ) : Integrable (u n) ν :=
    ((shellMap d Z n).integrable_comp hf).norm.const_mul _
  have hs : ∀ t, ∑ n ∈ Finset.range (m+1), u n t ≤ g t := by
    simpa only [u,shell_apply,shellCost] using hh
  apply le_trans _ (integral_mono (integrable_finsetSum _ (fun n _ => hu n)) hg hs)
  rw [integral_finsetSum _ (fun n _ => hu n)]
  refine Finset.sum_le_sum fun n _ => ?_
  unfold u
  rw [integral_const_mul,← shell_apply,← (shellMap d Z n).integral_comp_comm hf]
  exact mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) (Real.exp_pos _).le

end Barrier.LightCone

