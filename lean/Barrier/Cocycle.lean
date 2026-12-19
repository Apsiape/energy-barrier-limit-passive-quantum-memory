import Barrier.UnitInfluence
import Mathlib.Analysis.Calculus.Deriv.Star

noncomputable section
open Matrix TwoD Set
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace Barrier
set_option linter.unusedSectionVars false
variable {A B S : Type} [Fintype A] [Fintype B] [Fintype S]
  [DecidableEq A] [DecidableEq B] [DecidableEq S]


open SquareTrace
namespace Schatten
variable {p q : ℝ} {X Y : Op A}

open NormedSpace
variable {K L W T : Op A}

open TwoD.B
variable {d : Sites S} {P U : Finset S}

open scoped ComplexConjugate
variable {H F J : Op A} {ε : ℝ}


/-- Relative real-time evolution, in a form convenient for real differentiation. -/
def cocycle (H K : Op A) (t : ℝ) :=
  exp (t • (-Complex.I • H)) * exp (t • (Complex.I • K))

theorem cocycle_deriv (H K : Op A) (t : ℝ) :
    HasDerivAt (cocycle H K)
      (-Complex.I • (H*cocycle H K t - cocycle H K t*K)) t := by
  convert! (hasDerivAt_exp_smul_const' (-Complex.I • H) t).mul
    (hasDerivAt_exp_smul_const (Complex.I • K) t) using 1
  simp only [cocycle,Matrix.smul_mul,Matrix.mul_smul,Matrix.mul_assoc,
    smul_sub,neg_smul,Matrix.neg_mul]
  abel

theorem cocycle_flow (H K : Op A) (t : ℝ) :
    cocycle H K t = flow (-H) (t*Complex.I) * flow K (t*Complex.I) := by
  simp only [cocycle,flow,mul_smul,smul_neg,neg_smul,Complex.coe_smul]

theorem cocycle_unitary (hh : H.IsHermitian) (hk : K.IsHermitian) (t : ℝ) :
    cocycle H K t ∈ unitary (Op A) := by
  rw [cocycle_flow]
  exact mul_mem (flow_unitary hh.neg (by simp)) (flow_unitary hk (by simp))

@[simp] theorem cocycle_zero (H K : Op A) : cocycle H K 0 = 1 := by
  simp [cocycle,exp_zero]

theorem cocycle_path (B : Op A) (hk : K.IsHermitian) (s t : ℝ) (X : Op A) :
    let V := cocycle (-CFC.log B) ((2*s) • K) t
    fullPath B K s X (t*Complex.I) = V * X * Vᴴ := by
  intro V
  have he : V = flow (QIT.mlog B) (t*Complex.I) * flow K (2*(t*Complex.I)*s) := by
    rw [show V = _ from cocycle_flow _ _ _,neg_neg]
    change flow (QIT.mlog B) _ * _ = _
    congr 1
    rw [flow,flow,← Complex.coe_smul,← mul_smul,Complex.ofReal_mul,Complex.ofReal_ofNat]
    congr 2
    ring
  rw [he,conjTranspose_mul,flow_adj hk,flow_adj (log_herm B)]
  simp only [fullPath,cKick,Matrix.mul_assoc,map_mul,map_ofNat,Complex.conj_ofReal,
    Complex.conj_I,mul_neg,neg_mul]

theorem cocycle_comm [Nonempty A] (B : Op A) (hk : K.IsHermitian) (s t : ℝ) (X : Op A)
    (h : ‖fullPath B K s X (t*Complex.I)-X‖ ≤ ε) :
    ‖bracket X (cocycle (-CFC.log B) ((2*s) • K) t)‖ ≤ ε := by
  let V := cocycle (-CFC.log B) ((2*s) • K) t
  have hu : V ∈ unitary (Op A) :=
    cocycle_unitary (log_herm B).neg (hk.smul (by simp [IsSelfAdjoint])) _
  have hv : Vᴴ * V = 1 := hu.1
  rw [cocycle_path B hk] at h
  have he : bracket X V = (X - V * X * Vᴴ) * V := by
    rw [Matrix.sub_mul,Matrix.mul_assoc (V * X),hv,Matrix.mul_one,bracket]
  change ‖bracket X V‖ ≤ _
  rw [he]
  apply (norm_mul_le _ _).trans
  rw [CStarRing.norm_of_mem_unitary hu,mul_one,norm_sub_rev]
  exact h

end Schatten
end Barrier

