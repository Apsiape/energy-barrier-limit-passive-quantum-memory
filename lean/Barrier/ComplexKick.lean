import Barrier.StripTransport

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

open Complex.HadamardThreeLines
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]

open scoped ComplexConjugate
open TwoD.B
variable {d : Sites S} {P U : Finset S} {s : ℝ}


def cKick (K : Op A) (z : ℂ) (X : Op A) := flow K z * X * flow K (-z)

theorem flow_inv (K : Op A) (z : ℂ) : flow K z * flow K (-z) = 1 := by
  rw [← flow_add,add_neg_cancel,flow_zero]

theorem flow_real (K : Op A) (s : ℝ) : flow K s = boltz (-s) K := by
  simp [flow,boltz,Complex.coe_smul]

theorem cKick_real (K : Op A) (s : ℝ) (X : Op A) :
    cKick K s X = kick K s X := by
  rw [cKick,flow_real,← Complex.ofReal_neg,flow_real,neg_neg,kick]

theorem cKick_mul (K : Op A) (z : ℂ) (X Y : Op A) :
    cKick K z X * cKick K z Y = cKick K z (X*Y) := by
  have hi : flow K (-z) * flow K z = 1 := by simpa using flow_inv K (-z)
  simp only [cKick,Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (flow K (-z)) (flow K z),hi,Matrix.one_mul]

theorem cKick_one (K : Op A) (z : ℂ) : cKick K z 1 = 1 := by
  rw [cKick,Matrix.mul_one,flow_inv]

theorem cKick_pair (K : Op A) (z w : ℂ) (X : Op A) :
    cKick K z (cKick K w X) = cKick K (z+w) X := by
  simp only [cKick,flow_add,neg_add_rev,Matrix.mul_assoc]

theorem cKick_unitary {K X : Op A} (h : K.IsHermitian) {z : ℂ} (hz : z.re = 0)
    (hx : X ∈ unitary (Op A)) : cKick K z X ∈ unitary (Op A) :=
  mul_mem (mul_mem (flow_unitary h hz) hx) (flow_unitary h (by simp [hz]))

theorem cKick_le [Nonempty A] {K : Op A} (h : K.IsHermitian) {z : ℂ}
    (hz : z.re = 0) (X : Op A) : ‖cKick K z X‖ ≤ ‖X‖ := by
  apply (norm_mul_le _ _).trans
  rw [CStarRing.norm_of_mem_unitary (flow_unitary h (show (-z).re = 0 by simp [hz])),mul_one]
  apply (norm_mul_le _ _).trans
  rw [CStarRing.norm_of_mem_unitary (flow_unitary h hz),one_mul]

theorem flow_support {K : Alg d} (h : Supported d P K) (z : ℂ) :
    Supported d P (flow K z) := by
  apply support_iff_miss.mpr
  exact fun x hx a b => ((support_iff_miss.mp h x hx a b).smul_left z).exp_left

theorem cKick_support {K X : Alg d} (h : Supported d P K) (hx : Supported d P X) (z : ℂ) :
    Supported d P (cKick K z X) :=
  support_prod (support_prod (flow_support h z) hx) (flow_support h (-z))

theorem flow_split {K D : Op A} (h : Commute K D) (z : ℂ) :
    flow (K+D) z = flow K z * flow D z := by
  unfold flow
  rw [smul_add]
  exact Matrix.exp_add_of_commute _ _ ((h.smul_left z).smul_right z)

theorem cKick_detach {K D X : Op A} (h : Commute K D) (g : Commute D X) (z : ℂ) :
    cKick (K+D) z X = cKick K z X := by
  have he : flow (K+D) (-z) = flow D (-z) * flow K (-z) := by
    rw [add_comm,flow_split h.symm]
  have ht : Commute (flow D z) X := (g.smul_left z).exp_left
  rw [cKick,flow_split h,he,Matrix.mul_assoc _ (flow D z) X,ht.eq,
    ← Matrix.mul_assoc (flow K z) X,Matrix.mul_assoc (flow K z * X),← Matrix.mul_assoc (flow D z),flow_inv,Matrix.one_mul]
  rfl

end Schatten
end Barrier

