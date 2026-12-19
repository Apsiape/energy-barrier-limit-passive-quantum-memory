import Barrier.BallEvolution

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


def fullPath (B K : Op A) (s : ℝ) (X : Op A) (z : ℂ) :=
  cKick (QIT.mlog B) z (cKick K (2*z*s) X)

structure EvolutionData (B K D R F Y : Op A) (s M C : ℝ) : Prop where
  positive : IsStrictlyPositive B
  sandwich : B = boltz s K * Y * boltz s K
  herm : K.IsHermitian
  ball : D.IsHermitian
  detached : Commute D R
  far : Commute F K
  farBall : Commute F D
  outside : Commute D Y
  cost : 0 ≤ M
  left : ‖ratioFlow K (D+R) s‖ ≤ Real.exp (M/2)
  right : ‖ratioFlow (D+R) K s‖ ≤ Real.exp (M/2)
  size : Real.exp M ≤ C
  lip : (4 * |s| * ‖D‖ + 2*‖-CFC.log B - F‖)*Real.exp M ≤ C

def PathApprox (B K D : Op A) (s w ε : ℝ) (X : Op A) :=
  ∀ z : ℂ, z.re = 0 → |z.im| ≤ w →
    ‖localPath B K D s X z - fullPath B K s X z‖ ≤ ε

variable [Nonempty A] {B K D R F Y X : Op A} {M C w ε : ℝ}

theorem EvolutionData.growth (H : EvolutionData B K D R F Y s M C)
    (hx : X ∈ unitary (Op A)) (hr : Commute R X) (hy : Commute X Y)
    (hw : 0 ≤ w) (he : 0 ≤ ε) (ha : PathApprox B K D s w ε X) :
    StripGrowth (localPath B K D s X) (ε+M*Real.exp (-w)) ∧
    ∀ z : ℂ, z.re = 0 ∨ z.re = 1/2 → ‖localPath B K D s X z‖ ≤ C := by
  have hn := (CStarRing.norm_of_mem_unitary hx).le
  have h₀ (z : ℂ) (hz : z.re = 0) : ‖localPath B K D s X z‖ ≤ Real.exp M := by
    apply (near_size H.ball H.detached hr hn H.left H.right hz).trans_eq
    rw [exp_square,show 2*(M/2) = M by ring]
  have h₁ (z : ℂ) (hz : z.re = 1/2) : ‖localPath B K D s X z‖ ≤ 1 :=
    localPath_far H.positive H.herm H.ball H.outside hx hy H.sandwich hz
  refine ⟨strip_growth (localPath_diff _ _ _ _ _) (localPath_bdd _ _ H.ball _ _)
    hw H.cost he h₁ h₀ ?_,?_⟩
  · intro z hz ht
    have hu : ‖fullPath B K s X z‖ ≤ 1 :=
      (cKick_le (log_herm B) hz _).trans
        ((cKick_le H.herm (show (2*z*s).re = 0 by simp [Complex.mul_re,hz]) X).trans hn)
    linarith [ha z hz ht,norm_sub_norm_le (localPath B K D s X z) (fullPath B K s X z)]
  rintro z (hz|hz)
  · exact (h₀ z hz).trans H.size
  exact (h₁ z hz).trans ((Real.one_le_exp_iff.mpr H.cost).trans H.size)

theorem EvolutionData.transport (H : EvolutionData B K D R F Y s M C)
    (hx : X ∈ unitary (Op A)) (hr : Commute R X) (hy : Commute X Y) (hf : Commute F X)
    (hr' : Commute R Xᴴ) (hy' : Commute Xᴴ Y)
    (hw : 1 ≤ w) (he : 0 < ε)
    (ha : PathApprox B K D s w ε X) (hb : PathApprox B K D s w ε Xᴴ)
    {δ : ℝ} (hd : 0 < δ) (hd' : δ ≤ 1/4)
    (hs : 16*(ε+M*Real.exp (-w))*Real.exp 2 ≤ δ^4)
    {z : ℂ} (hz : z ∈ vertical 0) :
    ‖fullPath B K s X z - X‖ ≤ 2*ε + (16*C+12)*δ := by
  have hw' := zero_le_one.trans hw
  obtain ⟨h₁,hE⟩ := H.growth hx hr hy hw' he.le ha
  have hx' : Xᴴ ∈ unitary (Op A) := by
    exact ⟨by change (Xᴴ)ᴴ * Xᴴ = 1; rw [conjTranspose_conjTranspose]; exact hx.2,
      by change Xᴴ * (Xᴴ)ᴴ = 1; rw [conjTranspose_conjTranspose]; exact hx.1⟩
  have h₂ := (H.growth hx' hr' hy' hw' he.le hb).1
  have hc := add_pos_of_pos_of_nonneg he (mul_nonneg H.cost (Real.exp_pos (-w)).le)
  have hl (v : ℂ) (hv : v ∈ vertical 0) (u : ℂ) (hu : u.re = 0) :
      ‖localPath B K D s X u - localPath B K D s X v‖ ≤ C * ‖u-v‖ := by
    apply (near_lip H.ball H.detached hr (CStarRing.norm_of_mem_unitary hx).le H.left H.right
      H.far H.farBall hf hu hv.1).trans
    rw [exp_square,show 2*(M/2) = M by ring]
    exact mul_le_mul_of_nonneg_right H.lip (norm_nonneg _)
  have ht := strip_transport h₁ h₂ (localPath_inv _ _ _ _ hx) hc
    ((Real.exp_pos _).trans_le H.size) hE hl hd hd' hs hz
  have h0 := ha 0 rfl (by simpa using hw')
  have hzero : fullPath B K s X 0 = X := by simp [fullPath,cKick]
  rw [hzero] at h0
  have hz' := ha z hz.1 (hz.2.trans hw)
  rw [norm_sub_rev] at hz'
  have hu := norm_sub_le_norm_sub_add_norm_sub (fullPath B K s X z) (localPath B K D s X z) X
  have hv := norm_sub_le_norm_sub_add_norm_sub (localPath B K D s X z) (localPath B K D s X 0) X
  linarith

end Schatten
end Barrier

