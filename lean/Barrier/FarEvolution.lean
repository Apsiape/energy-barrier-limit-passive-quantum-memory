import Barrier.ComplexKick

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


def localPath (B K D : Op A) (s : ℝ) (X : Op A) (z : ℂ) :=
  cKick (QIT.mlog B) z (cKick K s (cKick D ((2*z-1)*s) X))

theorem localPath_inv (B K D : Op A) (s : ℝ) {X : Op A} (hx : X ∈ unitary (Op A)) (z : ℂ) :
    localPath B K D s Xᴴ z * localPath B K D s X z = 1 := by
  simp only [localPath,cKick_mul,show Xᴴ*X = 1 from hx.1,cKick_one]

theorem path_factor (B K D : Op A) (s : ℝ) (X : Op A) (z : ℂ) :
    localPath B K D s X z = (mpow B z * boltz (-s) K) *
      cKick D ((2*z-1)*s) X * (boltz s K * mpow B (-z)) := by
  rw [localPath,cKick_real,cKick,kick,mpow]
  simp only [Matrix.mul_assoc]

theorem factor_le {L R T : Op A} (hi : L*R = 1) (ht : T ∈ unitary (Op A))
    (hc : Commute T (Lᴴ*L)) : ‖L*T*R‖ ≤ 1 := by
  apply norm_of_gram _ _ zero_le_one
  rw [one_pow,one_smul]
  have he : (L*T)ᴴ * (L*T) = Lᴴ*L := by
    rw [conjTranspose_mul,← Matrix.mul_assoc,Matrix.mul_assoc Tᴴ,Matrix.mul_assoc Tᴴ,
      ← hc.eq,← Matrix.mul_assoc,show Tᴴ*T = 1 from ht.1,Matrix.one_mul]
  apply le_of_eq
  rw [conjTranspose_mul,← Matrix.mul_assoc,Matrix.mul_assoc Rᴴ,he,
    ← Matrix.mul_assoc,← conjTranspose_mul,hi,conjTranspose_one,Matrix.one_mul,hi]

theorem localPath_far {B K D Y X : Op A} (hb : IsStrictlyPositive B)
    (hK : K.IsHermitian) (hD : D.IsHermitian) (hc : Commute D Y) (hx : X ∈ unitary (Op A))
    (hy : Commute X Y) (he : B = boltz s K * Y * boltz s K) {z : ℂ} (hz : z.re = 1/2) :
    ‖localPath B K D s X z‖ ≤ 1 := by
  let u := (2*z-1)*s
  have hu : u.re = 0 := by simp [u,Complex.mul_re,hz]
  rw [path_factor]
  apply factor_le _ (cKick_unitary hD hu hx)
  · have h1 : (mpow B z)ᴴ * mpow B z = B := by
      rw [mpow_adj,← mpow_add,show conj z + z = 1 by apply Complex.ext <;> simp [hz]; norm_num,
        mpow_one hb.posDef]
    have h2 : boltz (-s) K * boltz s K = 1 := by simpa using boltz_cancel (-s) K
    rw [conjTranspose_mul,(boltz_herm hK _).eq,← Matrix.mul_assoc,
      Matrix.mul_assoc (boltz (-s) K),h1,he,← Matrix.mul_assoc,← Matrix.mul_assoc,h2,
      Matrix.one_mul,Matrix.mul_assoc,boltz_cancel,Matrix.mul_one]
    exact (((hc.smul_left u).exp_left).mul_left hy).mul_left (hc.smul_left (-u)).exp_left
  rw [Matrix.mul_assoc,← Matrix.mul_assoc (boltz (-s) K),
    show boltz (-s) K * boltz s K = 1 by simpa using boltz_cancel (-s) K,Matrix.one_mul]
  exact flow_inv _ _

end Schatten
end Barrier

