import Barrier.WordError

noncomputable section
open Matrix TwoD Set
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace Barrier
set_option linter.unusedSectionVars false
variable {A B S : Type} [Fintype A] [Fintype B] [Fintype S]
  [DecidableEq A] [DecidableEq B] [DecidableEq S]

open TwoD.B Schatten
namespace Propagation
variable {d : Sites S} {F X Y : Finset S}
variable {H K J V W U R P T : Alg d}
variable {u v t p c M : ℝ}


theorem travel_left (H : Op A) (t : ℝ) :
    HasDerivAt (travel H) (-Complex.I • (H*travel H t)) t := by
  convert! hasDerivAt_exp_smul_const' (-Complex.I • H) t using 1
  rw [Matrix.smul_mul]; rfl

theorem travel_right (H : Op A) (t : ℝ) :
    HasDerivAt (travel H) (-Complex.I • (travel H t*H)) t := by
  convert! hasDerivAt_exp_smul_const (-Complex.I • H) t using 1
  rw [Matrix.mul_smul]; rfl

theorem advance (H U : Op A) (t : ℝ) :
    HasDerivAt (fun u => travel H u * U) (-Complex.I • (H*(travel H t*U))) t := by
  convert! (travel_left H t).mul_const U using 1
  rw [Matrix.smul_mul,Matrix.mul_assoc]

theorem retreat {K : Op A} (hk : K.IsHermitian) (R : Op A) (t : ℝ) :
    HasDerivAt (fun u => (travel K u * R)ᴴ)
      (Complex.I • ((travel K t * R)ᴴ * K)) t := by
  convert! (advance K R t).star using 1
  rw [Matrix.star_eq_conjTranspose,conjTranspose_smul,conjTranspose_mul K,hk.eq,star_neg,
    Complex.star_def,Complex.conj_I,neg_neg]

def source (H K U R O : Op A) :=
  error U R (bracket O K) + bracket O (H-K)*U

theorem error_deriv (H : Op A) {K : Op A} (hk : K.IsHermitian) (U R O : Op A) (t : ℝ) :
    let T := travel H t * U
    let V := travel K t * R
    HasDerivAt (fun u => error (travel H u * U) (travel K u * R) O)
      (-Complex.I • (H * error T V O + source H K T V O)) t := by
  intro T V
  have h := advance H U t
  convert! (h.const_mul O).sub
    (h.mul (((retreat hk R t).mul_const O).mul (advance K R t))) using 1
  simp only [T,V,source,error,bracket,Pi.mul_apply,Matrix.mul_add,Matrix.mul_sub,Matrix.sub_mul,
    Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_assoc,smul_add,smul_sub,
    neg_smul,Matrix.mul_neg,Matrix.neg_mul]
  abel

end Propagation
end Barrier

