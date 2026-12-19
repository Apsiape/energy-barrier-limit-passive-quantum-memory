import Barrier.Alignment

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

variable {V R D : Op A}


def align (P : Finset S) (H K : Alg d) (t : ℝ) :=
  cocycle H K t * (averageOut P (cocycle H K t))ᴴ

def defect (P : Finset S) (H K F T : Alg d) :=
  averageOut P (H*T-T*K) - F * averageOut P T - bracket K (averageOut P T)

theorem defect_split {F K J : Alg d} (hf : Supported d Pᶜ F) (hj : Supported d P (K-J))
    (H T : Alg d) :
    let V := averageOut P T
    defect P H K F T = (averageOut P (H-F)-J)*V - V*(averageOut P K-J) +
      averageOut P ((H-F)*(T-V) - (T-V)*K) := by
  intro V
  have hv : Supported d Pᶜ V := avg_support _ _
  have hc := (commute_outside hj hv).eq
  rw [Matrix.sub_mul,Matrix.mul_sub] at hc
  have ha : averageOut P ((H-F)*(T-V) - (T-V)*K) =
      averageOut P (H*T-T*K) - F*V - (averageOut P (H-F)*V - V*averageOut P K) := by
    rw [show (H-F)*(T-V) - (T-V)*K = (H*T-T*K) - F*T - ((H-F)*V-V*K) by
      simp only [Matrix.sub_mul,Matrix.mul_sub]; abel,avg_sub,avg_sub,avg_sub P ((H-F)*V),
      average_left hf,average_left hv,average_right hv]
  rw [ha,defect,bracket,Matrix.sub_mul,Matrix.mul_sub]
  change averageOut P (H*T-T*K) - F*V - (K*V - V*K) = _
  rw [show K*V - V*K = J*V - V*J by
    rw [sub_eq_sub_iff_sub_eq_sub]; exact hc]
  abel

theorem align_deriv {K F : Alg d} (hk : K.IsHermitian) (hf : F.IsHermitian)
    (P : Finset S) (H : Alg d) (t : ℝ) :
    let T := cocycle H K t
    HasDerivAt (align P H K) (-Complex.I •
      (H*align P H K t - align P H K t*(K+F) - T*(defect P H K F T)ᴴ)) t := by
  intro T
  have hd := cocycle_deriv H K t
  have ht := ((averageMap d P).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t hd
  have hg : HasDerivAt (fun u => averageOut P (cocycle H K u))
      (-Complex.I • averageOut P (H*T-T*K)) t := by
    change HasDerivAt _ (averageMap d P (-Complex.I • (H*T-T*K))) _ at ht
    rw [map_smul] at ht
    exact ht
  convert! hd.mul hg.star using 1
  simp only [T,align,defect,bracket,Matrix.star_eq_conjTranspose,conjTranspose_smul,
    conjTranspose_sub,conjTranspose_mul,hk.eq,hf.eq,star_neg,Complex.star_def,
    Complex.conj_I,neg_neg,Matrix.neg_mul,Matrix.smul_mul,Matrix.mul_smul,Matrix.mul_sub,Matrix.sub_mul,
    Matrix.mul_add,Matrix.mul_assoc,smul_sub,smul_add,neg_smul]
  abel

end Schatten
end Barrier

