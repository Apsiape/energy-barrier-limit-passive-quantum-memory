import Barrier.Word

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


def error (U R O : Op A) := O*U - U*(Rᴴ*O*R)

theorem error_one (U R : Op A) (hr : R ∈ unitary (Op A)) : error U R 1 = 0 := by
  rw [error,Matrix.one_mul,Matrix.mul_one,show Rᴴ*R = 1 from hr.1,Matrix.mul_one,sub_self]

theorem error_mul (U R O Z : Op A) (hr : R ∈ unitary (Op A)) :
    error U R (O*Z) = O*error U R Z + error U R O*(Rᴴ*Z*R) := by
  have he : R * (Rᴴ * (Z*R)) = Z*R := by
    rw [← Matrix.mul_assoc,show R*Rᴴ = 1 from hr.2,Matrix.one_mul]
  simp only [error,Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_assoc,he]
  abel

theorem gate_error (h : Gate F V W) (U R : Alg d) {O : Alg d} (ho : Supported d Fᶜ O) :
    error (V*U) (W*R) O = V * error U R (Vᴴ*O*V) := by
  have he : Wᴴ*O*W = Vᴴ*O*V := by
    rcases h.pair with ⟨rfl,_⟩|⟨rfl,hs⟩
    · rfl
    rw [conjTranspose_one,Matrix.one_mul,Matrix.mul_one,Matrix.mul_assoc,
      (commute_outside hs ho).eq.symm,← Matrix.mul_assoc,show Vᴴ*V = 1 from h.unit.1,
      Matrix.one_mul]
  have hg : V*(Vᴴ*(O*(V*U))) = O*(V*U) := by
    rw [← Matrix.mul_assoc,show V*Vᴴ = 1 from h.unit.2,Matrix.one_mul]
  rw [error,error,show (W*R)ᴴ*O*(W*R) = Rᴴ*(Vᴴ*O*V)*R by
    rw [← he,conjTranspose_mul]; simp only [Matrix.mul_assoc]]
  simp only [Matrix.mul_sub,Matrix.mul_assoc,hg]

theorem conjugate_site {O : Alg d} {x : S} (h : Gate F V W) (ho : Supported d {x} O) :
    Supported d {x} (Vᴴ*O*V) := by
  obtain ⟨y,hy⟩ := h.localAct
  by_cases e : x = y
  · subst y
    exact support_prod (support_prod (support_adj hy) ho) hy
  have hs : Supported d {x}ᶜ V := support_mono hy (by simpa using e)
  rw [Matrix.mul_assoc,(commute_outside ho hs).eq,← Matrix.mul_assoc,
    show Vᴴ*V = 1 from h.unit.1,Matrix.one_mul]
  exact ho

end Propagation
end Barrier

