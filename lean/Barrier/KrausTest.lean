import Barrier.StripSlope
noncomputable section
open Matrix MeasureTheory Filter Topology Set
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder ComplexConjugate
open TwoD TwoD.B
namespace Barrier.Production
open Schatten
set_option linter.unusedSectionVars false
variable {A B S : Type} [Fintype A] [Fintype B] [Fintype S]
  [DecidableEq A] [DecidableEq B] [DecidableEq S]
  {K H U : Op S} {β t u v T : ℝ} {P : Propagator S} {L : ℝ → SuperC S}

variable {ι : Type} [Fintype ι] {ρ V X W : Op S}

theorem cross_le (hρ : State ρ) {P Q : ι → Op S}
    (hp : ∑ i, (P i)ᴴ * P i = 1) (hq : ∑ i, (Q i)ᴴ * Q i = 1) :
    (trace (ρ * (∑ i, (P i)ᴴ * Q i))).re ≤ 1 := by
  let Z := ∑ i, (P i)ᴴ * Q i
  have ht : 0 ≤ 1 - Z - Zᴴ + 1 := by
    have he : ∑ i, (P i - Q i)ᴴ * (P i - Q i) = 1 - Z - Zᴴ + 1 := by
      simp only [Z,conjTranspose_sub,Matrix.sub_mul,Matrix.mul_sub,Finset.sum_sub_distrib,
        hp,hq,conjTranspose_sum,conjTranspose_mul,conjTranspose_conjTranspose]
      abel
    rw [← he]
    exact Finset.sum_nonneg fun _ _ => (posSemidef_conjTranspose_mul_self _).nonneg
  have he : (trace (ρ * Zᴴ)).re = (trace (ρ * Z)).re := by
    rw [trace_mul_comm,show Zᴴ * ρ = (ρ * Z)ᴴ by rw [conjTranspose_mul,hρ.1.isHermitian.eq],
      trace_conjTranspose]
    rfl
  have hb := trace_mul_pos hρ.1.nonneg ht
  rw [Matrix.mul_add,Matrix.mul_sub,Matrix.mul_sub,Matrix.mul_one,trace_add,trace_sub,
    trace_sub,hρ.2,Complex.add_re,Complex.sub_re,Complex.sub_re,Complex.one_re,he] at hb
  change (trace (ρ*Z)).re ≤ 1
  linarith

theorem kraus_le (hρ : State ρ) {D : ι → Op S} (hd : ∑ i, (D i)ᴴ * D i = 1)
    (hv : V ∈ unitary (Op S)) (hx : X ∈ unitary (Op S)) (hw : W ∈ unitary (Op S)) :
    (trace (ρ * (V * (∑ i, (D i)ᴴ * X * D i) * W))).re ≤ 1 := by
  let P i := D i * Vᴴ
  let Q i := X * D i * W
  have hp : ∑ i, (P i)ᴴ * P i = 1 := by
    rw [show (∑ i, (P i)ᴴ * P i) = V * (∑ i, (D i)ᴴ * D i) * Vᴴ by
      simp only [P,conjTranspose_mul,conjTranspose_conjTranspose,Matrix.mul_sum,
        Matrix.sum_mul,Matrix.mul_assoc],hd,Matrix.mul_one]
    exact hv.2
  have hq : ∑ i, (Q i)ᴴ * Q i = 1 := by
    rw [show (∑ i, (Q i)ᴴ * Q i) = Wᴴ * (∑ i, (D i)ᴴ * D i) * W by
      simp only [Q,conjTranspose_mul,Matrix.mul_sum,Matrix.sum_mul,Matrix.mul_assoc,
        ← Matrix.mul_assoc Xᴴ X,show Xᴴ * X = 1 from hx.1,Matrix.one_mul],hd,Matrix.mul_one]
    exact hw.1
  have he := cross_le hρ hp hq
  simpa only [P,Q,conjTranspose_mul,conjTranspose_conjTranspose,Matrix.mul_sum,
    Matrix.sum_mul,Matrix.mul_assoc] using he


end Barrier.Production

