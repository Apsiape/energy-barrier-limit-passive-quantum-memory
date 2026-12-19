import Barrier.Atomic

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


theorem trace_atom (hpq : p.HolderConjugate q) (X : Op A) (hy : Atom q Y) :
    ‖trace (X * Y)‖ ≤ sn p X := by
  obtain ⟨Z,hz,hX⟩ := normalize hpq.pos X
  conv_lhs => rw [hX,Matrix.smul_mul,trace_smul,norm_smul,Real.norm_of_nonneg (nonneg p X)]
  exact mul_le_of_le_one_right (nonneg _ _) (atom_trace hpq hz hy)

theorem trace_witness (hpq : p.HolderConjugate q) (X : Op A) :
    ∃ Y, Atom q Y ∧ trace (X * Y) = (sn p X : ℂ) := by
  obtain ⟨a,ha,hs,he⟩ := scalar_witness hpq X
  obtain ⟨U,V,hu,hv,_,hh⟩ := factors X
  refine ⟨_,⟨Vᴴ,Uᴴ,a,by rwa [Matrix.l2_opNorm_conjTranspose],
    by rwa [Matrix.l2_opNorm_conjTranspose],ha,hs,rfl⟩,?_⟩
  rw [← Matrix.mul_assoc,trace_mul_comm _ Uᴴ,← Matrix.mul_assoc,← Matrix.mul_assoc,
    hh,← he]
  simp [trace,realDiag]

theorem trace_holder (hpq : p.HolderConjugate q) (X Y : Op A) :
    ‖trace (X*Y)‖ ≤ sn p X * sn q Y := by
  obtain ⟨Z,hz,hY⟩ := normalize hpq.symm.pos Y
  conv_lhs => rw [hY,Matrix.mul_smul,trace_smul,norm_smul,Real.norm_of_nonneg (nonneg q Y)]
  rw [mul_comm (sn p X)]
  exact mul_le_mul_of_nonneg_left (trace_atom hpq X hz) (nonneg _ _)

theorem norm_witness (hpq : p.HolderConjugate q) (X : Op A) :
    ∃ Y, Atom q Y ∧ ‖trace (X * Y)‖ = sn p X := by
  obtain ⟨Y,hy,he⟩ := trace_witness hpq X
  exact ⟨Y,hy,by rw [he,Complex.norm_real,Real.norm_of_nonneg (nonneg p X)]⟩

theorem atom_le_one (hpq : p.HolderConjugate q) (hx : Atom p X) : sn p X ≤ 1 := by
  obtain ⟨Y,hy,he⟩ := norm_witness hpq X
  exact he.ge.trans (atom_trace hpq hx hy)

end Schatten
end Barrier

