import Barrier.SwapContract
import Barrier.ShortRatio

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

open TwoD.B
variable {d : Sites S} {P : Finset S}

theorem swap_norm (d : Sites S) (P : Finset S) : ‖siteSwap d P‖ = 1 := by
  have := config_ne d
  exact CStarRing.norm_of_mem_unitary (exchange_unitary d P)

theorem swap_round (hp : 1 < p) {H : Alg d} (hH : Supported d P H)
    (hn : sn p H = 1) (M : Alg d) :
    ∃ Z : Alg d, Supported d Pᶜ Z ∧
      sn p (M - H * Z) ≤ sn p (bracket (siteSwap d P) (M ⊗ₖ H)) := by
  have hpq := Real.HolderConjugate.conjExponent hp
  obtain ⟨W,hw,ht⟩ := trace_witness hpq H
  rw [hn,Complex.ofReal_one] at ht
  let U := siteSwap d P
  let X := M ⊗ₖ (1 : Alg d)
  let Z := contract (U * X * U) W
  refine ⟨Z,contract_exterior P M W,?_⟩
  have hs : U * (M ⊗ₖ H) * U = (H ⊗ₖ (1 : Alg d)) * (U * X * U) := by
    have he : M ⊗ₖ H = ((1 : Alg d) ⊗ₖ H) * X := by simp [X,← mul_kronecker_mul]
    rw [he,← Matrix.mul_assoc,show U * ((1 : Alg d) ⊗ₖ H) = _ from exchange_move hH]
    simp only [U,Matrix.mul_assoc]
  have he : M - H * Z = contract (U * bracket U (M ⊗ₖ H)) W := by
    rw [bracket,Matrix.mul_sub,← Matrix.mul_assoc,show U * U = 1 from exchange_sq d P,
      Matrix.one_mul,← Matrix.mul_assoc,hs,contract_sub,contract_product M ht,contract_left]
  rw [he]
  apply (contract_bound hpq _ W).trans
  apply (mul_le_of_le_one_right (nonneg _ _) (atom_le_one hpq.symm hw)).trans
  apply (sn_mul_left hp _ _).trans
  rw [show ‖U‖ = 1 from swap_norm d P,one_mul]

theorem support_prod {H Z : Alg d} (h : Supported d P H) (g : Supported d P Z) :
    Supported d P (H*Z) :=
  support_iff_miss.mpr fun x hx a b =>
    (support_iff_miss.mp h x hx a b).mul_left (support_iff_miss.mp g x hx a b)

theorem support_scalar {H : Alg d} (h : Supported d P H) (a : ℝ) :
    Supported d P (a • H) :=
  support_iff_miss.mpr fun x hx i j => (support_iff_miss.mp h x hx i j).smul_left _

theorem commute_outside {H Z : Alg d} (h : Supported d P H) (g : Supported d Pᶜ Z) :
    Commute H Z := by
  obtain ⟨A,rfl⟩ := h
  obtain ⟨B,rfl⟩ := g
  exact local_commute (embed_local P A) disjoint_compl_right B

theorem swap_split {H R T : Alg d} (h : Supported d P H) (g : Supported d Pᶜ R)
    (f : Supported d Pᶜ T) :
    Commute (siteSwap d P) ((H * R) ⊗ₖ (H * T)) := by
  let U := siteSwap d P
  have hu : U * (H ⊗ₖ (1 : Alg d)) = ((1 : Alg d) ⊗ₖ H) * U := by
    rw [← exchange_inside h, ← Matrix.mul_assoc,← Matrix.mul_assoc,
      show U * siteSwap d P = 1 from exchange_sq d P,Matrix.one_mul]
  have hc : Commute U (H ⊗ₖ H) := by
    have he : H ⊗ₖ H = (H ⊗ₖ (1 : Alg d)) * ((1 : Alg d) ⊗ₖ H) := by
      simp [← mul_kronecker_mul]
    show U * _ = _ * U
    conv_lhs => rw [he,← Matrix.mul_assoc,hu, Matrix.mul_assoc,
      show U * ((1 : Alg d) ⊗ₖ H) = _ from exchange_move h,← Matrix.mul_assoc,
      ← mul_kronecker_mul,Matrix.one_mul,Matrix.mul_one]
  have hd := hc.mul_right (exchange_away g disjoint_compl_right).1
  have he := hd.mul_right (exchange_away f disjoint_compl_right).2
  rwa [← mul_kronecker_mul,Matrix.mul_one,← mul_kronecker_mul,Matrix.mul_one] at he

end Schatten
end Barrier

