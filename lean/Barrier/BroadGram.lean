import Barrier.IdleOrder
noncomputable section
open Matrix TwoD TwoD.B Set MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace Barrier.Broad
open Idle
open Multi
open SquareTrace Schatten
set_option linter.unusedSectionVars false
variable {A B D : Type} [Fintype A] [Fintype B] [Fintype D]
  [DecidableEq A] [DecidableEq B] [DecidableEq D]
variable {ρ σ τ X Y T U V : Op A} {a b c u v s t p q r : ℝ}
variable {f g : ℝ → Op A}

open Block Propagation
variable {S : Type} [Fintype S] [DecidableEq S] {d : Sites S}
variable {H η ξ : Alg d} {B₀ : Block.Circuit d} {m : ℝ} {k : ℕ}

open Thermal Thermal.Visible
open scoped ComplexConjugate
variable {I : Type} [Fintype I] {P Q R : Finset S} {z : ℂ}
variable {J K : I → Alg d} {W G L M N : Alg d}

open Example
variable {Z : Alg d} {F : Finset S}

theorem gram_size (hk : 0 < k) (X : Op A) :
    sn k (Xᴴ * X) = sn (2*k) X ^ 2 := by
  apply (Real.rpow_left_inj (Schatten.nonneg _ _) (sq_nonneg _) (by positivity : (k:ℝ) ≠ 0)).mp
  rw [Real.rpow_natCast,← Nested.trace_k (posSemidef_conjTranspose_mul_self _) hk,
    gram_even hk,← Real.rpow_natCast_mul (Schatten.nonneg _ _)]
  norm_num

def localGram (F : Finset S) (M : Alg d) (k : ℕ) :=
  positivePower (averageOut Fᶜ ((Mᴴ*M)^k)) (1/k)

theorem root_gram (hk : 0 < k) (M : Op A) :
    positivePower ((Mᴴ*M)^k) (1/k) = Mᴴ*M := by
  have hh := posSemidef_conjTranspose_mul_self M
  rw [← pp_nat hh,pp_mul hh (by positivity) (by positivity),one_div,mul_inv_cancel₀
    (by positivity : (k:ℝ) ≠ 0),pp_one hh]

theorem local_psd (F : Finset S) (M : Alg d) (k : ℕ) : (localGram F M k).PosSemidef :=
  pp_nonneg (avg_psd Fᶜ ((posSemidef_conjTranspose_mul_self _).pow _)) (by positivity)

theorem local_supp (F : Finset S) (M : Alg d) (k : ℕ) : Supported d F (localGram F M k) := by
  have hh := avg_support Fᶜ ((Mᴴ*M)^k)
  rw [compl_compl] at hh
  exact support_iff_miss.mpr fun x hx a b =>
    (support_iff_miss.mp hh x hx a b).cfc_real (fun u : ℝ => u^(1/(k:ℝ)))

theorem local_size (hk : 0 < k) (F : Finset S) (M : Alg d) :
    sn k (localGram F M k) = sn (2*k) M ^ 2 := by
  have hp : 0 < (k:ℝ) := by positivity
  have hh := (posSemidef_conjTranspose_mul_self M).pow k
  apply (Real.rpow_left_inj (Schatten.nonneg _ _) (sq_nonneg _) hp.ne').mp
  rw [sn_trace_pos hp (local_psd _ _ _),localGram,pp_mul (avg_psd _ hh) (by positivity) hp.le,
    one_div,inv_mul_cancel₀ hp.ne',pp_one (avg_psd _ hh),avg_trace,
    Nested.trace_k (posSemidef_conjTranspose_mul_self _) hk,gram_size hk,Real.rpow_natCast]

theorem local_bound (hk : 1 < (k:ℝ)) (hJ : ∀ i, Supported d F (J i)) (M : Alg d) :
    sn k (Block.dual J (Mᴴ*M)) ≤ sn k (Block.dual J (localGram F M k)) := by
  have hs : ∀ i, Supported d Fᶜᶜ (J i) := by simpa only [compl_compl] using hJ
  have hu := partial_system ((posSemidef_conjTranspose_mul_self M).pow k) hk hs
  rwa [root_gram (by exact_mod_cast (zero_lt_one.trans hk))] at hu

end Barrier.Broad


