import Barrier.MomentSegment
noncomputable section
open Matrix TwoD TwoD.B Set MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace Barrier.Nested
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
variable {Φ Ψ : ChannelSpace d}

/-- Minimizing cost maximizes the reciprocal functional b. -/
structure Optimal (P Q : Finset S) (H W : Alg d) (k : ℕ) (Φ : ChannelSpace d) : Prop where
  feasible : Φ ∈ Nested.feasible d P Q
  minimal : ∀ Ψ ∈ Nested.feasible d P Q, cost H (Φ W) k ≤ cost H (Ψ W) k

theorem optimum (hp : P ⊆ Q) (H : Alg d) (hw : W.PosDef) (hk : 1 < k) :
    ∃ Φ, Optimal P Q H W k Φ := by
  obtain ⟨I,hI,K,hk'⟩ := eraser d Q
  have hne : (feasible d P Q).Nonempty := ⟨_,eraser_mem hk' hp⟩
  obtain ⟨Φ,hΦ,he⟩ := (feasible_compact d P Q).exists_isMinOn hne
    (cost_cont (m := k) H hw (by exact_mod_cast hk) P Q)
  exact ⟨Φ,hΦ,fun _ h => he h⟩

theorem Optimal.pd (ho : Optimal P Q H W k Φ) (hw : W.PosDef) : (Φ W).PosDef :=
  feasible_pd ho.feasible hw

theorem Optimal.monotone (ho : Optimal P Q H W k Φ) (ho' : Optimal R Q H W k Ψ)
    (hr : P ⊆ R) : cost H (Φ W) k ≤ cost H (Ψ W) k :=
  ho.minimal Ψ (feasible_mono _ hr _ ho'.feasible)

theorem test_mix (H W : Alg d) (Φ Ψ : ChannelSpace d) (s t : ℝ) :
    test H (((1-t) • Φ + t • Ψ) W) s =
    test H (Φ W) s + t • (test H (Ψ W) s - test H (Φ W) s) := by
  change test H ((1-t) • Φ W + t • Ψ W) s = _
  simp only [test,Matrix.mul_add,Matrix.add_mul,Matrix.mul_smul,Matrix.smul_mul]
  rw [sub_smul,one_smul,smul_sub]
  abel

theorem first_variation (ho : Optimal P Q H W k Φ) (hw : W.PosDef) (hk : 0 < k)
    (hΨ : Ψ ∈ feasible d P Q) :
    let s := 1/(2*(k:ℝ))
    let X := test H (Φ W) s
    let Y := test H (Ψ W) s
    (trace (X⁻¹^(k+1)*Y)).re ≤ (trace (X⁻¹^(k+1)*X)).re := by
  intro s X Y
  let f (t : ℝ) := X + t • (Y-X)
  have hz : f 0 = X := by simp [f]
  have hf : HasDerivAt f (Y-X) 0 := by
    simpa only [one_smul] using ((hasDerivAt_id' (0:ℝ)).smul_const (Y-X)).const_add X
  have hx := test_pd (ho.pd hw) H s
  have hu : IsUnit (f 0) := hz.symm ▸ hx.isUnit
  have ht := moment_deriv hf hu hk
  rw [hz] at ht
  have hn := deriv_nonneg ht (by
    intro t ht
    let Γ := (1-t) • Φ + t • Ψ
    have hg : Γ ∈ feasible d P Q :=
      feasible_convex d P Q ho.feasible hΨ (sub_nonneg.mpr ht.2) ht.1 (by ring)
    have he : f t = test H (Γ W) s := (test_mix H W Φ Ψ s t).symm
    rw [hz,he,trace_k hx.inv.posSemidef hk,
      trace_k (test_pd (feasible_pd hg hw) H s).inv.posSemidef hk]
    exact pow_le_pow_left₀ (Schatten.nonneg _ _) (ho.minimal Γ hg) k)
  rw [Matrix.mul_sub,trace_sub,Complex.sub_re,neg_mul,neg_nonneg] at hn
  exact sub_nonpos.mp (nonpos_of_mul_nonpos_right hn (by positivity))

end Barrier.Nested


