import Barrier.SecantNormalize
noncomputable section
open Matrix TwoD TwoD.B Set MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace Barrier.Nested
open Multi
open SquareTrace Schatten
set_option linter.unusedSectionVars false
variable {A B D : Type} [Fintype A] [Fintype B] [Fintype D]
  [DecidableEq A] [DecidableEq B] [DecidableEq D]
variable {ρ σ τ X Y L U V : Op A} {a b c u v s t p q r : ℝ}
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

theorem entropy_log (h : State ρ) (he : ‖QIT.mlog σ - QIT.mlog τ‖ ≤ b) :
    QIT.relEnt ρ τ ≤ QIT.relEnt ρ σ + b := by
  have ht := (Complex.re_le_norm _).trans ((h.trace_test _).trans he)
  simp only [QIT.relEnt,Matrix.mul_sub,trace_sub,Complex.sub_re] at ht ⊢
  linarith only [ht]

theorem normalized_comparison (hη : State η) (hξ : State ξ) (hp : ξ.PosDef)
    (ht : L.IsHermitian) (hs : Supported d Pᶜ (L-H)) (hn : ‖QIT.mlog ξ - L‖ ≤ b) :
    ∃ γ : Alg d, State γ ∧ γ.PosDef ∧ Supported d Pᶜ (QIT.mlog γ - H) ∧
    ‖QIT.mlog γ‖ ≤ ‖QIT.mlog ξ‖ + 2*b ∧
    QIT.relEnt η γ ≤ QIT.relEnt η ξ + 2*b := by
  obtain ⟨γ,a,hγ,hγ',he,hc⟩ := normalize_log hξ hp ht hn
  refine ⟨γ,hγ,hγ',?_,?_,entropy_log hη hc⟩
  · rw [he,add_sub_assoc]
    exact support_add (support_scalar (support_iff_miss.mpr fun _ _ _ _ => Commute.one_left _) _) hs
  · rw [norm_sub_rev] at hc
    exact (norm_le_norm_sub_add (QIT.mlog γ) (QIT.mlog ξ)).trans
      ((add_le_add_left hc _).trans_eq (add_comm _ _))

theorem pair_comparison (ho : Optimal P Q H W k Φ) (ho' : Optimal R Q H W k Ψ)
    (hw : W.PosDef) (hk : 1 < k) (hr : P ⊆ R)
    {F : Finset S} (hb : M.PosDef) (hσ : State (M^k)) (ha : 0 < a)
    (hbase : base H (Ψ W) k ≤ a • M) (ht : L.IsHermitian) (hs : Supported d Fᶜ (L-H))
    (hn : ‖QIT.mlog (M^k) - L‖ ≤ b) (he : k * Real.log a + 2*b ≤ 1) :
    ∃ γ : Alg d, State γ ∧ γ.PosDef ∧ Supported d Fᶜ (QIT.mlog γ - H) ∧
    ‖QIT.mlog γ‖ ≤ k*‖QIT.mlog M‖ + 2*b ∧
    QIT.relEnt (density H (Φ W) k) γ ≤ k * Real.log (cost H (Ψ W) k / cost H (Φ W) k) + 1 := by
  have hη := density_state (ho.pd hw) H hk
  have hσ' : (M^k).PosDef := (show IsStrictlyPositive (M^k) from
    ⟨hσ.1.nonneg,hb.isUnit.pow k⟩).posDef
  obtain ⟨γ,hγ,hγ',h₁,h₂,h₃⟩ := normalized_comparison hη hσ hσ' ht hs hn
  rw [log_nat hb,norm_smul,Real.norm_of_nonneg (Nat.cast_nonneg _)] at h₂
  refine ⟨γ,hγ,hγ',h₁,h₂,h₃.trans ?_⟩
  have hu := entropy_order hη (base_pd (ho'.pd hw) H (by omega)) hb k ha hbase
  apply (add_le_add_left hu _).trans
  rw [add_assoc]
  exact add_le_add (raw_entropy ho ho' hw hk hr) he

end Barrier.Nested


