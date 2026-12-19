import Barrier.ChannelSpan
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

def feasible (d : Sites S) (P Q : Finset S) : Set (ChannelSpace d) :=
  convexHull ℝ (pieces d Q) ∩ {Φ | Φ 1 = 1} ∩
    {Φ | ∀ M, Supported d Pᶜ (Φ M)}

theorem hull_clm {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    {s : Set (V →L[ℝ] V)} (h : IsCompact s) : IsCompact (convexHull ℝ s) := compact_hull h

theorem feasible_compact (d : Sites S) (P Q : Finset S) : IsCompact (feasible d P Q) := by
  have hc : IsCompact (convexHull ℝ (pieces d Q)) := hull_clm (V := Alg d) (pieces_compact d Q)
  unfold feasible
  refine (hc.inter_right ?_).inter_right ?_
  · exact isClosed_eq (by fun_prop) continuous_const
  · rw [Set.ofPred_forall]
    apply isClosed_iInter
    intro M
    exact (closed_supported d Pᶜ).preimage (show Continuous (fun Φ : ChannelSpace d => Φ M) by fun_prop)

theorem feasible_convex (d : Sites S) (P Q : Finset S) : Convex ℝ (feasible d P Q) := by
  intro Φ hΦ Ψ hΨ a b ha hb he
  refine ⟨⟨convex_convexHull _ _ hΦ.1.1 hΨ.1.1 ha hb he,?_⟩,fun M => ?_⟩
  · change a • Φ 1 + b • Ψ 1 = 1
    rw [show Φ 1 = 1 from hΦ.1.2,show Ψ 1 = 1 from hΨ.1.2,← add_smul,he,one_smul]
  exact support_add (support_scalar (hΦ.2 M) a) (support_scalar (hΨ.2 M) b)

theorem of_channel (hk : Discards P Q K) : adjoint K ∈ feasible d P Q := by
  refine ⟨⟨adjoint_mem hk,?_⟩,fun M => ?_⟩
  · exact (adjoint_apply K 1).trans hk.unital
  rw [adjoint_apply]
  exact hk.avoids _

theorem to_channel (hΦ : Φ ∈ feasible d P Q) :
    ∃ (I : Type) (_ : Fintype I) (K : I → Alg d), Discards P Q K ∧ adjoint K = Φ := by
  obtain ⟨I,hI,K,hk,rfl⟩ := span_adjoint hΦ.1.1
  refine ⟨I,hI,K,⟨(adjoint_apply K 1).symm.trans hΦ.1.2,hk,fun M => ?_⟩,rfl⟩
  rw [← adjoint_apply]
  exact hΦ.2 M

theorem feasible_mono (d : Sites S) (hr : P ⊆ R) (Q : Finset S) :
    feasible d R Q ⊆ feasible d P Q :=
  fun _ h => ⟨h.1,fun M => support_mono (h.2 M) (compl_le_compl hr)⟩

theorem eraser_mem (hk : Erase Q K) (hr : P ⊆ Q) : adjoint K ∈ feasible d P Q := by
  apply of_channel
  have he (X : Alg d) : Block.dual K X = averageOut Q X := hk.action X
  refine ⟨by rw [he,avg_one],hk.sites,fun M => ?_⟩
  rw [he]
  exact support_mono (avg_support _ _) (compl_le_compl hr)

end Barrier.Nested


