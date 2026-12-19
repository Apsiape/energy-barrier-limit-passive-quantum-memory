import Barrier.Decode

noncomputable section
open Matrix TwoD
open scoped Classical ComplexOrder MatrixOrder Kronecker
namespace Barrier
set_option linter.unusedSectionVars false
variable {A B E : Type} [Fintype A] [Fintype B] [Fintype E]
    [DecidableEq A] [DecidableEq B] [DecidableEq E]

/-- Positive trace-preserving linear maps need only preserve normalized
states and unnormalized mixtures for the common-upper-bound argument. -/
theorem variation_map (F : Op A → Op B) (hs : ∀ X, State X → State (F X))
    (hf : ∀ X Y (t : ℝ), F (X + t • Y) = F X + t • F Y)
    {ρ σ : Op A} (h : State ρ) (g : State σ) :
    variation (F ρ) (F σ) ≤ variation ρ σ := by
  obtain ⟨G,hg,hg',hs',hr⟩ := common_upper h g
  obtain ⟨τ,hτ,ht⟩ := normalize_or (sub_nonneg.mpr hg).posSemidef h hr
  obtain ⟨υ,hυ,hu⟩ := normalize_or (sub_nonneg.mpr hg').posSemidef g hs'
  let t := variation ρ σ
  have hv := variation_nonneg h g
  have he : F ρ + t • F τ = F σ + t • F υ := by
    rw [← hf,← hf,ht,hu,add_sub_cancel,add_sub_cancel]
  let W := F ρ - t • F υ
  have hh : F σ - W = t • F τ := by
    unfold W
    rw [show F σ - (F ρ - t • F υ) = F σ + t • F υ - F ρ by abel,
      ← he, add_sub_cancel_left]
  have h₁ : (F ρ - W).PosSemidef := by
    rw [show F ρ - W = t • F υ by unfold W; abel]
    exact (smul_nonneg hv (hs _ hυ).1.nonneg).posSemidef
  have h₂ : (F σ - W).PosSemidef := by
    rw [hh]
    exact (smul_nonneg hv (hs _ hτ).1.nonneg).posSemidef
  refine (variation_common (hs _ h) (hs _ g) h₁ h₂).trans_eq ?_
  unfold W
  rw [trace_sub,trace_smul,(hs _ h).2,(hs _ hυ).2, Complex.real_smul,mul_one,
    Complex.sub_re,Complex.one_re,Complex.ofReal_re,sub_sub_cancel]

def regroup (ψ : Op ((A × B) × E)) : Op (A × B × E) :=
  ψ.submatrix (Equiv.prodAssoc A B E).symm (Equiv.prodAssoc A B E).symm

def readLeft (P : POVM E) (ψ : Op ((A × B) × E)) : Op (A × Fin P.count) :=
  leftTwo (observe P (regroup ψ))

theorem State.readLeft_state {ψ : Op ((A × B) × E)} (h : State ψ) (P : POVM E) :
    State (readLeft P ψ) :=
  ((h.relabel (Equiv.prodAssoc A B E).symm).observed P).pair

theorem readLeft_blocks (P : POVM E) (ψ : Op ((A × B) × E)) :
    readLeft P ψ = blockDiagonal fun i => dropR (steer ψ (P.effect i)) := by
  ext ⟨a,i⟩ ⟨a',j⟩ : 1
  by_cases he : i = j <;> simp [readLeft,leftTwo,observe,regroup,dropR,steer,blockDiagonal_apply,he]

theorem readLeft_mix (P : POVM E) (X Y : Op ((A × B) × E)) (t : ℝ) :
    readLeft P (X+t • Y) = readLeft P X + t • readLeft P Y := by
  rw [readLeft_blocks,readLeft_blocks,readLeft_blocks]
  ext ⟨a,i⟩ ⟨a',j⟩ : 1
  by_cases he : i = j <;>
    simp [blockDiagonal_apply,he,dropR,steer,mul_add,Finset.sum_add_distrib,
      Finset.smul_sum,mul_left_comm]

theorem steer_sum (ψ : Op (A × E)) (P : POVM E) :
    ∑ i, steer ψ (P.effect i) = dropR ψ := by
  ext a b : 1
  have he (i) : steer ψ (P.effect i) a b = trace (P.effect i * block ψ a b) := by
    simp [steer,trace,Matrix.mul_apply,block]
  rw [Matrix.sum_apply]
  simp_rw [he]
  rw [← trace_sum,← Matrix.sum_mul,P.complete,Matrix.one_mul]
  rfl

theorem steer_psd {ψ : Op ((A × B) × E)} (h : State ψ) (P : POVM E) (i : Fin P.count) :
    (steer ψ (P.effect i)).PosSemidef :=
  branch_psd (h.relabel (Equiv.prodAssoc A B E).symm) P i

def readCost (P : POVM E) (ψ : Op ((A × B) × E)) :=
  H (readLeft P ψ) - H (dropL (readLeft P ψ))

theorem readCost_sum {ψ : Op ((A × B) × E)} (h : State ψ) (P : POVM E) :
    readCost P ψ = ∑ i, (H (dropR (steer ψ (P.effect i))) -
      Real.negMulLog (trace (steer ψ (P.effect i))).re) := by
  let F (i : Fin P.count) := steer ψ (P.effect i)
  have he : dropL (readLeft P ψ) = diagonal (fun i => trace (F i)) := by
    rw [readLeft_blocks]
    ext i j : 1
    by_cases hij : i = j <;>
      simp [dropL,blockDiagonal_apply,hij,F,trace,dropR,Fintype.sum_prod_type]
  have hs := h.readLeft_state P
  have ht := hs.right
  rw [he] at ht
  rw [readLeft_blocks] at hs
  rw [readCost,he,readLeft_blocks,H_blocks _ hs,H_diagonal ht,Finset.sum_sub_distrib]

end Barrier
