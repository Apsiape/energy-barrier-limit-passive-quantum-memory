import Barrier.RemoteKraus
noncomputable section
open Matrix Filter Topology
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
open TwoD TwoD.B
namespace Barrier.Uniform
open Assembly
set_option linter.unusedSectionVars false
variable {A B E F Y Z I : Type} [Fintype A] [Fintype B] [Fintype E] [Fintype F]
  [Fintype Y] [Fintype Z] [Fintype I] [DecidableEq A] [DecidableEq B] [DecidableEq E]
  [DecidableEq F] [DecidableEq Y] [DecidableEq Z] [DecidableEq I]



variable {C D S : Type} [Fintype C] [Fintype D] [Fintype S] [DecidableEq C] [DecidableEq D] [DecidableEq S]

theorem lifted_pure (a₀ : A) {T : Matrix S ((A × I) ⊕ S) ℂ} (ht : T * Tᴴ = 1)
    {V : Matrix B S ℂ} {W : Matrix B (A × I) ℂ} (he : V * T = fromCols W 0) :
    liftLeft (Example.packChannel (pad a₀ T) (pad_sum a₀ ht)) (swap (doubled V)) =
      swap (leftTwo (doubled W)) := by
  ext ⟨a,b⟩ ⟨x,y⟩
  change (Example.packChannel _ _).act (block (doubled V) b y) a x =
    ∑ i, W b (a,i) * star (W y (x,i))
  rw [Example.pack_act,Matrix.sum_apply]
  have hf (i) : (pad a₀ T i * block (doubled V) b y * (pad a₀ T i)ᴴ) a x =
      (∑ s, pad a₀ T i a s * V b s) * star (∑ t, pad a₀ T i x t * V y t) := by
    change (pad a₀ T i * vecMulVec (V b) (star (V y)) * (pad a₀ T i)ᴴ) a x = _
    rw [mul_vecMulVec,vecMulVec_mul,← star_mulVec]
    rfl
  simp_rw [hf,pad_mul a₀ he]
  simp [Fintype.sum_sum_type]

theorem from_marginal {ρ : Op (A × B)} (h : State ρ)
    {V : Matrix B S ℂ} (hv : V * Vᴴ = dropL ρ) :
    ∃ F : Channel S A, liftLeft F (swap (doubled V)) = ρ := by
  obtain ⟨a₀⟩ := h.left.inhabited
  obtain ⟨ψ,hp,hψ⟩ := h.swapped.purifier
  obtain ⟨v,rfl⟩ := hp.2
  let W : Matrix B (A × (B × A)) ℂ := Matrix.of fun b i => v ((b,i.1),i.2)
  have hw : leftTwo (doubled W) = swap ρ := hψ
  have hg : V * Vᴴ = W * Wᴴ := by
    rw [hv,← doubled_live]
    have he : dropR (leftTwo (doubled W)) = dropR (doubled W) := by
      ext i j
      simp [dropR,leftTwo,Fintype.sum_prod_type]
    rw [← he,hw]
    rfl
  obtain ⟨T,ht,he⟩ := gram_coisometry hg
  refine ⟨Example.packChannel _ (pad_sum a₀ ht),?_⟩
  rw [lifted_pure a₀ ht he,hw]
  rfl

end Barrier.Uniform

