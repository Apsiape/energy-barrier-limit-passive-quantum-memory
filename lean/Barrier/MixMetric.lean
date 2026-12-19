import Barrier.WitnessBasis
import Barrier.Chi
import Barrier.MixChannel

noncomputable section
open Matrix TwoD Set
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace Barrier
set_option linter.unusedSectionVars false
variable {A B S : Type} [Fintype A] [Fintype B] [Fintype S]
  [DecidableEq A] [DecidableEq B] [DecidableEq S]

open Filter Topology SquareTrace
variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

variable {C D E F : Type} [Fintype C] [Fintype D] [Fintype E] [Fintype F]
  [DecidableEq C] [DecidableEq D] [DecidableEq E] [DecidableEq F]

theorem perm_channel (p : I → ℝ) (e : I → C ≃ A) (hp : ∀ i, 0 ≤ p i) (hs : ∑ i, p i = 1) :
    ∃ K : Channel A C, ∀ X, K.act X = ∑ i, p i • X.submatrix (e i) (e i) := by
  let L (i : I) := Real.sqrt (p i) • (1 : Op A).submatrix (e i) id
  have hi : ∑ i, (L i)ᴴ * L i = 1 := by
    simp only [L,conjTranspose_smul,star_trivial,conjTranspose_submatrix,conjTranspose_one,
      Matrix.smul_mul,Matrix.mul_smul,smul_smul,Real.mul_self_sqrt (hp _),
      submatrix_mul_equiv,one_mul,submatrix_id_id,← Finset.sum_smul,hs,one_smul]
  refine ⟨Example.packChannel L hi,fun X => ?_⟩
  rw [Example.pack_act]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [L,conjTranspose_smul,star_trivial,Matrix.smul_mul,Matrix.mul_smul,
    smul_smul,Real.mul_self_sqrt (hp _)]
  have h := Example.changeBasis_act (e i).symm X
  unfold Channel.act Example.changeBasis at h
  rw [Fin.sum_univ_one] at h
  exact congrArg (fun z => p i • z) h

theorem LocalMix.channel {ρ : Op (A × B)} {σ : Op (C × D)} (hm : LocalMix ρ σ) :
    ∃ K : Channel (A × B) (C × D), K.act ρ = σ ∧ ∀ X, LocalMix X (K.act X) := by
  classical
  obtain ⟨I,fi,p,a,b,hp,hs,he⟩ := hm
  obtain ⟨K,hK⟩ := perm_channel p (fun i => Equiv.prodCongr (a i) (b i)) hp hs
  exact ⟨K,(hK ρ).trans he,fun X => ⟨I,fi,p,a,b,hp,hs,(hK X).symm⟩⟩

theorem LocalMix.state {ρ : Op (A × B)} {σ : Op (C × D)} (hm : LocalMix ρ σ)
    (h : State ρ) : State σ := by
  obtain ⟨K,rfl,_⟩ := hm.channel
  exact h.act K

theorem LocalMix.lift {ρ τ : Op (A × B)} {σ : Op (C × D)} (hm : LocalMix ρ σ)
    (h : State ρ) (g : State τ) :
    ∃ Y, LocalMix τ Y ∧ purified σ Y ≤ purified ρ τ := by
  obtain ⟨K,rfl,hK⟩ := hm.channel
  exact ⟨K.act τ,hK τ,purified_channel h g K⟩

theorem purified_tensor {ρ σ : Op A} {τ : Op B} (h : State ρ) (g : State σ)
    (k : State τ) : purified (τ ⊗ₖ ρ) (τ ⊗ₖ σ) ≤ purified ρ σ := by
  obtain ⟨L,R,hl,hr,he⟩ := optimal_overlap h g
  let X := CFC.sqrt τ
  have hx : X * Xᴴ = τ := by
    unfold X
    rw [sqrt_adj,CFC.sqrt_mul_sqrt_self _ k.1.nonneg]
  have hh : overlap (X ⊗ₖ L) (X ⊗ₖ R) = fidelity ρ σ := by
    rw [overlap,conjTranspose_kronecker,← mul_kronecker_mul,trace_kronecker,
      trace_mul_comm Xᴴ,hx,k.2,one_mul]
    exact he
  have hf : fidelity ρ σ ≤ fidelity (τ ⊗ₖ ρ) (τ ⊗ₖ σ) := by
    rw [← hh]
    apply overlap_le (k.tensor h) (k.tensor g)
    · rw [conjTranspose_kronecker,← mul_kronecker_mul,hx,hl]
    · rw [conjTranspose_kronecker,← mul_kronecker_mul,hx,hr]
  exact Real.sqrt_le_sqrt (sub_le_sub_left (pow_le_pow_left₀ (fidelity_bounds h g).1 hf 2) _)

theorem purified_paired {ρ σ : Op (A × B)} {τ : Op (C × D)} (h : State ρ) (g : State σ)
    (k : State τ) : purified (paired τ ρ) (paired τ σ) ≤ purified ρ σ := by
  have ha := purified_channel (k.tensor h) (k.tensor g)
    (Example.changeBasis (Equiv.prodProdProdComm C A D B).symm)
  rw [Example.changeBasis_act,Example.changeBasis_act] at ha
  exact ha.trans (purified_tensor h g k)

end Barrier


