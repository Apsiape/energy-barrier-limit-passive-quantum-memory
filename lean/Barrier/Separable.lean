import Barrier.RecoverMetric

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


def productStates (A B : Type) [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B] :=
  (fun p : Op A × Op B => p.1 ⊗ₖ p.2) '' ({ρ | State ρ} ×ˢ {σ | State σ})

/-- Separable states, i.e. finite convex mixtures of product densities. -/
def separableStates (A B : Type) [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B] :=
  convexHull ℝ (productStates A B)

theorem compact_separable : IsCompact (separableStates A B) := by
  have hc : Continuous (fun p : Op A × Op B => p.1 ⊗ₖ p.2) := by
    apply continuous_matrix
    intro i j
    simp only [kroneckerMap_apply]
    fun_prop
  exact compact_hull ((compact_states.prod compact_states).image hc)

theorem sep_state {ρ : Op (A × B)} (h : ρ ∈ separableStates A B) : State ρ := by
  obtain ⟨I,_,p,X,hp,hs,hx,rfl⟩ := mem_convexHull_iff_exists_fintype.mp h
  have hh (i) : State (X i) := by
    obtain ⟨⟨a,b⟩,⟨ha,hb⟩,he⟩ := hx i
    rw [← he]
    exact State.tensor ha hb
  refine ⟨posSemidef_sum _ (fun i _ => (hh i).1.smul (hp i)),?_⟩
  simp only [trace_sum,trace_smul,(hh _).2,Complex.real_smul,mul_one,← Complex.ofReal_sum,hs,
    Complex.ofReal_one]

theorem product_sep {ρ : Op A} {σ : Op B} (h : State ρ) (g : State σ) :
    ρ ⊗ₖ σ ∈ separableStates A B :=
  subset_convexHull ℝ _ ⟨(ρ,σ),⟨h,g⟩,rfl⟩

theorem purified_continuous {ρ : Op A} (h : State ρ) :
    ContinuousOn (purified ρ) {σ | State σ} := by
  intro σ hσ
  have g : State σ := hσ
  apply tendsto_iff_dist_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_
    (purified_tendsto (f := id) (l := 𝓝[{τ | State τ}] σ) g nhdsWithin_le_nhds self_mem_nhdsWithin)
  · filter_upwards [self_mem_nhdsWithin] with τ ht
    have k : State τ := ht
    rw [Real.dist_eq,abs_le,id_eq]
    have hu := purified_triangle h k g
    rw [purified_symm τ σ] at hu
    constructor <;> linarith [purified_triangle h g k]


def fOne (ρ : Op (A × B)) :=
  sInf ((fun σ => purified ρ σ ^ 2) '' separableStates A B)

theorem fOne_minimum {ρ : Op (A × B)} (h : State ρ) :
    ∃ σ ∈ separableStates A B, fOne ρ = purified ρ σ ^ 2 ∧
      ∀ τ ∈ separableStates A B, fOne ρ ≤ purified ρ τ ^ 2 := by
  have hc : ContinuousOn (fun σ => purified ρ σ ^ 2) (separableStates A B) :=
    ((purified_continuous h).pow 2).mono fun _ ht => sep_state ht
  obtain ⟨σ,hσ,hm⟩ := compact_separable.exists_isMinOn
    ⟨_,product_sep h.left h.right⟩ hc
  have he : fOne ρ = purified ρ σ ^ 2 := (IsLeast.csInf_eq
    (show IsLeast ((fun τ => purified ρ τ ^ 2) '' separableStates A B) (purified ρ σ ^ 2) from
      ⟨⟨σ,hσ,rfl⟩,by rintro _ ⟨τ,ht,rfl⟩; exact hm ht⟩))
  exact ⟨σ,hσ,he,fun _ ht => he.le.trans (hm ht)⟩

theorem fOne_bounds {ρ : Op (A × B)} (h : State ρ) : 0 ≤ fOne ρ ∧ fOne ρ ≤ 1 := by
  obtain ⟨σ,hs,he,_⟩ := fOne_minimum h
  rw [he]
  exact ⟨sq_nonneg _,(purified_sq h (sep_state hs)).le.trans (sub_le_self _ (sq_nonneg _))⟩

end Barrier

