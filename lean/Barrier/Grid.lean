import Barrier.Orthogonal

noncomputable section
open Matrix TwoD Set
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace Barrier
set_option linter.unusedSectionVars false
variable {A B S : Type} [Fintype A] [Fintype B] [Fintype S]
  [DecidableEq A] [DecidableEq B] [DecidableEq S]

open Filter Topology SquareTrace
variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

variable {m n : ℕ} {τ : Op (Registers A B m)} {η : Op (A × B)}

variable {r : ℕ}

theorem fill_layout (g : Fin m ↪ Fin (m+n)) :
    ∃ e : Layout m n, ∀ i, e (.inl i) = g i := by
  let s := Set.range g
  let a : Fin m ≃ s := g.toEquivRange
  let b := Equiv.Set.sumCompl s
  have hc : Fintype.card (Fin n) = Fintype.card (sᶜ : Set (Fin (m+n))) := by
    have h := Fintype.card_congr b
    rw [Fintype.card_sum,← Fintype.card_congr a,Fintype.card_fin,Fintype.card_fin] at h
    rw [Fintype.card_fin]
    omega
  exact ⟨(Equiv.sumCongr a (Fintype.equivOfCardEq hc)).trans b,fun _ => rfl⟩

theorem grid_layouts (h : m*r ≤ m+n) :
    ∃ e : (Fin m → Fin r) → Layout m n,
      ∀ u v j k, e u (.inl j) = e v (.inl k) → j = k ∧ u j = v k := by
  let a : Fin m × Fin r ↪ Fin (m+n) :=
    finProdFinEquiv.toEmbedding.trans (Fin.castLEEmb h)
  let g (u : Fin m → Fin r) : Fin m ↪ Fin (m+n) :=
    ⟨fun i => a (i,u i),fun i j hij => congrArg Prod.fst (a.injective hij)⟩
  choose e he using fun u => fill_layout (g u)
  refine ⟨e,fun u v j k h' => ?_⟩
  rw [he,he] at h'
  exact Prod.mk.inj (a.injective (show a (j,u j) = a (k,v k) from h'))

end Barrier


