import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.Analysis.Normed.Module.FiniteDimension

noncomputable section
namespace Barrier
open Set

/-- A compact parameter space for all convex combinations of length n. -/
def combo (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] (n : ℕ)
    (p : (Fin n → ℝ) × (Fin n → V)) := ∑ i, p.1 i • p.2 i

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

theorem compact_hull {s : Set V} (hs : IsCompact s) : IsCompact (convexHull ℝ s) := by
  classical
  let U (n : ℕ) := (stdSimplex ℝ (Fin n)) ×ˢ (Set.univ.pi (fun _ : Fin n => s))
  have compact (n : ℕ) : IsCompact (U n) :=
    (isCompact_stdSimplex ℝ (Fin n)).prod (isCompact_univ_pi fun _ => hs)
  have he : convexHull ℝ s = ⋃ n : Fin (Module.finrank ℝ V + 2), combo V n.val '' U n.val := by
    ext x
    constructor
    · intro hx
      obtain ⟨ι,_,z,w,hz,hi,hp,h1,hx'⟩ := eq_pos_convex_span_of_mem_convexHull hx
      have hn : Fintype.card ι ≤ Module.finrank ℝ V + 1 :=
        hi.card_le_finrank_succ.trans (Nat.add_le_add_right (Submodule.finrank_le _) 1)
      let e := (Fintype.equivFin ι).symm
      refine Set.mem_iUnion.mpr ⟨⟨Fintype.card ι, Nat.lt_succ_of_le hn⟩,
        ⟨(w ∘ e, z ∘ e), ⟨⟨fun i => (hp (e i)).le, ?_⟩, ?_⟩, ?_⟩⟩
      · exact (Equiv.sum_comp e w).trans h1
      · exact fun i _ => hz ⟨e i,rfl⟩
      · exact (Equiv.sum_comp e (fun i => w i • z i)).trans hx'
    · intro h
      obtain ⟨n,p,⟨hw,hz⟩,rfl⟩ := Set.mem_iUnion.mp h
      exact mem_convexHull_of_exists_fintype p.1 p.2 hw.1 hw.2 (fun i => hz i (mem_univ _)) rfl
  rw [he]
  exact isCompact_iUnion fun n => (compact n.val).image (by unfold combo; fun_prop)

end Barrier
