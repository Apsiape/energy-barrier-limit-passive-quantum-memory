import Barrier.MeterBatch
noncomputable section
open Matrix Filter Topology
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
open TwoD TwoD.B
namespace Barrier.Assembly
open Shell
set_option linter.unusedSectionVars false
variable {A B E F Y Z I : Type} [Fintype A] [Fintype B] [Fintype E] [Fintype F]
  [Fintype Y] [Fintype Z] [Fintype I] [DecidableEq A] [DecidableEq B] [DecidableEq E]
  [DecidableEq F] [DecidableEq Y] [DecidableEq Z] [DecidableEq I]


variable {Ω : Type} [Fintype Ω] [DecidableEq Ω] {d : Sites Ω} {W P : I → Finset Ω}
open Register

namespace Batch
variable (Q : ∀ i, POVM (Piece d (W i)))
variable (hw : ∀ i, W i ⊆ P i) (hd : ∀ i j, i ≠ j → Disjoint (P i) (P j))

def erase (P : Finset Ω) (a : Config d) := extendCfg Pᶜ (restrictCfg Pᶜ a)

theorem erased (a : Config d) {i : I} (x : Ω) (hx : x ∉ P i) :
    erase (P i) a x = a x := by
  simp [erase,extendCfg,restrictCfg,hx]

include hw hd in
theorem other (i : I) (j : Others i) (a : Config d) :
    restrictCfg (W j.val) (erase (P i) a) = restrictCfg (W j.val) a := by
  apply same.mpr
  intro x hx
  exact erased a x (Finset.disjoint_left.mp (hd _ _ j.property) (hw _ hx))

include hw hd in
theorem divide_idle (i : I) (a b : Config d) :
    restrictCfg (idle W) a = restrictCfg (idle W) b ↔
    restrictCfg (P i \ W i) a = restrictCfg (P i \ W i) b ∧
    restrictCfg (idle W) (erase (P i) a) = restrictCfg (idle W) (erase (P i) b) := by
  rw [same,same,same]
  constructor
  · intro h
    constructor
    · intro x hx
      obtain ⟨hp,hn⟩ := Finset.mem_sdiff.mp hx
      apply h
      rw [idle_iff]
      intro j
      by_cases he : j = i
      · rwa [he]
      exact fun hj => Finset.disjoint_left.mp (hd _ _ he) (hw _ hj) hp
    · intro x hx
      by_cases hp : x ∈ P i
      · simp [erase,extendCfg,hp]
      · rw [erased a x hp,erased b x hp]
        exact h _ hx
  · rintro ⟨h₁,h₂⟩ x hx
    by_cases hp : x ∈ P i
    · exact h₁ x (Finset.mem_sdiff.mpr ⟨hp,idle_iff.mp hx i⟩)
    · simpa only [erased a x hp,erased b x hp] using h₂ x hx

theorem factor_prod (f : I → ℂ) (i : I) :
    ∏ j, f j = f i * ∏ j : Others i, f j.val := by
  have he := Fintype.prod_subtype_mul_prod_subtype (fun j => j = i) f
  let : Fintype {j // j = i} := Subtype.fintype (fun j => j = i)
  have ht : (∏ j : {j // j = i}, f j.val) = f i := by
    let : Unique {j // j = i} := ⟨⟨⟨i,rfl⟩⟩,fun j => Subtype.ext j.property⟩
    exact Fintype.prod_unique _
  rw [← ht]
  exact he.symm

end Batch

end Barrier.Assembly


