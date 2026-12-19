import Barrier.Weights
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

variable {X : Type} [TopologicalSpace X] [CompactSpace X] [Nonempty X] {n : ℕ}

theorem finite_choice (g : Fin n → X → ℝ) (hc : ∀ i, Continuous (g i))
    (hm : ∀ x y a b, 0 ≤ a → 0 ≤ b → a+b = 1 →
      ∃ z, ∀ i, a * g i x + b * g i y ≤ g i z)
    {c : ℝ} (hl : ∀ x, ∃ i, g i x < c) :
    ∃ p : Prior n, ∀ x, ∑ i, p.p i * g i x ≤ c := by
  let w := fun _ : Fin n => c
  have hw : w ∉ below g := by
    rintro ⟨x,hx⟩
    obtain ⟨i,hi⟩ := hl x
    exact hi.not_ge (hx i)
  obtain ⟨f,b,hf,hb⟩ := geometric_hahn_banach_closed_point
    (convex_below g hm) (closed_below g hc) hw
  obtain ⟨x₀⟩ := ‹Nonempty X›
  let v := fun i => g i x₀
  have hp := coeff_pos f v b (fun u hu => hf u ⟨x₀,hu⟩)
  have ht := normalise f hp v w ((hf v ⟨x₀,fun _ => le_rfl⟩).trans hb)
  let d := ∑ i, coeff f i
  refine ⟨⟨fun i => coeff f i / d,fun i => div_nonneg (hp i) ht.le,?_⟩,?_⟩
  · rw [← Finset.sum_div]
    exact div_self ht.ne'
  intro x
  have hu := ((hf (fun i => g i x) ⟨x,fun _ => le_rfl⟩).trans hb).le
  rw [expand,expand] at hu
  change (∑ i, coeff f i / d * g i x) ≤ c
  simp only [div_mul_eq_mul_div,← Finset.sum_div]
  rw [div_le_iff₀ ht,mul_comm,Finset.sum_mul]
  exact hu

theorem compact_choice {Y : Type} (g : Y → X → ℝ) (hc : ∀ i, Continuous (g i))
    (hm : ∀ x y a b, 0 ≤ a → 0 ≤ b → a+b = 1 →
      ∃ z, ∀ i, a * g i x + b * g i y ≤ g i z)
    {c : ℝ} (hl : ∀ x, ∃ i, g i x < c) :
    ∃ (n : ℕ) (p : Prior n) (m : Fin n → Y), ∀ x, ∑ i, p.p i * g (m i) x ≤ c := by
  let U := fun i => {x | g i x < c}
  have ho (i) : IsOpen (U i) := isOpen_lt (hc i) continuous_const
  obtain ⟨s,hs⟩ := isCompact_univ.elim_finite_subcover U ho
    (fun x _ => Set.mem_iUnion.mpr (hl x))
  let e := Fintype.equivFin s
  let m (i) := (e.symm i).val
  have he (x) : ∃ i, g (m i) x < c := by
    obtain ⟨j,hj⟩ := Set.mem_iUnion.mp (hs (Set.mem_univ x))
    obtain ⟨hj,hx⟩ := Set.mem_iUnion.mp hj
    refine ⟨e ⟨j,hj⟩,?_⟩
    simpa only [m,Equiv.symm_apply_apply] using (show g (⟨j,hj⟩ : s).val x < c from hx)
  have hmix (x y : X) (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a+b = 1) :
      ∃ z, ∀ i, a * g (m i) x + b * g (m i) y ≤ g (m i) z := by
    obtain ⟨z,hz⟩ := hm x y a b ha hb hab
    exact (show ∃ z, ∀ i, a * g (m i) x + b * g (m i) y ≤ g (m i) z from
      ⟨z,fun i => hz (m i)⟩)
  obtain ⟨p,hp⟩ := finite_choice (fun i => g (m i)) (fun i => hc _) hmix he
  exact ⟨_,p,m,hp⟩

end Barrier.Uniform

