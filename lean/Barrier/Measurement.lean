import Barrier.Isometry

noncomputable section
open Matrix TwoD
open scoped Classical ComplexOrder Kronecker MatrixOrder
namespace Barrier
set_option linter.unusedSectionVars false
variable {R S E : Type} [Fintype R] [Fintype S] [Fintype E]
  [DecidableEq R] [DecidableEq S] [DecidableEq E]

/-- Coherently duplicate the classical answer, retaining the Kraus row. -/
def meter {n : ℕ} (K : Fin n → Op E) : Matrix (Fin n × Fin n × E) E ℂ :=
  Matrix.of fun i a => if i.1 = i.2.1 then K i.1 i.2.2 a else 0

theorem meter_gram {n : ℕ} (K : Fin n → Op E) :
    (meter K)ᴴ * meter K = ∑ z, (K z)ᴴ * K z := by
  ext a b
  simp [Matrix.sum_apply, Matrix.mul_apply, conjTranspose_apply, Fintype.sum_prod_type,
    meter, apply_ite, ite_mul]

theorem meter_read {n : ℕ} (K : Fin n → Op E) (X : Op E) (i j : Fin n) :
    dropR (meter K * X * (meter K)ᴴ) i j =
      if i = j then trace ((K i)ᴴ * K i * X) else 0 := by
  rw [← trace_mul_cycle (K i) X (K i)ᴴ]
  by_cases h : i = j
  · subst j
    simp [dropR, meter, Matrix.trace, Matrix.mul_apply, Fintype.sum_prod_type,
      conjTranspose_apply, apply_ite, ite_mul]
  · simp only [h, ↓reduceIte]
    simp only [dropR, of_apply, Fintype.sum_prod_type]
    refine Finset.sum_eq_zero fun z _ => Finset.sum_eq_zero fun a _ => ?_
    by_cases hi : i = z
    · have hj : j ≠ z := fun he => h (hi.trans he.symm)
      simp [Matrix.mul_apply, meter, hj]
    · simp [Matrix.mul_apply, meter, hi]

theorem POVM.meter_exists (P : POVM E) :
    ∃ V : Matrix (Fin P.count × Fin P.count × E) E ℂ,
      Vᴴ * V = 1 ∧ ∀ (X : Op E) i j, dropR (V * X * Vᴴ) i j =
        if i = j then trace (P.effect i * X) else 0 := by
  have hf : ∀ z, ∃ K : Op E, P.effect z = Kᴴ * K :=
    fun z => CStarAlgebra.nonneg_iff_eq_star_mul_self.mp (P.pos z).nonneg
  choose K hK using hf
  refine ⟨meter K, ?_, fun X i j => ?_⟩
  · rw [meter_gram, ← P.complete]
    exact Finset.sum_congr rfl fun z _ => (hK z).symm
  · rw [hK i, meter_read]

theorem observe_entry (P : POVM E) (ρ : Op (R × S × E))
    (r r' : R) (s s' : S) (i j : Fin P.count) :
    observe P ρ (r,i,s) (r',j,s') = if i = j then
      trace (P.effect i * Matrix.of (fun a b => ρ (r,s,a) (r',s',b))) else 0 := by
  simp [observe, trace, Matrix.mul_apply]

theorem State.observed {ρ : Op (R × S × E)} (h : State ρ) (P : POVM E) :
    State (observe P ρ) := by
  obtain ⟨V,hv,hr⟩ := P.meter_exists
  let e : R × Fin P.count × S ≃ (R × S) × Fin P.count :=
    ⟨fun p => ((p.1,p.2.2),p.2.1), fun p => (p.1.1,p.2,p.1.2), fun _ => rfl, fun _ => rfl⟩
  let σ := ρ.submatrix (Equiv.prodAssoc R S E) (Equiv.prodAssoc R S E)
  have hs : State σ := h.relabel _
  have hfull := ((hs.extend_iso hv).pair).relabel e
  suffices observe P ρ =
      (leftTwo (extend (fun X => V * X * Vᴴ) σ)).submatrix e e by
    rw [this]
    exact hfull
  ext ⟨r,i,s⟩ ⟨r',j,s'⟩
  rw [observe_entry]
  exact (hr (Matrix.of (fun a b => ρ (r,s,a) (r',s',b))) i j).symm

theorem observe_forget (P : POVM E) (ρ : Op (R × S × E)) :
    ends (observe P ρ) = leftTwo ρ := by
  ext ⟨r,s⟩ ⟨r',s'⟩
  simp only [ends, of_apply, observe_entry, ite_true]
  rw [← trace_sum, ← Matrix.sum_mul, P.complete, Matrix.one_mul]
  rfl

theorem mi_observed_le (P : POVM E) {ρ : Op (R × S × E)} (h : State ρ) :
    mi (leftTwo (observe P ρ)) ≤ mi (ends ρ) := by
  obtain ⟨V,hv,hr⟩ := P.meter_exists
  have hmeas : leftTwo (observe P ρ) =
      leftTwo (extend (fun X => V * X * Vᴴ) (ends ρ)) := by
    ext ⟨r,i⟩ ⟨r',j⟩
    let X (s : S) : Op E := Matrix.of fun a b => ρ (r,s,a) (r',s,b)
    have he : block (ends ρ) r r' = ∑ s, X s := by
      ext a b
      simp [block, ends, X, Matrix.sum_apply]
    change (∑ s, observe P ρ (r,i,s) (r',j,s)) =
      dropR (V * block (ends ρ) r r' * Vᴴ) i j
    rw [hr, he, Matrix.mul_sum, trace_sum]
    simp_rw [observe_entry]
    by_cases hij : i = j <;> simp [hij, X]
  rw [hmeas, ← mi_iso hv h.outer]
  exact mi_drop (h.outer.extend_iso hv)

theorem advantage_le (P : POVM E) {V : Matrix (S × E) S ℂ} (hv : Vᴴ * V = 1)
    {ρ : Op (R × S)} (h : State ρ) :
    advantage V ρ ≤ cmi (observe P (output V ρ)) := by
  have ho : State (output V ρ) := h.extend_iso hv
  have hc := mi_difference_le (ho.observed P)
  rw [observe_forget] at hc
  exact (sub_le_sub le_rfl (mi_observed_le P ho)).trans hc


theorem cq_state {n : ℕ} (p : Prior n) {ρ : Fin n → Op S}
    (h : ∀ i, State (ρ i)) : State (cq p ρ) := by
  let W (k : Fin n) : Op (Fin n) :=
    diagonal (fun i => if i = k then (p.p i : ℂ) else 0)
  have hw (k : Fin n) : (W k).PosSemidef := by
    apply Matrix.PosSemidef.diagonal
    intro i
    change (0 : ℂ) ≤ if i = k then (p.p i : ℂ) else 0
    split
    · exact Complex.zero_le_real.mpr (p.nonneg i)
    · exact le_rfl
  have he : cq p ρ = ∑ k, W k ⊗ₖ ρ k := by
    ext ⟨i,a⟩ ⟨j,b⟩
    by_cases hij : i = j <;> simp [Matrix.sum_apply, cq, W, hij, ite_mul]
  refine ⟨he.symm ▸ Matrix.posSemidef_sum _ (fun i _ => (hw i).kronecker (h i).1), ?_⟩
  have ht (i : Fin n) : ∑ a, ρ i a a = 1 := (h i).2
  simpa [trace, cq, Fintype.sum_prod_type, ← Finset.mul_sum, ht] using
    congrArg Complex.ofReal p.norm

/-- The last paragraph of §15, valid for arbitrary joint inputs. -/
theorem uniform_of_record {V : Matrix (S × E) S ℂ} (hv : Vᴴ * V = 1)
    {N bound : ℝ} (hn : 0 < N) (P : POVM E)
    (hp : ∀ (R : Type) [Fintype R] [DecidableEq R] (ρ : Op (R × S)),
      State ρ → cmi (observe P (output V ρ)) / N ≤ bound) :
    UniformBound V N bound := by
  refine ⟨⟨P,hp⟩, ?_, ?_⟩
  · intro n p ρ h
    have hc := cq_state p h
    exact (div_le_div_of_nonneg_right (advantage_le P hv hc) hn.le).trans (hp _ _ hc)
  · intro R _ _ ρ h
    exact (div_le_div_of_nonneg_right (advantage_le P hv h.1) hn.le).trans (hp _ _ h.1)

end Barrier
