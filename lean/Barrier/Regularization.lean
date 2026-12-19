import Barrier.Tensor

noncomputable section
open Matrix TwoD Filter Topology
open scoped Classical ComplexOrder Kronecker
namespace Barrier
set_option linter.unusedSectionVars false
variable {A B C D : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D]
  [DecidableEq A] [DecidableEq B] [DecidableEq C] [DecidableEq D]

theorem EF_subadditive {ρ : Op (A × B)} {σ : Op (C × D)} (h : State ρ) (g : State σ) :
    EF (paired ρ σ) ≤ EF ρ + EF σ := by
  obtain ⟨n,p,φ,hp,hm,he⟩ := h.EF_minimum.1
  obtain ⟨m,q,ψ,hq,hn,hf⟩ := g.EF_minimum.1
  apply (h.paired_state g).EF_minimum.2
  apply formation_iff.mpr
  let w (i : Fin n × Fin m) := p.p i.1 * q.p i.2
  let z (i : Fin n × Fin m) := (paired (φ i.1) (ψ i.2),
    H (dropR (φ i.1)) + H (dropR (ψ i.2)))
  refine mem_convexHull_of_exists_fintype w z
    (fun i => mul_nonneg (p.nonneg _) (q.nonneg _)) ?_ ?_ ?_
  · simp [w, Fintype.sum_prod_type, ← Finset.mul_sum, p.norm, q.norm]
  · intro i
    refine ⟨(hp i.1).paired_pure (hq i.2),?_⟩
    dsimp [z]
    rw [paired_dropR, H_tensor (hp _).1.left (hq _).1.left]
  · apply Prod.ext
    · simp only [Prod.fst_sum, Prod.smul_fst, z, w]
      rw [← hm, ← hn]
      ext ⟨⟨a,c⟩,b,d⟩ ⟨⟨a',c'⟩,b',d'⟩
      simp [paired, Matrix.sum_apply, Fintype.sum_prod_type, Finset.sum_mul, Finset.mul_sum,
        Complex.real_smul]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      ring
    · simp only [Prod.snd_sum, Prod.smul_snd, z, w, smul_eq_mul, Fintype.sum_prod_type, he, hf]
      have hr (i : Fin n) (j : Fin m) :
          p.p i * q.p j * (H (dropR (φ i)) + H (dropR (ψ j))) =
            p.p i * H (dropR (φ i)) * q.p j + p.p i * (q.p j * H (dropR (ψ j))) := by ring
      simp_rw [hr, Finset.sum_add_distrib, ← Finset.mul_sum, q.norm, mul_one,
        ← Finset.sum_mul, p.norm, one_mul]

theorem State.formation_sequence {ρ : Op (A × B)} (h : State ρ) :
    Subadditive (fun n => EF (copies ρ n)) := by
  intro n m
  let a := (Fin.appendEquiv (α := A) n m).symm
  let b := (Fin.appendEquiv (α := B) n m).symm
  let e := Equiv.prodCongr a b
  have he : copies ρ (n+m) =
      (paired (copies ρ n) (copies ρ m)).submatrix e e := by
    ext i j
    exact Fin.prod_univ_add (fun k => ρ (i.1 k,i.2 k) (j.1 k,j.2 k))
  dsimp only
  rw [he]
  exact (((h.copied n).paired_state (h.copied m)).EF_relabel_le a b).trans
    (EF_subadditive (h.copied n) (h.copied m))

/-- Definition 2.8, including the equality between limit and infimum. -/
theorem State.cost_limit {ρ : Op (A × B)} (h : State ρ) :
    Tendsto (fun n : ℕ => EF (copies ρ n) / (n : ℝ)) atTop (𝓝 (EC ρ)) := by
  have he : EC ρ = h.formation_sequence.lim := by
    rw [Subadditive.lim, EC]
    congr 1
    ext y
    simp only [Set.mem_ofPred_eq, Set.mem_image, Set.mem_Ici, eq_comm]
  rw [he]
  apply h.formation_sequence.tendsto_lim
  refine ⟨0,?_⟩
  rintro _ ⟨n,rfl⟩
  exact div_nonneg (h.copied n).EF_nonneg (by positivity)

end Barrier
