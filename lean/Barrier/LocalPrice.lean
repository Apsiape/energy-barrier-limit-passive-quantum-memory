import Barrier.LocalProducts

noncomputable section
open Matrix TwoD Set
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace Barrier
set_option linter.unusedSectionVars false
variable {A B S : Type} [Fintype A] [Fintype B] [Fintype S]
  [DecidableEq A] [DecidableEq B] [DecidableEq S]

open TwoD.B Schatten
namespace Propagation
variable {d : Sites S} {F X Y : Finset S}
variable {H K J V W U R P T : Alg d}
variable {u v t p c M : ℝ}

open Filter Topology
variable {b C N τ : ℝ} {w : S → ℝ}

variable {a : Bounds} {β : ℝ} {h : Interaction d}


/-- The exterior may include an arbitrary spectator register. Its dimension
does not enter the bound on any term. -/
def ActiveBound (a : Bounds) (β : ℝ) (h : Interaction d) :=
  (∀ x, (∀ i, x ∈ h.supp i → d.dim x ≤ a.d₀) ∧ incidence h x ≤ a.I₀) ∧
  ∀ i, (h.supp i).card ≤ a.m₀ ∧ ‖β • h.term i‖ ≤ a.J₀

def Small (a : Bounds) (d : Sites S) (Y : Finset S) :=
  Y.card ≤ a.m₀ ∧ ∀ x ∈ Y, d.dim x ≤ a.d₀

theorem ActiveBound.small (ha : ActiveBound a β h) (i : Fin h.count) :
    Small a d (h.supp i) :=
  ⟨(ha.2 i).1,fun x hx => (ha.1 x).1 i hx⟩

theorem active_of_bounded (ha : Bounded a β h) : ActiveBound a β h :=
  ⟨fun x => ⟨fun _ _ => (ha.1 x).1,(ha.1 x).2⟩,ha.2⟩

def multiplier (a : Bounds) : ℝ := ((a.d₀:ℝ)+1)^(2*a.m₀)

theorem multiplier_pos (a : Bounds) : 0 < multiplier a := by unfold multiplier; positivity

theorem piece_count (hy : Small a d Y) :
    (Fintype.card (Piece d Y):ℝ)^2 ≤ multiplier a := by
  have ht : Fintype.card (Piece d Y) ≤ (a.d₀+1)^Y.card := by
    unfold Piece
    rw [Fintype.card_pi]
    simp only [Local,Fintype.card_fin]
    apply le_trans (Finset.prod_le_prod (s := Finset.univ) (fun x (_ : x ∈ (Finset.univ : Finset Y)) =>
      ((hy.2 x.val x.property).trans (Nat.le_succ _))))
    simp
  have hf : Fintype.card (Piece d Y)^2 ≤ (a.d₀+1)^(2*a.m₀) := by
    rw [mul_comm 2,pow_mul]
    exact Nat.pow_le_pow_left (ht.trans (Nat.pow_le_pow_right (Nat.succ_pos _) hy.1)) _
  unfold multiplier
  exact_mod_cast hf

theorem product_expansion (hy : Small a d Y)
    (φ : Alg d →ₗ[ℂ] ℂ) (hc : 0 ≤ c) (h : ∀ V, Product d Y V → ‖φ V‖ ≤ c)
    (ht : Supported d Y T) : ‖φ T‖ ≤ multiplier a * ‖T‖ * c := by
  obtain ⟨A,rfl⟩ := ht
  have he (i j : Piece d Y) : ‖A i j‖ ≤ ‖embed d Y A‖ := by
    rw [← embed_entry Y A i j]
    exact SquareTrace.entry_le _ _ _
  have hu : φ (embed d Y A) = ∑ i, ∑ j, A i j • φ (mask Y (extendCfg Y i)
      (extendCfg Y j)) := by rw [embed_expand]; simp only [map_sum,map_smul]
  rw [hu]
  apply (norm_sum_le _ _).trans
  refine le_trans (b := ∑ _i : Piece d Y, ∑ _j : Piece d Y, ‖embed d Y A‖ * c)
    (Finset.sum_le_sum fun i _ => (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)) ?_
  · rw [norm_smul]
    exact mul_le_mul (he i j) (product_mask φ h _ _) (norm_nonneg _) (norm_nonneg _)
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  rw [← mul_assoc,← sq,← mul_assoc]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (piece_count hy) (norm_nonneg _)) hc

end Propagation
end Barrier

