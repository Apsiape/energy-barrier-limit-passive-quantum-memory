import Barrier.ProductInformation

noncomputable section
open Matrix TwoD Set
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace Barrier
set_option linter.unusedSectionVars false
variable {A B S : Type} [Fintype A] [Fintype B] [Fintype S]
  [DecidableEq A] [DecidableEq B] [DecidableEq S]

open TwoD.B Schatten
namespace Ancilla
variable {d : Sites S} {P Q : Finset S} {h : Interaction d}
variable {μ : Micro} {L : ℕ} {periodic : Bool} {loc : S → Point μ L}
variable [Nonempty A]

variable {p s β v : ℝ} {m : ℕ}

open Propagation
variable {X Y : Finset S} {u : ℝ}


theorem config_log (hl : LocalBounds μ L periodic loc h) :
    Real.log (Fintype.card (Config d)) ≤ Fintype.card S * (μ.dim:ℝ) := by
  have : Nonempty (Config d) := config_ne d
  have ht : Fintype.card (Config d) ≤ (μ.dim+1)^(Fintype.card S) := by
    unfold Config
    rw [Fintype.card_pi]
    simp only [Local,Fintype.card_fin]
    apply le_trans (Finset.prod_le_prod (s := Finset.univ) (fun x _ =>
      ((hl.2.1 x).1.trans (Nat.le_succ _))))
    simp
  apply (Real.log_le_log (by positivity) (by exact_mod_cast ht :
    (Fintype.card (Config d) : ℝ) ≤ ((μ.dim:ℝ)+1)^(Fintype.card S))).trans
  rw [Real.log_pow]
  exact mul_le_mul_of_nonneg_left
    (by linarith [Real.log_le_sub_one_of_pos (by positivity : 0 < (μ.dim:ℝ)+1)]) (by positivity)

/-- Whole-lattice information from an ordering and the original weighted tests. -/
theorem whole_information (hl : LocalBounds μ L periodic loc h)
    (F : Tests d) (xs : List S) (hx : xs.Nodup) (ha : xs.toFinset = Finset.univ)
    (hv : ∀ ys zs : List S, xs = ys ++ zs →
      boundary h μ.β xs.toFinset + boundary (internal h xs.toFinset) μ.β zs.toFinset ≤ v)
    (hm : 0 < m) (hs : 1/(2*(m:ℝ)) ≤ s₀ (uniformBounds μ))
    {ρ : Op (A × Config d)} (hρ : State ρ) :
    let p : ℝ := 2*m
    let K := μ.β • energy h
    let M := target p ((1 : Op A) ⊗ₖ K) ρ
    mi ρ ≤ 12*(1+Fintype.card S*(μ.dim:ℝ)) *
      (p * ((μ.dim:ℝ)^3 * Real.sqrt (Fintype.card S) *
        Real.sqrt (squareTests p F K Finset.univ M) * Real.exp (12 * v * (1/p))))^(3/4:ℝ) := by
  intro p K M
  have := config_ne d
  have hk : K.IsHermitian := energy_herm h μ.β
  have hp : 1 < p := by
    have : 1 ≤ (m:ℝ) := by exact_mod_cast hm
    unfold p; linarith
  obtain ⟨σ,hσ,ht⟩ := attached_product K hk hρ hm
  have he := attached_exchange hl hp hs F M xs hx hv
  rw [ha,Finset.card_univ] at he
  have hτ := (gibbs_faithful hk).1
  have hv' := mul_le_mul_of_nonneg_left he (zero_lt_one.trans hp).le
  have hb := mi_perturb hρ (hσ.tensor hτ) (config_log hl)
    (le_trans (b := p*distance p K Finset.univ M) (by
      change traceNorm (ρ - σ ⊗ₖ gibbs 1 K) ≤ 2*p*distance p K Finset.univ M at ht
      rw [variation]; linarith) hv')
  rwa [mi_prod hσ hτ,zero_add] at hb

end Ancilla
end Barrier

