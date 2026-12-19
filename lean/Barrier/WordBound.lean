import Barrier.ForwardWord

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


/-- Iterating affine improvement lets the initial functional norm disappear. -/
theorem improve {Q : ℝ → Prop} {k a e : ℝ} (hk : 0 ≤ k)
    (start : ∃ c, 0 ≤ c ∧ Q c)
    (step : ∀ c, 0 ≤ c → Q c → Q ((c+k)/2))
    (ht : ∀ c, Q c → a ≤ c*e) : a ≤ k*e := by
  obtain ⟨c,hc,h⟩ := start
  let f (n : ℕ) := k+(1/2:ℝ)^n*(c-k)
  have he (n : ℕ) : 0 ≤ f n ∧ Q (f n) := by
    induction n with
    | zero => simpa [f] using And.intro hc h
    | succ n ih =>
      rw [show f (n+1) = (f n+k)/2 by unfold f; rw [pow_succ]; ring]
      exact ⟨div_nonneg (add_nonneg ih.1 hk) (by norm_num),step _ ih.1 ih.2⟩
  have hn := tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (1:ℝ)/2 < 1)
  have hf : Tendsto f atTop (𝓝 k) := by
    simpa [f] using (hn.mul_const (c-k)).const_add k
  exact ge_of_tendsto (hf.mul_const e) (Eventually.of_forall fun n => ht _ (he n).2)

def Base (X F : Finset S) (H K : Alg d) (M τ b C : ℝ) :=
  ∀ {t : ℝ} {U R : Alg d}, Word F H K t U R → t ≤ τ →
    Cost X F M U (C * Real.exp (b*t))

def Signal (X F : Finset S) (H K : Alg d) (M τ b : ℝ) (w : S → ℝ) (f : ℝ → ℝ) :=
  ∀ {t p : ℝ} {U R P T O : Alg d} {x : S},
    Word F H K t U R → Word F H K p P T → p+t ≤ τ →
    x ∉ F → Supported d {x} O → O ∈ unitary (Alg d) →
    Cost X F M (P*error U R O) (f t * Real.exp (b*(p+t)) * w x)

theorem base_start (g : Generators F H K) (hm : 0 ≤ M) (hb : 0 ≤ b) (X : Finset S) (τ : ℝ) :
    Base X F H K M τ b M := by
  have := config_ne d
  intro t U R h _ φ hφ
  apply (hφ.bound _).trans
  rw [CStarRing.norm_of_mem_unitary (h.units g).1,mul_one]
  exact le_mul_of_one_le_right hm (Real.one_le_exp_iff.mpr (mul_nonneg hb h.time))

theorem error_bound (h : Word F H K t U R) (hp : Word F H K p P T) (g : Generators F H K)
    {O : Alg d} (ho : O ∈ unitary (Alg d)) :
    ‖P*error U R O‖ ≤ 2 := by
  have := config_ne d
  obtain ⟨hu,hr,_⟩ := h.units g
  apply (norm_mul_le _ _).trans
  rw [CStarRing.norm_of_mem_unitary (hp.units g).1,one_mul]
  apply (norm_sub_le _ _).trans
  rw [CStarRing.norm_of_mem_unitary (mul_mem ho hu),
    CStarRing.norm_of_mem_unitary (mul_mem hu (mul_mem (mul_mem (adj_unitary hr) ho) hr))]
  norm_num

end Propagation
end Barrier

