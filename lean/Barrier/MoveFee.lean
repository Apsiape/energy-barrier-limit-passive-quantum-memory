import Barrier.MoveSites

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

variable {μ : Micro} {L : ℕ} {periodic : Bool} {loc : S → Point μ L}

open SquareTrace
variable {φ : Alg d →L[ℂ] ℂ}


theorem Fee.use (hc : 0 < c) (h : Fee X F φ c)
    (he : ∀ M : ℝ, 0 ≤ M → Cost X F M U b) : ‖φ U‖ ≤ c*b := by
  let ψ := c⁻¹ • φ
  have hv : Valid X F ‖ψ‖ ψ := by
    refine ⟨fun A => ψ.le_opNorm A,fun L R hL hR => ?_⟩
    change ‖c⁻¹ • φ (L*R)‖ ≤ _
    rw [norm_smul,Real.norm_of_nonneg (inv_pos.mpr hc).le,inv_mul_le_iff₀ hc,← mul_assoc]
    exact h _ _ hL hR
  have hh := he _ (norm_nonneg _) ψ hv
  change ‖c⁻¹ • φ U‖ ≤ b at hh
  rwa [norm_smul,Real.norm_of_nonneg (inv_pos.mpr hc).le,inv_mul_le_iff₀ hc] at hh

def movePrice (n : ℕ) := 2 * Real.log ((n:ℝ)+1)

theorem movePrice_nonneg (n : ℕ) : 0 ≤ movePrice n :=
  mul_nonneg (by norm_num) (Real.log_nonneg (by simp))

theorem movePrice_dim (hdim : ∀ x ∈ X, d.dim x ≤ a.d₀) (x : S) (hx : x ∈ X) :
    (d.dim x:ℝ)^2 ≤ Real.exp (movePrice a.d₀) := by
  rw [movePrice,two_mul,Real.exp_add,Real.exp_log (by positivity),← sq]
  exact pow_le_pow_left₀ (by positivity)
    (le_trans (by exact_mod_cast (hdim x hx)) (le_add_of_nonneg_right zero_le_one)) _

theorem moved_price (ha : ActiveBound a β h) (hdim : ∀ x ∈ X, d.dim x ≤ a.d₀) {l : S → ℝ} {r : ℝ} (hL : Buffer h F l r)
    (hl : ∀ x ∈ X, r < l x) {G : Alg d} (hg : Supported d F G) (hG : G.IsHermitian)
    (t : ℝ) (hy : Y ⊆ X) (hφ : Fee X F φ 1) :
    ‖φ (flow (-(β • energy h+G)) (t*Complex.I))‖ ≤
      Real.exp ((∑ x ∈ Y, Kim.price (coefficient a) r⁻¹ (velocity a) t (l x)) +
        ((X \ Y).card:ℝ)*movePrice a.d₀) := by
  rw [Real.exp_add,mul_comm (Real.exp _)]
  exact Fee.use (Real.exp_pos _) (Fee.reduce (hL.separate hl).2 hφ (movePrice_dim (a := a) hdim) hy)
    (fun _ hm => priced ha hL (fun x hx => hl x (hy hx)) hm hg hG t)

theorem restrict_norm (U : Op A) {f : B → A} (hf : Function.Injective f) :
    ‖U.submatrix f f‖ ≤ ‖U‖ := by
  let V (_ : Unit) := (1 : Op A).submatrix id f
  have he (T : Op A) : pull V T = T.submatrix f f := by
    simp only [pull,V,Fintype.sum_unique,conjTranspose_submatrix,conjTranspose_one]
    have h := submatrix_mul_equiv (1 : Op A) T f (Equiv.refl A) id
    simp only [Equiv.coe_refl,Matrix.one_mul,submatrix_id_id] at h
    rw [h]
    simpa using submatrix_mul_equiv T (1 : Op A) f (Equiv.refl A) f
  have hv : pull V 1 = 1 := by
    rw [he]
    ext i j
    simp [Matrix.one_apply,hf.eq_iff]
  rw [← he]
  exact pull_norm V hv.le U

end Propagation
end Barrier

