import Barrier.Chronological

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


def coefficient (a : Bounds) := 2*a.I₀ * scale a * velocity a

theorem coefficient_pos (a : Bounds) : 0 < coefficient a := by
  have hi : 0 < a.I₀ := a.hI
  have hs := scale_pos a
  have hv := velocity_pos a
  unfold coefficient
  positivity

theorem signed (ha : ActiveBound a β h) (hw : Weights h F w) (hm : 0 ≤ M)
    {G : Alg d} (hg : Supported d F G) (hG : G.IsHermitian)
    (hX : Separate h X F) (hx : Disjoint X F) (t : ℝ) :
    Cost X F M (flow (-(β • energy h+G)) (t*Complex.I))
      (Real.exp (rate a X w |t| * |t|)) := by
  rw [← travel_flow]
  rcases le_total 0 t with ht|ht
  · rw [abs_of_nonneg ht]
    exact propagation ha hw hm hg hG hX hx ht
  have ha' : ActiveBound a (-β) h := ⟨ha.1,fun i => ⟨(ha.2 i).1,by
    rw [neg_smul,norm_neg]; exact (ha.2 i).2⟩⟩
  have hg' : Supported d F (-G) := by simpa using support_scalar hg (-1)
  rw [abs_of_nonpos ht]
  have he := propagation ha' hw hm hg' hG.neg hX hx (neg_nonneg.mpr ht)
  rwa [neg_smul,← neg_add,travel_flow,Complex.ofReal_neg,neg_mul,← flow_neg,neg_neg,
    ← travel_flow] at he

/-- A scalar distance certificate is enough. On-site multiplicities are allowed,
and only a single local step is compared. -/
structure Buffer (h : Interaction d) (F : Finset S) (l : S → ℝ) (r : ℝ) : Prop where
  pos : 0 < r
  nonneg : ∀ x, 0 ≤ l x
  zero : ∀ x ∈ F, l x = 0
  step : ∀ i, ∀ x ∈ h.supp i, ∀ y ∈ h.supp i, l x ≤ l y+r

variable {l : S → ℝ} {r : ℝ}

theorem Buffer.weights (hL : Buffer h F l r) :
    Weights h F (fun x => Real.exp (-r⁻¹*l x)) := by
  refine ⟨fun _ => Real.exp_pos _,fun x hx => by simp [hL.zero x hx],?_⟩
  intro i x hx y hy
  rw [← Real.exp_add,Real.exp_le_exp]
  have ht := mul_le_mul_of_nonneg_left (hL.step i x hx y hy) (inv_pos.mpr hL.pos).le
  rw [mul_add,inv_mul_cancel₀ hL.pos.ne'] at ht
  linarith

theorem Buffer.separate (hL : Buffer h F l r) (hl : ∀ x ∈ X, r < l x) :
    Separate h X F ∧ Disjoint X F := by
  constructor
  · intro i hi y hy
    obtain ⟨x,hx,hi⟩ := Finset.mem_biUnion.mp hi
    apply Finset.mem_compl.mpr
    intro e
    linarith [hL.step i x (Finset.mem_filter.mp hi).2 y hy,hL.zero y e,hl x hx]
  exact Finset.disjoint_left.mpr fun x hx e => by linarith [hl x hx,hL.zero x e,hL.pos]

theorem priced (ha : ActiveBound a β h) (hL : Buffer h F l r) (hl : ∀ x ∈ X, r < l x)
    (hm : 0 ≤ M) {G : Alg d} (hg : Supported d F G) (hG : G.IsHermitian) (t : ℝ) :
    Cost X F M (flow (-(β • energy h+G)) (t*Complex.I))
      (Real.exp (∑ x ∈ X, Kim.price (coefficient a) r⁻¹ (velocity a) t (l x))) := by
  obtain ⟨hs,hx⟩ := hL.separate hl
  apply (signed ha hL.weights hm hg hG hs hx t).mono
  apply le_of_eq
  congr 1
  unfold rate
  rw [Finset.mul_sum,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro x _
  rw [Kim.price,sub_eq_add_neg,Real.exp_add,neg_mul,coefficient,← sq_abs t]
  ring

end Propagation
end Barrier

