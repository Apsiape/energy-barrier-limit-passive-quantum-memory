import Barrier.WordBound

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


def Scaled (X F : Finset S) (H K : Alg d) (M τ b v : ℝ) (w : S → ℝ) (N : ℝ) :=
  Signal X F H K M τ b w (fun t => N * Real.exp (v*t))

theorem signal_start (g : Generators F H K) (hm : 0 ≤ M) (hb : 0 ≤ b) (hv : 0 ≤ v)
    (hw : ∀ x, 0 < w x) (X : Finset S) (τ : ℝ) :
    ∃ N, 0 ≤ N ∧ Scaled X F H K M τ b v w N := by
  let N := ∑ x, M*2 / w x
  have hn (x : S) : 0 ≤ M*2 / w x := div_nonneg (by positivity) (hw x).le
  have hn' : 0 ≤ N := Finset.sum_nonneg fun x _ => hn x
  refine ⟨N,hn',?_⟩
  intro t p U R P T O x h hp _ _ _ ho φ hφ
  apply ((hφ.bound _).trans (mul_le_mul_of_nonneg_left (error_bound h hp g ho) hm)).trans
  have he : M*2 / w x ≤ N :=
    Finset.single_le_sum (f := fun x => M*2/w x) (fun i _ => hn i) (Finset.mem_univ x)
  apply (div_le_iff₀ (hw x)).mp
  apply he.trans
  apply le_trans _ (le_mul_of_one_le_right (by positivity : 0 ≤ N * Real.exp (v*t))
    (Real.one_le_exp_iff.mpr (mul_nonneg hb (add_nonneg hp.time h.time))))
  exact le_mul_of_one_le_right hn' (Real.one_le_exp_iff.mpr (mul_nonneg hv h.time))

def SourceBound (X F : Finset S) (H K : Alg d) (M τ b v : ℝ) (w : S → ℝ) (C : ℝ) :=
  ∀ {t p : ℝ} {U R P T O : Alg d} {x : S},
    Word F H K t U R → Word F H K p P T → p+t ≤ τ →
    x ∉ F → Supported d {x} O → O ∈ unitary (Alg d) →
    Cost X F M (P*source H K U R O) (C * Real.exp (v*t) * Real.exp (b*(p+t)) * w x)

theorem SourceBound.signal (g : Generators F H K) (hw : ∀ x, 0 < w x)
    (hc : 0 ≤ C) (h : SourceBound X F H K M τ b v w (C*v)) :
    Scaled X F H K M τ b v w C := by
  intro t p U R P T O x hu hp ht hx ho hO
  let f (s : ℝ) := C * Real.exp (v*s) * Real.exp (b*(p+t)) * w x
  let df (s : ℝ) := C*v * Real.exp (v*s) * Real.exp (b*(p+t)) * w x
  have hf (s : ℝ) : HasDerivAt f (df s) s := by
    convert! (((((hasDerivAt_id' s).const_mul v).exp.const_mul C).mul_const
      (Real.exp (b*(p+t)))).mul_const (w x)) using 1
    unfold df; ring
  apply backward_control g hx hf (by unfold f; have := hw x; positivity) hu hp _ ho hO
  intro s q A B D E Z ha hd he _ hz hZ
  have hh := h ha hd (he.le.trans ht) hx hz hZ
  rwa [he] at hh

end Propagation
end Barrier

