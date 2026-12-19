import Barrier.CutContinuity

noncomputable section
open Matrix TwoD Set
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace Barrier
set_option linter.unusedSectionVars false
variable {A B S : Type} [Fintype A] [Fintype B] [Fintype S]
  [DecidableEq A] [DecidableEq B] [DecidableEq S]

open TwoD.B Schatten
namespace Propagation
variable {d : Sites S} {F X Y R : Finset S}
variable {H K J V W U T : Alg d}
variable {u v t p c M : ℝ}

open Filter Topology
variable {b C N τ : ℝ} {w : S → ℝ}

variable {a : Bounds} {β : ℝ} {h : Interaction d}

variable {μ : Micro} {L : ℕ} {periodic : Bool} {loc : S → Point μ L}

open SquareTrace
variable {φ : Alg d →L[ℂ] ℂ}

variable {P : Finset S} {m : ℕ} {s : ℝ}


theorem piece_log (n : ℕ) (hd : ∀ x ∈ X, d.dim x ≤ n) :
    Real.log (Fintype.card (Piece d X)) ≤ X.card * (n:ℝ) := by
  have : Nonempty (Piece d X) := ⟨defaultPiece d X⟩
  have ht : Fintype.card (Piece d X) ≤ (n+1)^X.card := by
    unfold Piece
    rw [Fintype.card_pi]
    simp only [Local,Fintype.card_fin]
    apply le_trans (Finset.prod_le_prod (s := Finset.univ) (fun x (_ : x ∈ (Finset.univ : Finset X)) =>
      ((hd x.val x.property).trans (Nat.le_succ _))))
    simp
  apply (Real.log_le_log (by positivity) (by exact_mod_cast ht :
    (Fintype.card (Piece d X) : ℝ) ≤ ((n:ℝ)+1)^X.card)).trans
  rw [Real.log_pow]
  exact mul_le_mul_of_nonneg_left
    (by linarith [Real.log_le_sub_one_of_pos (by positivity : 0 < (n:ℝ)+1)]) (by positivity)

def tailCost (periodic : Bool) (loc : S → Point μ L) (X Y : Finset S) : ℝ :=
  if Y.Nonempty then markovScale (uniformBounds μ) *
    Kim.distanceSum X (depth periodic loc Y) (markovRate (uniformBounds μ) μ.r)
  else 0

def patchError (periodic : Bool) (loc : S → Point μ L) (R P F : Finset S)
    (s : ℝ) (m : ℕ) (h : Interaction d) (ρ : Alg d) : ℝ :=
  let p : ℝ := 2*m
  let K := μ.β • energy h
  (4*p*avoid p K P (target p K ρ) + physicalCost periodic loc R P Fᶜ s m)/2

/-- Ordinary CMI of the actual input at an interior cut. The size in the
continuity term is only that of X, even if F includes a large reference. -/
theorem interior_cmi (hl : Physical μ L periodic loc h R) (hP : P ⊆ R)
    (hF : Fᶜ ⊆ R) (hx : Disjoint X F) (hs : μ.r ≤ s)
    (hp : region periodic loc Fᶜ (2*s) ∩ R ⊆ P)
    (hd : ∀ x ∈ X, x ∉ region periodic loc (F ∩ R) μ.r)
    (hm : patchThreshold μ s ≤ m) {ρ : Alg d} (hρ : State ρ) :
    let e := siteGrouping d hx
    cmi (ρ.submatrix e e) ≤ tailCost periodic loc X (F ∩ R) +
      12*(1+X.card*(μ.dim:ℝ))*(patchError periodic loc R P F s m h ρ)^(3/4:ℝ) := by
  intro e
  have hX : X ⊆ R := fun x hx' => hF (Finset.mem_compl.mpr (Finset.disjoint_left.mp hx hx'))
  obtain ⟨V,hv,hv',hg,_,ht⟩ := physical_comparison hl hP hF hs hp hm hρ
  rw [compl_compl] at hv
  have hb := physical_markov hl hX hx hd hv hv'
  have he := cmi_perturb (hρ.relabel e) (hg.relabel e)
    (piece_log μ.dim (fun x h => hl.dim x (hX h)))
    (ε := patchError periodic loc R P F s m h ρ)
    (by rw [variation_relabel]; exact div_le_div_of_nonneg_right ht (by norm_num))
  exact he.trans (add_le_add hb le_rfl)

end Propagation
end Barrier

