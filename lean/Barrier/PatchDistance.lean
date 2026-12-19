import Barrier.PatchExchange

noncomputable section
open Matrix TwoD Set
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace Barrier
set_option linter.unusedSectionVars false
variable {A B S : Type} [Fintype A] [Fintype B] [Fintype S]
  [DecidableEq A] [DecidableEq B] [DecidableEq S]


open SquareTrace
namespace Schatten
variable {p q : ℝ} {X Y : Op A}

open TwoD.B
variable {d : Sites S} {P : Finset S}
variable {b : Bounds} {β : ℝ} {h : Interaction d} {s : ℝ}


def weighted (p : ℝ) (K M : Op A) := sn p (M * boltz (1/p) K)
def target (p : ℝ) (K ρ : Op A) := positivePower ρ (1/p) * boltz (-(1/p)) K

def avoid (p : ℝ) (K : Alg d) (P : Finset S) (M : Alg d) :=
  sInf {r | ∃ Z, Supported d Pᶜ Z ∧ r = weighted p K (M-Z)}

def patchCost (p : ℝ) (F : Tests d) (K : Alg d) (P : Finset S) (M : Alg d) :=
  Real.sqrt (testSquare p F P M (boltz (1/p) K))

theorem zero_support (d : Sites S) (P : Finset S) : Supported d P 0 :=
  support_iff_miss.mpr fun _ _ _ _ => Commute.zero_left _

theorem avoid_nonneg (p : ℝ) (K : Alg d) (P : Finset S) (M : Alg d) :
    0 ≤ avoid p K P M := by
  refine le_csInf ⟨_,0,zero_support _ _,rfl⟩ ?_
  rintro _ ⟨Z,_,rfl⟩
  exact nonneg _ _

theorem avoid_le (p : ℝ) (K : Alg d) (P : Finset S) (M : Alg d)
    {Z : Alg d} (hz : Supported d Pᶜ Z) : avoid p K P M ≤ weighted p K (M-Z) := by
  unfold avoid
  refine csInf_le ⟨0,?_⟩ ⟨Z,hz,rfl⟩
  rintro _ ⟨T,_,rfl⟩
  exact nonneg _ _

theorem avoid_self (p : ℝ) (K : Alg d) (P : Finset S) (M : Alg d) :
    avoid p K P M ≤ weighted p K M := by
  simpa using avoid_le p K P M (zero_support d Pᶜ)

theorem target_weight (hp : 0 < p) (K : Op A) {ρ : Op A} (hρ : State ρ) :
    weighted p K (target p K ρ) = 1 := by
  rw [weighted,target,Matrix.mul_assoc,
    show boltz (-(1/p)) K * boltz (1/p) K = 1 by simpa using boltz_cancel (-(1/p)) K,
    Matrix.mul_one,sn_root hp hρ]

theorem avoid_target (hp : 0 < p) (K : Alg d) (P : Finset S) {ρ : Alg d}
    (hρ : State ρ) : avoid p K P (target p K ρ) ≤ 1 :=
  (avoid_self _ _ _ _).trans_eq (target_weight hp K hρ)

theorem weighted_test (p : ℝ) (K ρ X : Op A) :
    weighted p K (bracket X (target p K ρ)) =
      sn p (X * positivePower ρ (1/p) - positivePower ρ (1/p) * kick K (1/p) X) := by
  rw [weighted,bracket,target,Matrix.sub_mul,kick]
  simp only [Matrix.mul_assoc,show boltz (-(1/p)) K * boltz (1/p) K = 1 by
    simpa using boltz_cancel (-(1/p)) K,Matrix.mul_one]

/-- Section 7, exchange with the full boundary cost. -/
theorem boundary_on (hp : 1 < p) (hh : Bounded b β h) (hs : 1/p ≤ s₀ b)
    (F : Tests d) (M : Alg d) (xs : List S) (hx : xs.Nodup)
    {n : ℕ} (hn : ∀ x ∈ xs.toFinset, d.dim x ≤ n) {v : ℝ}
    (hv : ∀ ys zs : List S, xs = ys ++ zs →
      boundary h β xs.toFinset + boundary (internal h xs.toFinset) β zs.toFinset ≤ v) :
    avoid p (β • energy h) xs.toFinset M ≤
      (n : ℝ)^3 * Real.sqrt xs.toFinset.card *
      patchCost p F (β • energy h) xs.toFinset M * Real.exp (12 * v * (1/p)) := by
  have hs' : |1/p| = 1/p := abs_of_pos (one_div_pos.mpr (zero_lt_one.trans hp))
  obtain ⟨Z,hz,hb⟩ := exchange hp hh (hs'.le.trans hs) F M xs hx hn hv
  rw [hs'] at hb
  exact (avoid_le _ _ _ _ hz).trans hb

theorem full_boundary (hp : 1 < p) (hh : Bounded b β h) (hs : 1/p ≤ s₀ b)
    (F : Tests d) (M : Alg d) (xs : List S) (hx : xs.Nodup) {v : ℝ}
    (hv : ∀ ys zs : List S, xs = ys ++ zs →
      boundary h β xs.toFinset + boundary (internal h xs.toFinset) β zs.toFinset ≤ v) :
    avoid p (β • energy h) xs.toFinset M ≤
      (b.d₀ : ℝ)^3 * Real.sqrt xs.toFinset.card *
      patchCost p F (β • energy h) xs.toFinset M * Real.exp (12 * v * (1/p)) :=
  boundary_on hp hh hs F M xs hx (fun x _ => (hh.1 x).1) hv

end Schatten
end Barrier

