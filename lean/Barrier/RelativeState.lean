import Barrier.RelativeFit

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


/-- The ratio for truncating the change of Gibbs weights. -/
def relative (K D E L : Op A) (x : ℝ) := ratioFlow K D x * ratioFlow E L x

theorem relative_moves (K L : Alg d) {H R T : Alg d} (h : Supported d P H)
    (hr : Supported d Pᶜ R) (ht : Supported d Pᶜ T) (s : ℝ) :
    ∃ Z, Supported d Pᶜ Z ∧
      boltz s K * relative K (H+R) (H+T) L s = Z * boltz s L := by
  refine ⟨_,support_prod (boltz_support hr s) (boltz_support ht (-s)),?_⟩
  rw [relative,← Matrix.mul_assoc,boltz_ratio,ratioFlow,boltz_out h hr,
    boltz_out h ht,(commute_outside (boltz_support h s) (boltz_support hr s)).eq,
    ← Matrix.mul_assoc,← Matrix.mul_assoc,Matrix.mul_assoc (boltz s R),boltz_cancel,
    Matrix.mul_one]

theorem energy_herm (h : Interaction d) (β : ℝ) : (β • energy h).IsHermitian := by
  apply IsHermitian.smul _ (by simp [IsSelfAdjoint])
  change star (∑ i, h.term i) = _
  rw [star_sum]
  exact Finset.sum_congr rfl fun i _ => (h.herm i).eq

def cutK (h : Interaction d) (β : ℝ) (P : Finset S) :=
  inside h β P + outside h β P

def truncateRatio (h : Interaction d) (β : ℝ) (P U : Finset S) :=
  relative (β • energy h) (cutK h β P) (cutK (internal h U) β P) (inside h β U)

/-- The comparison has exact normalization and uses no lower bound on the exterior spectrum. -/
theorem relative_state (h : Interaction d) (β : ℝ) {U : Finset S} (hu : P ⊆ U)
    {m : ℕ} (hm : 0 < m) {ρ : Alg d} (hρ : State ρ) :
    let p : ℝ := 2*m
    let s := 1/p
    let G := boltz s (inside h β U)
    ∃ Y : Alg d, Supported d Pᶜ Y ∧ Y.PosSemidef ∧ State ((G*Y*G)^m) ∧
      traceNorm (ρ - (G*Y*G)^m) ≤ p * (2*(2*avoid p (β • energy h) P
        (target p (β • energy h) ρ) + ‖truncateRatio h β P U s - 1‖)) := by
  intro p s G
  have hp : 1 < p := by
    have : 1 ≤ (m : ℝ) := by exact_mod_cast hm
    unfold p; linarith
  have hs : ∃ T, Supported d Pᶜ T ∧ boltz s (β • energy h) * truncateRatio h β P U s = T * G := by
    unfold truncateRatio cutK
    rw [inside_restrict hu]
    exact relative_moves _ _ (inside_support h β P) (outside_support h β P)
      (outside_support (internal h U) β P) s
  obtain ⟨Z,hz,hn,hb⟩ := local_fit hp _ _ _ _ hs hρ
  have he : G * (Zᴴ * Z) * G = (Z*G)ᴴ * (Z*G) := by
    have hh : G.IsHermitian := boltz_herm (energy_herm _ _) _
    rw [conjTranspose_mul,hh.eq]
    simp only [Matrix.mul_assoc]
  refine ⟨Zᴴ * Z,support_prod (support_adj hz) hz,posSemidef_conjTranspose_mul_self _,?_,?_⟩
  · rw [he]; exact gram_state hm hn
  rw [he]
  exact (compare_gram hm hn hρ).trans (mul_le_mul_of_nonneg_left hb (zero_lt_one.trans hp).le)

end Schatten
end Barrier

