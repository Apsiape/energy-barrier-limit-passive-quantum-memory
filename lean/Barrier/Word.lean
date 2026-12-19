import Barrier.SiteTests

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


def travel (H : Op A) (t : ℝ) := NormedSpace.exp (t • (-Complex.I • H))

theorem travel_flow (H : Op A) (t : ℝ) : travel H t = flow (-H) (t*Complex.I) := by
  simp only [travel,flow,mul_smul,smul_neg,neg_smul,Complex.coe_smul]

@[simp] theorem travel_zero (H : Op A) : travel H 0 = 1 := by simp [travel,NormedSpace.exp_zero]

theorem travel_add (H : Op A) (t u : ℝ) : travel H (t+u) = travel H t * travel H u := by
  simp only [travel_flow,Complex.ofReal_add,add_mul,flow_add]

theorem travel_unitary {H : Op A} (hh : H.IsHermitian) (t : ℝ) :
    travel H t ∈ unitary (Op A) := by
  rw [travel_flow]
  exact flow_unitary hh.neg (by simp)

theorem travel_support (hh : Supported d Y H) (t : ℝ) : Supported d Y (travel H t) := by
  rw [travel_flow,flow_neg]
  exact flow_support hh _

theorem one_support (d : Sites S) (Y : Finset S) : Supported d Y 1 :=
  support_iff_miss.mpr fun _ _ _ _ => Commute.one_left _

structure Gate (F : Finset S) (V W : Alg d) : Prop where
  unit : V ∈ unitary (Alg d)
  localAct : ∃ x : S, Supported d {x} V
  pair : (W = V ∧ Supported d Fᶜ V) ∨ (W = 1 ∧ Supported d F V)

theorem Gate.of_site {x : S} (F : Finset S) (hu : V ∈ unitary (Alg d))
    (hl : Supported d {x} V) : ∃ W : Alg d, Gate F V W := by
  by_cases e : x ∈ F
  · exact ⟨1,hu,⟨x,hl⟩,.inr ⟨rfl,support_mono hl (Finset.singleton_subset_iff.mpr e)⟩⟩
  exact ⟨V,hu,⟨x,hl⟩,.inl ⟨rfl,support_mono hl (by simpa using e)⟩⟩

/-- A word records the full evolution and the evolution avoiding F.
Time is charged only for Hamiltonian segments. -/
inductive Word (F : Finset S) (H K : Alg d) : ℝ → Alg d → Alg d → Prop where
  | nil : Word F H K 0 1 1
  | step {t u : ℝ} {U R : Alg d} (h : Word F H K t U R) (hu : 0 ≤ u) :
      Word F H K (t+u) (travel H u * U) (travel K u * R)
  | gate {t : ℝ} {V W U R : Alg d} (h : Word F H K t U R) (hv : Gate F V W) :
      Word F H K t (V * U) (W * R)

theorem Word.time (h : Word F H K t U R) : 0 ≤ t := by
  induction h with
  | nil => exact le_rfl
  | step _ hu ih => exact add_nonneg ih hu
  | gate _ _ ih => exact ih

theorem Word.join (g : Word F H K p P T) (h : Word F H K t U R) :
    Word F H K (t+p) (P*U) (T*R) := by
  induction g with
  | nil => simpa using h
  | step _ hu ih => rw [← add_assoc,Matrix.mul_assoc,Matrix.mul_assoc]; exact ih.step hu
  | gate _ hv ih => rw [Matrix.mul_assoc,Matrix.mul_assoc]; exact ih.gate hv

structure Generators (F : Finset S) (H K : Alg d) : Prop where
  full : H.IsHermitian
  reduced : K.IsHermitian
  supp : Supported d Fᶜ K

theorem Word.units (h : Word F H K t U R) (g : Generators F H K) :
    U ∈ unitary (Alg d) ∧ R ∈ unitary (Alg d) ∧ Supported d Fᶜ R := by
  induction h with
  | nil => exact ⟨one_mem _,one_mem _,one_support _ _⟩
  | step _ _ ih =>
    exact ⟨mul_mem (travel_unitary g.full _) ih.1,mul_mem (travel_unitary g.reduced _) ih.2.1,
      support_prod (travel_support g.supp _) ih.2.2⟩
  | gate _ hv ih =>
    refine ⟨mul_mem hv.unit ih.1,?_⟩
    rcases hv.pair with ⟨rfl,hs⟩|⟨rfl,_⟩
    · exact ⟨mul_mem hv.unit ih.2.1,support_prod hs ih.2.2⟩
    simpa using ih.2

end Propagation
end Barrier

