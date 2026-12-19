import Barrier.JoinRegister
noncomputable section
open Matrix Filter Topology
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
open TwoD TwoD.B
namespace Barrier.Assembly
open Shell
set_option linter.unusedSectionVars false
variable {A B E F Y Z I : Type} [Fintype A] [Fintype B] [Fintype E] [Fintype F]
  [Fintype Y] [Fintype Z] [Fintype I] [DecidableEq A] [DecidableEq B] [DecidableEq E]
  [DecidableEq F] [DecidableEq Y] [DecidableEq Z] [DecidableEq I]


open Register
namespace Joined
variable {S J : Type} [Fintype S] [DecidableEq S] [Fintype J] [DecidableEq J]
  {d : Sites S} {m : Sites J} {U V : Finset S} {W H₀ : Finset J}

variable {N : Finset S} {ρ : Op E}

def display (e : Config d ≃ E) (ρ : Op E) := ρ.submatrix e e

def cast (a : Register d U A) (h : U = V) : Register d V A where
  read := a.read
  onto := a.onto
  same x y := by rw [← h]; exact a.same x y

theorem trace_eq (a : Register d U A) (b : Register d V B) (hs : V = Uᶜ)
    (e : Config d ≃ E) (k : A × B ≃ E)
    (hk : ∀ x, k (a.read x,b.read x) = e x) (ρ : Op E) :
    marginal a (display e ρ) = dropR (ρ.submatrix k k) := by
  let g := cast b hs
  have he : (a.division g).symm.trans e = k := by
    apply Equiv.ext
    intro y
    obtain ⟨x,rfl⟩ := (a.division g).surjective y
    rw [Equiv.trans_apply,Equiv.symm_apply_apply]
    exact (hk x).symm
  rw [← outside_eq a g]
  unfold group display
  rw [submatrix_submatrix]
  change dropR (ρ.submatrix ((a.division g).symm.trans e) ((a.division g).symm.trans e)) = _
  rw [he]

def blank (d : Sites S) : Register d ∅ Unit where
  read _ := ()
  onto _ := ⟨fun i => ⟨0,d.pos i⟩,rfl⟩
  same x y := by simp

theorem full_eq (a : Register d U A) (hu : U = Finset.univ)
    (e : Config d ≃ E) (k : A ≃ E) (hk : ∀ x, k (a.read x) = e x) (ρ : Op E) :
    marginal a (display e ρ) = ρ.submatrix k k := by
  rw [trace_eq a (blank d) (by simp [hu]) e ((Equiv.prodUnique A Unit).trans k) hk]
  ext i j
  simp [dropR]

end Joined

end Barrier.Assembly


