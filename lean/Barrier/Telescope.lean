import Barrier.Regularization
import Barrier.Change

noncomputable section
open Matrix TwoD Filter Topology
open scoped Classical ComplexOrder MatrixOrder Kronecker
namespace Barrier
set_option linter.unusedSectionVars false
variable {A B C D E F : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D] [Fintype E] [Fintype F]
    [DecidableEq A] [DecidableEq B] [DecidableEq C] [DecidableEq D] [DecidableEq E] [DecidableEq F]

theorem State.EF_relabel {ρ : Op (A × B)} (h : State ρ) (a : C ≃ A) (b : D ≃ B) :
    EF (ρ.submatrix (Equiv.prodCongr a b) (Equiv.prodCongr a b)) = EF ρ := by
  apply le_antisymm (h.EF_relabel_le a b)
  have ht := (h.relabel (Equiv.prodCongr a b)).EF_relabel_le a.symm b.symm
  have he : (ρ.submatrix (Equiv.prodCongr a b) (Equiv.prodCongr a b)).submatrix
      (Equiv.prodCongr a.symm b.symm) (Equiv.prodCongr a.symm b.symm) = ρ := by
    ext ⟨x,y⟩ ⟨z,w⟩ : 1
    simp
  rwa [he] at ht

theorem EF_comm {ρ : Op (A × B)} {σ : Op (C × D)} (h : State ρ) (g : State σ) :
    EF (paired ρ σ) = EF (paired σ ρ) := by
  rw [← (g.paired_state h).EF_relabel (Equiv.prodComm A C) (Equiv.prodComm B D)]
  congr 1
  ext
  simp [paired,mul_comm]

def permuteFirst (A B C : Type) : A × B × C ≃ B × A × C :=
  ⟨fun x => (x.2.1,x.1,x.2.2),fun x => (x.2.1,x.1,x.2.2),fun _ => rfl,fun _ => rfl⟩

theorem EF_flip {ρ : Op (A × B)} {σ : Op (C × D)} {ζ : Op (E × F)}
    (h : State ρ) (g : State σ) (k : State ζ) :
    EF (paired ρ (paired σ ζ)) = EF (paired σ (paired ρ ζ)) := by
  rw [← (g.paired_state (h.paired_state k)).EF_relabel (permuteFirst A C E) (permuteFirst B D F)]
  congr 1
  ext
  simp [paired,permuteFirst,mul_left_comm]

def uncons (A : Type) (n : ℕ) : (Fin (n+1) → A) ≃ A × (Fin n → A) :=
  (Fin.consEquiv (fun _ : Fin (n+1) => A)).symm

theorem copies_cons (ρ : Op (A × B)) (n : ℕ) :
    copies ρ (n+1) = (paired ρ (copies ρ n)).submatrix
      (Equiv.prodCongr (uncons A n) (uncons B n)) (Equiv.prodCongr (uncons A n) (uncons B n)) := by
  ext i j : 1
  exact Fin.prod_univ_succ (fun k => ρ (i.1 k,i.2 k) (j.1 k,j.2 k))

theorem EF_copies_cons {ρ : Op (A × B)} (h : State ρ) (n : ℕ) :
    EF (copies ρ (n+1)) = EF (paired ρ (copies ρ n)) := by
  rw [copies_cons,(h.paired_state (h.copied n)).EF_relabel]

theorem EF_with_cons {ρ : Op (A × B)} {ζ : Op (C × D)} (h : State ρ) (k : State ζ) (n : ℕ) :
    EF (paired (copies ρ (n+1)) ζ) = EF (paired ρ (paired (copies ρ n) ζ)) := by
  let a := (Equiv.prodCongr (uncons A n) (Equiv.refl C)).trans (Equiv.prodAssoc _ _ _)
  let b := (Equiv.prodCongr (uncons B n) (Equiv.refl D)).trans (Equiv.prodAssoc _ _ _)
  rw [← (h.paired_state ((h.copied n).paired_state k)).EF_relabel a b, copies_cons]
  congr 1
  ext
  simp [a,b,paired,mul_assoc]


theorem formation_n_change {ρ σ : Op (A × B)} (h : State ρ) (g : State σ) (n : ℕ)
    {ζ : Op (C × D)} (hz : State ζ) :
    EF (paired (copies ρ n) ζ) - EF (paired (copies σ n) ζ) ≤
      (n : ℝ) * omegaD (smaller A B) (radius ρ σ) := by
  induction n generalizing C D with
  | zero =>
    have he : copies ρ 0 = copies σ 0 := by ext; simp [copies]
    rw [he,sub_self,Nat.cast_zero,zero_mul]
  | succ n ih =>
    have hh := formation_change h g ((h.copied n).paired_state hz)
    rw [EF_flip g (h.copied n) hz] at hh
    rw [EF_with_cons h hz, EF_with_cons g hz, EF_flip g (g.copied n) hz, Nat.cast_succ]
    linarith [ih (g.paired_state hz)]

theorem cost_change {ρ σ : Op (A × B)} (h : State ρ) (g : State σ) :
    EC ρ - EC σ ≤ omegaD (smaller A B) (radius ρ σ) := by
  refine le_of_tendsto (h.cost_limit.sub g.cost_limit) ?_
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  have hh := formation_change h g (h.copied m)
  rw [EF_comm g (h.copied m)] at hh
  have hi := formation_n_change h g m g
  rw [EF_comm (g.copied m) g] at hi
  rw [← sub_div, div_le_iff₀ (by positivity : (0 : ℝ) < ↑(m+1 : ℕ)),
    EF_copies_cons h, EF_copies_cons g,Nat.cast_succ]
  linarith

theorem cost_continuity {ρ σ : Op (A × B)} (h : State ρ) (g : State σ) :
    |EC ρ - EC σ| ≤ omegaD (smaller A B) (radius ρ σ) := by
  have hu := cost_change g h
  rw [radius_symm σ ρ] at hu
  exact abs_sub_le_iff.mpr ⟨cost_change h g,hu⟩

end Barrier
