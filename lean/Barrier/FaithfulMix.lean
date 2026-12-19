import Barrier.ExteriorOrder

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


theorem support_add {T W : Alg d} (ht : Supported d P T) (hw : Supported d P W) :
    Supported d P (T+W) :=
  support_iff_miss.mpr fun x hx a b =>
    (support_iff_miss.mp ht x hx a b).add_left (support_iff_miss.mp hw x hx a b)

theorem support_mono {T : Alg d} (ht : Supported d P T) {Q : Finset S} (hp : P ⊆ Q) :
    Supported d Q T :=
  support_iff_miss.mpr fun x hx => support_iff_miss.mp ht x (fun e => hx (hp e))

theorem mix_faithful (hp : 1 < p) {Y : Alg d} (hy : Y.PosSemidef)
    {n : ℕ} (U : Finset S) (hn : ∀ x ∈ U, d.dim x ≤ n) :
    ∃ Z : Alg d, Supported d Uᶜ Z ∧ IsStrictlyPositive Z ∧ Y ≤ ((n:ℝ)^U.card) • Z ∧
      sn p Z ≤ ((n:ℝ)^2)^U.card * sn p Y + 1 := by
  have := config_ne d
  obtain ⟨W,hw,ht,he,hb⟩ := mix_exterior hp hy U hn
  have hi : 0 < sn p (1 : Alg d) :=
    zero_lt_one.trans_le ((norm_one (α := Alg d)).symm.le.trans (op_le_sn (zero_lt_one.trans hp) _))
  have hz := IsStrictlyPositive.smul (inv_pos.mpr hi) (isStrictlyPositive_one (A := Alg d))
  refine ⟨_,support_add hw (support_scalar (support_iff_miss.mpr fun _ _ _ _ => Commute.one_left _)
    (sn p (1 : Alg d))⁻¹),IsStrictlyPositive.nonneg_add ht.nonneg hz,?_,?_⟩
  · exact he.trans (smul_le_smul_of_nonneg_left (le_add_of_nonneg_right hz.nonneg) (by positivity))
  apply (sn_add hp _ _).trans
  rw [sn_smul hp,abs_of_pos (inv_pos.mpr hi),inv_mul_cancel₀ hi.ne']
  exact add_le_add hb le_rfl

end Schatten
end Barrier

