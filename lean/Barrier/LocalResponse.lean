import Barrier.RemoteState
noncomputable section
open Matrix Filter Topology
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
open TwoD TwoD.B
namespace Barrier.Uniform
open Assembly
set_option linter.unusedSectionVars false
variable {A B E F Y Z I : Type} [Fintype A] [Fintype B] [Fintype E] [Fintype F]
  [Fintype Y] [Fintype Z] [Fintype I] [DecidableEq A] [DecidableEq B] [DecidableEq E]
  [DecidableEq F] [DecidableEq Y] [DecidableEq Z] [DecidableEq I]



variable {C D S : Type} [Fintype C] [Fintype D] [Fintype S] [DecidableEq C] [DecidableEq D] [DecidableEq S]

def response (V : Matrix (S × E) S ℂ) (P : POVM E) :
    Op S →ₗ[ℂ] Op (Fin P.count × S) where
  toFun X := Matrix.of fun i j =>
    if i.1 = j.1 then ∑ e, ∑ f, P.effect i.1 e f * (V * X * Vᴴ) (i.2,f) (j.2,e) else 0
  map_add' X Y := by
    ext i j
    by_cases h : i.1 = j.1 <;>
      simp [h,Matrix.mul_add,Matrix.add_mul,mul_add,Finset.sum_add_distrib]
  map_smul' c X := by
    ext i j
    by_cases h : i.1 = j.1 <;>
      simp [h,Matrix.mul_smul,Matrix.smul_mul,Finset.mul_sum,mul_left_comm]

theorem response_eq (V : Matrix (S × E) S ℂ) (P : POVM E) (ρ : Op (A × S)) :
    observe P (output V ρ) = extend (response V P) ρ := rfl

theorem lift_block (F : Channel A C) (ρ : Op (A × B)) (a b : C) :
    block (liftLeft F ρ) a b =
      ∑ k, ∑ u, ∑ v, (F.K k a v * star (F.K k b u)) • block ρ v u := by
  ext x y
  simp only [block,of_apply,liftLeft_apply,Finset.sum_mul,Matrix.sum_apply,Matrix.smul_apply,
    smul_eq_mul]
  exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun u _ =>
    Finset.sum_congr rfl fun v _ => by ring

theorem commute (F : Channel A C) (g : Op B →ₗ[ℂ] Op D) (ρ : Op (A × B)) :
    extend g (liftLeft F ρ) = liftLeft F (extend g ρ) := by
  ext ⟨a,x⟩ ⟨b,y⟩
  change g (block (liftLeft F ρ) a b) x y = block (liftLeft F (extend g ρ)) a b x y
  simp only [lift_block,map_sum,map_smul]
  rfl

theorem channel_on_reference (F : Channel A C) {V : Matrix (S × E) S ℂ} (hv : Vᴴ * V = 1)
    (P : POVM E) {ρ : Op (A × S)} (hρ : State ρ) :
    cmi (observe P (output V (liftLeft F ρ))) ≤ cmi (observe P (output V ρ)) := by
  rw [response_eq,commute,← response_eq]
  exact left_cmi F ((hρ.extend_iso hv).observed P)

end Barrier.Uniform

