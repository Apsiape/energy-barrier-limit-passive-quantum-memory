import Barrier.RemoteNorm
noncomputable section
open Matrix MeasureTheory Filter Topology NormedSpace
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
open TwoD TwoD.B
namespace Barrier.Remote
open Block Broad
open Propagation Schatten SquareTrace
set_option linter.unusedSectionVars false
variable {S : Type} [Fintype S] [DecidableEq S] {d : Sites S} {h : Interaction d}
variable {P Q X F : Finset S} {A B T V : Alg d} {a : Bounds} {β u v c b r t : ℝ}
variable {φ : Alg d →L[ℂ] ℂ} {n k : ℕ}

open Thermal Thermal.Band Thermal.Visible LightCone
variable {μ : Micro} {L : ℕ} {periodic : Bool} {loc : S → Point μ L}
variable {R : Finset S} {ℓ : S → ℕ} {w m : ℕ} {i l : Fin h.count}
variable {I J : Finset (Fin h.count)}


variable {p : ℝ}

theorem compare (hp : 1 < p) (q : Circuit d) (ha : q.full.IsHermitian)
    (hb : q.cut.IsHermitian) (hc : q.band.IsHermitian) (hd : q.thin.IsHermitian)
    (he : ‖(q.error t)ᴴ‖ ≤ 2 ∧ ‖(q.back t)ᴴ‖ ≤ 2) :
    let W := Block.link q.cut q.thin t
    (∀ M : Alg d, sn p (M * W * boltz t q.band) ≤ 2 * sn p (M * boltz t q.full)) ∧
    (∀ M : Alg d, sn p (M * boltz t q.full) ≤ 2 * sn p (M * W * boltz t q.band)) := by
  have hf (M : Alg d) :
      M * Block.link q.cut q.thin t * boltz t q.band = M * boltz t q.full * (q.error t)ᴴ := by
    rw [Matrix.mul_assoc,Matrix.mul_assoc,real_link q ha hb hc hd]
  have hi (M : Alg d) :
      M * boltz t q.full = M * Block.link q.cut q.thin t * boltz t q.band * (q.back t)ᴴ := by
    rw [hf,Matrix.mul_assoc,← conjTranspose_mul,q.inverse',conjTranspose_one,Matrix.mul_one]
  constructor
  · intro M
    rw [hf,mul_comm]
    exact (sn_mul_right hp _ _).trans (mul_le_mul_of_nonneg_left he.1 (Schatten.nonneg _ _))
  intro M
  rw [hi M,mul_comm]
  exact (sn_mul_right hp _ _).trans (mul_le_mul_of_nonneg_left he.2 (Schatten.nonneg _ _))

theorem shifted (hh : Physical μ L periodic loc h R) (hl : Lipschitz periodic loc R ℓ)
    (hw : 2*⌊μ.r⌋₊ ≤ w) (hw' : 0 < w) (hp : 1 < p) (hc : 0 ≤ c)
    (hs : Block.price μ (below R ℓ (47*w)).card w * Circuit.radius (uniformBounds μ) ≤ 1/2)
    (hz : |t| ≤ Circuit.radius (uniformBounds μ))
    (hP : P ⊆ Q) (hQ : Q ⊆ below R ℓ (5*w))
    (h₀ : Single P Q (below R ℓ (25*w)) (boltz t (total h μ.β (kept h ℓ w))) p c) :
    Single P Q (below R ℓ (47*w)) (boltz t (μ.β • energy h)) p (2*(c*2)) := by
  let q := bridge hh hl hw hw'
  have hu := disk hh hl hw hw' (z := (t:ℂ)) hs (by rwa [Complex.norm_real,Real.norm_eq_abs])
  have he := compare hp q (energy_herm h μ.β) (total_herm _ _ _) (total_herm _ _ _)
    (total_herm _ _ _) hu
  have ha := bridge_local hh hl hw hw' (t:ℂ)
  have hf : Thermal.Band.slice R ℓ (5*w) (45*w) ⊆ below R ℓ (47*w) := by
    intro x hx
    obtain ⟨hx,_,h₁⟩ := mem_slice.mp hx
    exact mem_below.mpr ⟨hx,by omega⟩
  have hd : Disjoint Q (Thermal.Band.slice R ℓ (5*w) (45*w)) := by
    exact Finset.disjoint_left.mpr fun _ hx hy => (mem_slice.mp hy).2.1.not_ge (mem_below.mp (hQ hx)).2
  exact h₀.transfer (IsUnit.of_mul_eq_one _ (link_swap q.cut q.thin t))
    (support_mono ha hf) (below_mono _ _ (by omega)) (disjoint_outer hd ha) hP
    (by norm_num) hc he.1 he.2

end Barrier.Remote


