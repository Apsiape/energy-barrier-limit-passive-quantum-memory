import Barrier.ScheduleFinish
noncomputable section
open Matrix MeasureTheory Filter Topology NormedSpace
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
open TwoD TwoD.B
namespace Barrier.Block
open Propagation Schatten SquareTrace
set_option linter.unusedSectionVars false
variable {S : Type} [Fintype S] [DecidableEq S] {d : Sites S} {h : Interaction d}
variable {P Q X F : Finset S} {A B T V : Alg d} {a : Bounds} {β u v c b r t : ℝ}
variable {φ : Alg d →L[ℂ] ℂ} {n k : ℕ}

open Thermal Thermal.Band Thermal.Visible LightCone
variable {μ : Micro} {L : ℕ} {periodic : Bool} {loc : S → Point μ L}
variable {R : Finset S} {ℓ : S → ℕ} {w m : ℕ} {i l : Fin h.count}
variable {I J : Finset (Fin h.count)}

open Schedule
variable {M s : ℝ} {G : Alg d}

structure Ready (μ : Micro) (n w : ℕ) (s : ℝ) : Prop where
  wide : 2*⌊μ.r⌋₊ ≤ w
  space : μ.r < 20*(w:ℝ)
  low : 0 ≤ s
  high : 2*s ≤ 1
  disk : s+2*s*(2*w) ≤ Circuit.radius (uniformBounds μ)
  small : bill μ n w ≤ 1

theorem Ready.price_bound (q : Ready μ n w s) :
    price μ n w * Circuit.radius (uniformBounds μ) ≤ 1/2 := by
  have hs := q.small
  unfold bill at hs
  linarith [orderPrice_nn μ n w]

/-- The ordered estimate with a first factor independent of the translation u. -/
theorem first_factor (hh : Physical μ L periodic loc h R) (hl : Lipschitz periodic loc R ℓ)
    (q : Ready μ R.card w s) (hg : Supported d (below R ℓ (60*w))ᶜ G) (hG : G.IsHermitian)
    (hu : |u| ≤ windowSize μ*w) (ht : |t| ≤ windowSize μ*w) (hm : 0 ≤ M) :
    let X := below R ℓ (10*w)
    let Z := (below R ℓ (30*w))ᶜ
    let K := μ.β • energy h
    let H := Schatten.inside h μ.β Xᶜ
    let U := first h μ.β X Z t * (shifts H G s u t)ᴴ
    let D := flow (K+G) ((((1-2*s)*t:ℝ):ℂ)*Complex.I)
    let B := circuit hh hl q.wide
    Cost Z X M (inverseQ B s (u+t) * D * phase K s u - U) (2*bill μ R.card w) ∧
      Cost Z X M ((phase K s (u+t))ᴴ * D * phase K s u - U) (2*bill μ R.card w) := by
  intro X Z K H U D B
  let c := 2*price μ R.card w*Circuit.radius (uniformBounds μ)
  have hc : 0 ≤ c := mul_nonneg (mul_nonneg (by norm_num) (price_nn _ _ _))
    (Circuit.radius_pos _).le
  have hd (T : Alg d) (he : ProductBound (T-1) c) :
      Cost Z X M (T*(shifts K G s u t)ᴴ-U) (2*bill μ R.card w) :=
    (common_physical hh hl q.space hg hG q.low q.high hu ht hm he).mono
      (exp_charge hc (orderPrice_nn _ _ _) q.small)
  have hk : K.IsHermitian := energy_herm _ _
  constructor
  · have he := (disk hh hl q.wide q.price_bound (in_disk q.low q.disk hu ht)).1.distance
    have ha := hd _ he
    have hh' : inverseQ B s (u+t)*D*phase K s u =
      B.error (Circuit.point s (u+t)) * (shifts K G s u t)ᴴ := translated B hk hG s u t
    rw [hh']
    exact ha
  · have ht₀ : ProductBound ((1:Alg d)-1) c := by
      rw [sub_self]
      exact (bound_zero d).increase hc
    have ha := hd 1 ht₀
    rw [Matrix.one_mul,shifts_adj hk hG] at ha
    have he : (phase K s (u+t))ᴴ = flow K (((2*s*(u+t):ℝ):ℂ)*Complex.I) := by
      rw [phase,flow_adj hk]
      simp [map_ofNat]
    rw [he]
    exact ha

end Barrier.Block


