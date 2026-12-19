import Barrier.LocalTransport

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

open Complex.HadamardThreeLines
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]

open scoped ComplexConjugate
open TwoD.B
variable {d : Sites S} {P U : Finset S} {s : ℝ}

variable {h : Interaction d} {b : Bounds} {β : ℝ} {j : ℕ} {Q : Finset S}

theorem detached_empty (h : Interaction d) : detached h ∅ = h := by
  cases h
  simp [detached]

theorem layer_ball (l : Layers h ∅ Q j) {x : S} (he : x ∈ l.layer 0)
    {X : Alg d} (hx : Supported d {x} X) (β : ℝ) (n : ℕ) (hn : n < j) :
    (ad (β • energy h) ^ n) X = (ad (inside h β Q) ^ n) X := by
  obtain ⟨Z,rfl⟩ := hx
  have ht := layer_iterate l β n 0 (by omega) (Finset.singleton_subset_iff.mpr he)
    _ (embed_local _ Z)
  rwa [detached_empty] at ht

theorem site_approx (hh : Bounded b β h) (l : Layers h ∅ Q j)
    {x : S} (he : x ∈ l.layer 0) {X : Alg d} (hx : Supported d {x} X)
    (hn : ‖X‖ ≤ 1) {w : ℝ} (hw : 1 ≤ w)
    (ht : (2*w+1) * |s| * adCost b * 4 ≤ 1/2) (B : Alg d) :
    PathApprox B (β • energy h) (inside h β Q) s w (8 * (1/2:ℝ)^j) X := by
  have ha : |s| * adCost b * 2 ≤ 1/2 := by
    nlinarith [mul_le_mul_of_nonneg_right hw (mul_nonneg (abs_nonneg s) (adCost_pos b).le),
      mul_nonneg (abs_nonneg s) (adCost_pos b).le]
  intro z hz hi
  obtain ⟨Z,hZ⟩ := hx
  have hl : Localizes {x} X := by rw [hZ]; exact embed_local _ _
  refine (near_ball hh ha (internal_bound hh Q) (by simpa using b.hm) hl
    (layer_ball l he ⟨Z,hZ⟩ β) B hz (time_radius hz hi ht)).trans ?_
  exact mul_le_of_le_one_right (by positivity) hn

def lipCost (s M : ℝ) (D B F : Op A) :=
  (1 + (4 * |s| * ‖D‖ + 2*‖-CFC.log B - F‖)) * Real.exp M

theorem site_agreement (hh : Bounded b β h) (l : Layers h ∅ Q j)
    {x : S} (he : x ∈ l.layer 0) (hq : Q ⊆ P) (hu : P ⊆ U)
    (hk : Supported d U (β • energy h))
    {X B Y F : Alg d} (hx : Supported d {x} X) (hn : X ∈ unitary (Alg d))
    (hy : Supported d Pᶜ Y) (hf : Supported d Uᶜ F)
    (hb : IsStrictlyPositive B)
    (hg : B = boltz s (β • energy h) * Y * boltz s (β • energy h))
    {w : ℝ} (hw : 1 ≤ w) (hr : |s| ≤ s₀ b)
    (ht : (2*w+1) * |s| * adCost b * 4 ≤ 1/2)
    {δ : ℝ} (hd : 0 < δ) (hd' : δ ≤ 1/4)
    (hs : 16*(8*(1/2:ℝ)^j+(4*boundary h β Q * |s|)*Real.exp (-w))*Real.exp 2 ≤ δ^4)
    {z : ℂ} (hz : z ∈ vertical 0) :
    ‖fullPath B (β • energy h) s X z-X‖ ≤ 2*(8*(1/2:ℝ)^j) +
      (16*lipCost s (4*boundary h β Q * |s|) (inside h β Q) B F+12)*δ := by
  have := config_ne d
  let D := inside h β Q
  let R := outside h β Q
  let M := 4*boundary h β Q * |s|
  have hD := inside_support h β Q
  have hR := outside_support h β Q
  have hq' : Q ⊆ U := hq.trans hu
  have hye := support_mono hy (Finset.compl_subset_compl.mpr hq)
  have hfe := support_mono hf (Finset.compl_subset_compl.mpr hq')
  have hm : M/2 = 2*boundary h β Q * |s| := by unfold M; ring
  have ht' := cut_ratio hh Q hr
  have hM := boundary_nonneg h β Q
  have ha : EvolutionData B (β • energy h) D R F Y s M (lipCost s M D B F) := by
    refine ⟨hb,hg,energy_herm _ _,energy_herm _ _,commute_outside hD hR,
      (commute_outside hk hf).symm,(commute_outside hD hfe).symm,commute_outside hD hye,
      mul_nonneg (by positivity) (abs_nonneg _),by rw [hm]; exact ht'.1,by rw [hm]; exact ht'.2,
      ?_,?_⟩
    · exact le_mul_of_one_le_left (Real.exp_pos _).le (le_add_of_nonneg_right (by positivity))
    · exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (Real.exp_pos _).le
  have hxq := support_mono hx (Finset.singleton_subset_iff.mpr (l.mono (Nat.zero_le j) he |> l.stop))
  have hxq' := support_adj hxq
  have hnorm := (CStarRing.norm_of_mem_unitary hn).le
  exact ha.transport hn (commute_outside hxq hR).symm (commute_outside hxq hye)
    (commute_outside hxq hfe).symm (commute_outside hxq' hR).symm (commute_outside hxq' hye)
    hw (by positivity) (site_approx hh l he hx hnorm hw ht B)
    (site_approx hh l he (support_adj hx) (by rwa [Matrix.l2_opNorm_conjTranspose]) hw ht B)
    hd hd' hs hz

end Schatten
end Barrier

