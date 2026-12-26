module

public import PachBalance
public import PachDomain
public import PachFrameTilt
public import PachIsotropy

/-! Joint choice of the normalized frame and all auxiliary color laws. -/

@[expose] public section

namespace PachSelection

open Finset Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {κ : ι → Type*}
  [∀ i, Fintype (κ i)]

/-- The closed product of the color simplices, including their boundary. -/
def frameLaws (κ : ι → Type*) [∀ i, Fintype (κ i)] : Set (∀ i, κ i → ℝ) :=
  {q | ∀ i, (∀ j, 0 ≤ q i j) ∧ ∑ j, q i j = 1}

omit [Fintype ι] [DecidableEq ι] in
theorem isCompact_frameLaws : IsCompact (frameLaws κ) := by
  let s (i : ι) : Set (κ i → ℝ) := {q | (∀ j, 0 ≤ q j) ∧ ∑ j, q j = 1}
  refine isCompact_pi_infinite (s := s) fun i => ?_
  refine IsCompact.of_isClosed_subset (isCompact_Icc : IsCompact (Set.Icc (0 : κ i → ℝ) 1)) ?_ ?_
  · have hc : IsClosed {q : κ i → ℝ | ∀ j, 0 ≤ q j} := by
      simp only [Set.ofPred_forall]
      exact isClosed_iInter fun j => isClosed_le continuous_const (continuous_apply j)
    exact hc.inter (isClosed_eq (continuous_finsetSum univ fun j _ => continuous_apply j)
      continuous_const)
  · intro q hq
    exact ⟨hq.1, fun j => (single_le_sum (fun j _ => hq.1 j) (mem_univ j)).trans_eq hq.2⟩

variable [∀ i, DecidableEq (κ i)]

/-- Sum over the other colors, with the specified index inserted. The fiber
contains exactly one representative per tuple of the other colors. -/
noncomputable def replacementMoment (q : ∀ i, κ i → ℝ) (X : ∀ i, κ i → ι → ℝ)
    (i : ι) (j : κ i) : ℝ :=
  ∑ J ∈ univ.filter (fun J : ∀ l, κ l => J i = j),
    (∏ l ∈ univ.erase i, q l (J l)) * (Matrix.of fun l => X l (J l)).det ^ 2

theorem frameWeight_fiber (q : ∀ i, κ i → ℝ) (X : ∀ i, κ i → ι → ℝ) (i : ι) (j : κ i) :
    (∑ J ∈ univ.filter (fun J : ∀ l, κ l => J i = j), frameWeight q X J) = q i j * replacementMoment q X i j := by
  rw [replacementMoment, Finset.mul_sum]
  refine sum_congr rfl fun J hJ => ?_
  rw [frameWeight, ← mul_prod_erase univ (fun l => q l (J l)) (mem_univ i),
    (mem_filter.mp hJ).2, mul_assoc]

omit [∀ i, DecidableEq (κ i)] in
/-- Resolve the entire trace normalization at a positive maximum. -/
private theorem frame_isotropy {V X : ∀ i, κ i → ι → ℝ} {q : ∀ i, κ i → ℝ}
    (hx : X ∈ closure (frameOrbit V)) (hu : ∀ i j, X i j ⬝ᵥ X i j = 1)
    (hq : q ∈ frameLaws κ) {J : ∀ i, κ i} (hw : 0 < frameWeight q X J)
    (hscale : ∀ Y ∈ closure (frameOrbit V), ∀ r ∈ frameLaws κ, ∀ c : ℝ, 0 < c →
      (∀ J, frameWeight r Y J = c * frameWeight q X J) → c ≤ 1) :
    (∑ i, frameMoment (q i) (X i)) = 1 := by
  obtain ⟨hS, hc, L, _, _, hmem, _, hprob, hweight⟩ :=
    exists_frame_normalization hx hu (fun i => (hq i).1) (fun i => (hq i).2) hw
  exact isotropy_of_normalization_max (fun i => frameMoment (q i) (X i))
    (fun i => frameMoment_psd (hq i).1 _) (fun i => frameMoment_trace (hq i).2 (hu i))
    rfl hS (hscale (frameAction L X) hmem _ hprob _ hc hweight)

private theorem frame_marginal {X : ∀ i, κ i → ι → ℝ} {p q : ∀ i, κ i → ℝ}
    (hs : ∀ i, ∑ j, p i j = 1) (hq : q ∈ frameLaws κ) (hpos : ∀ i j, 0 < q i j)
    (hw : ∀ J, 0 < frameWeight q X J)
    (hmax : ∀ r ∈ frameLaws κ,
      balancePhi (fun J : ∀ i, κ i => ∏ i, p i (J i)) (frameWeight r X) ≤
      balancePhi (fun J : ∀ i, κ i => ∏ i, p i (J i)) (frameWeight q X)) :
    ∀ i j, q i j * √(replacementMoment q X i j) ≤ p i j * √(∑ J, frameWeight q X J) := by
  let P := fun J : ∀ i, κ i => ∏ i, p i (J i)
  have hsum : ∑ J, P J = 1 := sum_frameProduct hs
  intro i j
  let A := univ.filter fun J : ∀ i, κ i => J i = j
  have hle : q i j ≤ 1 := (single_le_sum (fun a _ => (hq i).1 a) (mem_univ j)).trans_eq (hq i).2
  have hm : IsLocalMax (fun t => balancePhi P (eventTilt (frameWeight q X) A (q i j) t)) 0 := by
    refine Filter.Eventually.of_forall fun t => ?_
    obtain ⟨r, hr, he⟩ := exists_frameWeight_tilt X hq i j t
    change balancePhi P (eventTilt (frameWeight q X) A (q i j) t) ≤
      balancePhi P (eventTilt (frameWeight q X) A (q i j) 0)
    rw [eventTilt_zero, show eventTilt (frameWeight q X) A (q i j) t = _ from he.symm]
    exact hmax r hr
  have hbound := marginal_sqrt_le (p := P) (w := frameWeight q X) A hsum hw (hpos i j) hle hm (frameWeight_fiber q X i j)
  rw [show (∑ J ∈ A, P J) = p i j from sum_frameProduct_fiber hs i j] at hbound
  exact hbound

private theorem joint_maximum {E F J : Type*} [TopologicalSpace E] [TopologicalSpace F]
    [Fintype J] [Nonempty J] {p : J → ℝ} {S : Set E} {T : Set F} {W : F → E → J → ℝ}
    (hp : ∀ j, 0 < p j) (hs : ∑ j, p j = 1) (hS : IsCompact S) (hT : IsCompact T)
    (hc : Continuous (fun z : E × F => W z.2 z.1))
    (hn : ∀ q ∈ T, ∀ x j, 0 ≤ W q x j)
    {v : E} {r : F} (hv : v ∈ S) (hr : r ∈ T) (hinit : ∀ j, 0 < W r v j) :
    ∃ x ∈ S, ∃ q ∈ T, (∀ j, 0 < W q x j) ∧
      (∀ u ∈ T, balancePhi p (W u x) ≤ balancePhi p (W q x)) ∧
      ∀ y ∈ S, ∀ u ∈ T, ∀ c : ℝ, 0 < c → (∀ j, W u y j = c * W q x j) → c ≤ 1 := by
  obtain ⟨z, hz, hw, _, hm, hc'⟩ := exists_balancePhi_maxOn hp hs (hS.prod hT)
    hc.continuousOn (fun z h => hn z.2 h.2 z.1) ⟨(v, r), ⟨hv, hr⟩, hinit⟩
  exact ⟨z.1, hz.1, z.2, hz.2, hw, fun u hu => hm (show (z.1, u) ∈ S ×ˢ T from ⟨hz.1, hu⟩),
    fun y hy u hu => hc' (y, u) ⟨hy, hu⟩⟩

omit [∀ i, DecidableEq (κ i)] in
private theorem positive_frameLaw {X : ∀ i, κ i → ι → ℝ} {q : ∀ i, κ i → ℝ}
    (hq : q ∈ frameLaws κ) (hw : ∀ J, 0 < frameWeight q X J) (J₀ : ∀ i, κ i)
    (i : ι) (j : κ i) : 0 < q i j := by
  refine ((hq i).1 j).lt_of_ne fun hz => (hw (Function.update J₀ i j)).ne' ?_
  have he : q i (Function.update J₀ i j i) = 0 := by simpa using hz.symm
  rw [frameWeight, prod_eq_zero (mem_univ i) he, zero_mul]

/-- Compact balancing in §4.1. The same limiting frame and product law are
isotropic and satisfy the row comparison at *every* candidate index. No
stationarity, positivity of the optimum or determinant estimate is assumed. -/
theorem exists_balanced_frame [∀ i, Nonempty (κ i)]
    (V : ∀ i, κ i → ι → ℝ) (p : ∀ i, κ i → ℝ)
    (hV : ∀ i j, V i j ⬝ᵥ V i j = 1)
    (hd : ∀ J : ∀ i, κ i, (Matrix.of fun i => V i (J i)).det ≠ 0)
    (hp : ∀ i j, 0 < p i j) (hs : ∀ i, ∑ j, p i j = 1) :
    ∃ X ∈ closure (frameOrbit V), ∃ q ∈ frameLaws κ,
      (∀ i j, X i j ⬝ᵥ X i j = 1) ∧ (∀ i j, 0 < q i j) ∧
      (∀ J, 0 < frameWeight q X J) ∧ (∑ i, frameMoment (q i) (X i)) = 1 ∧
      ∀ i j, q i j * √(replacementMoment q X i j) ≤ p i j * √(∑ J, frameWeight q X J) := by
  let P := fun J : ∀ i, κ i => ∏ i, p i (J i)
  have hP (J : ∀ i, κ i) : 0 < P J := prod_pos fun i _ => hp i (J i)
  have hsum : ∑ J, P J = 1 := sum_frameProduct hs
  have hq₀ : p ∈ frameLaws κ := fun i => ⟨fun j => (hp i j).le, hs i⟩
  have hv : V ∈ closure (frameOrbit V) := subset_closure (self_mem_frameOrbit hV)
  have hw₀ (J : ∀ i, κ i) : 0 < frameWeight p V J :=
    mul_pos (hP J) (sq_pos_of_ne_zero (hd J))
  have hn (q) (hq : q ∈ frameLaws κ) (X : ∀ i, κ i → ι → ℝ) (J : ∀ i, κ i) :
      0 ≤ frameWeight q X J :=
    mul_nonneg (prod_nonneg fun i _ => (hq i).1 (J i)) (sq_nonneg _)
  obtain ⟨X, hx, q, hq, hw, hm, hc⟩ := joint_maximum (W := frameWeight) hP hsum
    (isCompact_closure_frameOrbit V) isCompact_frameLaws continuous_frameWeight hn hv hq₀ hw₀
  have hu := unit_of_mem_closure_frameOrbit hV hx
  let J₀ : ∀ i, κ i := fun i => Classical.choice inferInstance
  have hpos := positive_frameLaw hq hw J₀
  exact ⟨X, hx, q, hq, hu, hpos, hw, frame_isotropy hx hu hq (hw J₀) hc,
    frame_marginal hs hq hpos hw hm⟩

end PachSelection

end
