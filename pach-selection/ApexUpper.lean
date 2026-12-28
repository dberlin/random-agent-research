module

public import ApexSectionAll
public import PachUpper

@[expose] public section
namespace PachSelection
open MeasureTheory Finset Real ApexGap ApexSection

variable {k : ℕ}

/-- A lower bound for each of the translated corners cannot exceed the
regular vertex angle after division by the volume of the unit ball. -/
theorem apex_common_fraction (hk : 0 < k) (pl : 2 ≤ k → PrekopaLeindler k)
    (ft : 3 ≤ k → FejesToth (k-1)) (x : Fin (k+1) → PachPoint k) (p : PachPoint k)
    (hx : (ballAugment x).det ≠ 0) {b : ℝ}
    (h : ∀ i, b * ballKappa k ≤ ballConeVolume x i p) : b ≤ regularSolidAngle k := by
  have hk' := ballKappa_pos hk
  rcases le_total b 0 with hb | hb
  · exact hb.trans (regularSolidAngle_pos hk).le
  have hp := mul_nonneg hb hk'.le
  have hprod := prod_le_prod₀ (s := univ) (fun _ _ => hp) (fun i _ => h i)
  rw [prod_const,card_univ,Fintype.card_fin] at hprod
  have e := rpow_le_rpow (pow_nonneg hp (k+1)) hprod
    (by positivity : 0 ≤ (↑(k+1 : ℕ) : ℝ)⁻¹)
  rw [pow_rpow_inv_natCast hp (Nat.succ_ne_zero k)] at e
  have t := e.trans (ApexSection.apexProduct hk pl ft x p hx).1
  rw [mul_comm b] at t
  exact (mul_le_mul_iff_right₀ hk').mp t

/-- The corner frame of `PachUpper` works for a common point at any location.
Only a positive lower bound for the hulls is required for its nondegeneracy. -/
theorem corner_volume_regular (hk : 0 < k) (pl : 2 ≤ k → PrekopaLeindler k)
    (ft : 3 ≤ k → FejesToth (k-1)) (Y : Fin (k+1) → Finset (PachPoint k))
    (p : PachPoint k) (hball : ∀ i, ∀ z ∈ Y i, ‖z‖ ≤ 1)
    (hp : ∀ x : Fin (k+1) → PachPoint k, (∀ j, x j ∈ Y j) → p ∈ convexHull ℝ (Set.range x))
    {b : ℝ} (hb : 0 < b)
    (hvol : ∀ i, b * ballKappa k ≤ volume.real (convexHull ℝ (↑(Y i) : Set (PachPoint k)))) :
    b ≤ regularSolidAngle k := by
  have hfull (i) : (interior (convexHull ℝ (↑(Y i) : Set (PachPoint k)))).Nonempty := by
    by_contra hempty
    have hz := (convex_convexHull ℝ (↑(Y i) : Set (PachPoint k))).addHaar_frontier volume
    rw [frontier,Set.not_nonempty_iff_eq_empty.mp hempty,Set.sdiff_empty] at hz
    have hi := hvol i
    rw [measureReal_def,measure_mono_null subset_closure hz,ENNReal.toReal_zero] at hi
    exact (mul_pos hb (ballKappa_pos hk)).not_ge hi
  obtain ⟨a,ha,hli,hs⟩ := rainbow_corner_frame hk Y p hfull hp
  obtain ⟨x,hx,hw⟩ := upper_cone_basis hk a ha hli
  apply apex_common_fraction hk pl ft x p hx
  intro i
  unfold ballConeVolume
  refine (hvol i).trans (measureReal_mono ?_ ?_)
  · intro z hz
    have sub : (↑(Y i) : Set (PachPoint k)) ⊆ Metric.closedBall 0 1 := by
      intro y hy
      simpa [Metric.mem_closedBall] using hball i y hy
    refine ⟨convexHull_min sub (convex_closedBall _ _) hz,hw i p z ?_⟩
    intro j hj
    exact convexHull_min (s := (↑(Y i) : Set (PachPoint k)))
      (t := {y | a j p ≤ a j y}) (fun _ hy => hs j i hj.symm _ hy)
      (convex_halfSpace_ge (a j).isLinear _) hz
  · exact ((measure_mono Set.inter_subset_left).trans_lt
      (isCompact_closedBall (0 : PachPoint k) 1).measure_lt_top).ne

/-- The sample is a single finite set used for every color. Every selection
with a common rainbow point has some color of fraction at most `ρₖ + ε`. -/
theorem upper_sample_regular (hk : 0 < k) (pl : 2 ≤ k → PrekopaLeindler k)
    (ft : 3 ≤ k → FejesToth (k-1)) {ε : ℝ} (he : 0 < ε) :
    ∃ X : Finset (PachPoint k), X.Nonempty ∧ (∀ z ∈ X, ‖z‖ ≤ 1) ∧
    ∀ (Y : Fin (k+1) → Finset (PachPoint k)) (p : PachPoint k), (∀ i, Y i ⊆ X) →
      (∀ x : Fin (k+1) → PachPoint k, (∀ j, x j ∈ Y j) → p ∈ convexHull ℝ (Set.range x)) →
      ∃ i, ((Y i).card : ℝ) ≤ (regularSolidAngle k + ε) * X.card := by
  obtain ⟨X,hX,hball,hs⟩ := upper_sample hk he
  refine ⟨X,hX,hball,?_⟩
  intro Y p hY hp
  have hn : 0 < (X.card : ℝ) := Nat.cast_pos.mpr (card_pos.mpr hX)
  obtain ⟨i,_,hi⟩ := Finset.exists_min_image Finset.univ (fun j => (Y j).card) Finset.univ_nonempty
  refine ⟨i,?_⟩
  by_contra! lt
  have strict : regularSolidAngle k < (↑(Y i).card : ℝ)/X.card - ε :=
    (lt_sub_iff_add_lt).mpr ((lt_div_iff₀ hn).mpr lt)
  refine strict.not_ge (corner_volume_regular hk pl ft Y p (fun j z hz => hball z (hY j hz)) hp
    ((regularSolidAngle_pos hk).trans strict) ?_)
  intro j
  have le : ((Y i).card : ℝ) ≤ (Y j).card := Nat.cast_le.mpr (hi j (mem_univ j))
  exact (mul_le_mul_of_nonneg_right (sub_le_sub (div_le_div_of_nonneg_right le hn.le) (le_refl ε))
    (ballKappa_pos hk).le).trans (hs _ (hY j))

/-- The exact selection corollary of Theorem 10, with the two external
Euclidean inequalities only in dimensions where they are needed. -/
theorem selectionConstant_le_regularSolidAngle (hk : 0 < k) (pl : 2 ≤ k → PrekopaLeindler k)
    (ft : 3 ≤ k → FejesToth (k-1)) : selectionConstant k ≤ regularSolidAngle k := by
  refine selectionConstant_le (regularSolidAngle_pos hk).le ?_
  intro c _ hc
  by_contra! lt
  let ε := (c-regularSolidAngle k)/2
  have he : 0 < ε := half_pos (sub_pos.mpr lt)
  obtain ⟨X,hX,_,hs⟩ := upper_sample_regular hk pl ft he
  obtain ⟨Y,p,hY,hp⟩ := hc X.card (card_pos.mpr hX) (fun _ => X) (fun _ => rfl)
  obtain ⟨i,hi⟩ := hs Y p (fun j => (hY j).1) hp
  have hn : 0 < (X.card : ℝ) := Nat.cast_pos.mpr (card_pos.mpr hX)
  have h := (mul_le_mul_iff_left₀ hn).mp ((hY i).2.trans hi)
  unfold ε at h
  linarith

#check apex_common_fraction
#check corner_volume_regular
#check upper_sample_regular
#check selectionConstant_le_regularSolidAngle
#print axioms apex_common_fraction
#print axioms corner_volume_regular
#print axioms upper_sample_regular
#print axioms selectionConstant_le_regularSolidAngle

end PachSelection
