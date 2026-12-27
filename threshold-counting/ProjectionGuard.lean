module

public import Basic
public import Mathlib.LinearAlgebra.Matrix.DotProduct

@[expose] public section

/-!
# Projection guards for the signed threshold reduction

The centre is arbitrary. The projection equations suffice for the negative
squared-distance identity, and independence supplies their solvability. The
alternating difference ranges over actual Boolean assignments on the selected
rows; it does not assume that an evaluation functional is dual to the guards.
-/

namespace ThresholdCounting.ProjectionGuard
noncomputable section
open Finset

variable {ι D : Type*} [Fintype D]

/-- Only the multipliers indexed by `I` are used. -/
structure Projection (L : ι → D → ℝ) (b : ι → ℝ) (c : D → ℝ) (I : Finset ι) where
  point : D → ℝ
  coeff : ι → ℝ
  normal : point - c = ∑ i ∈ I, coeff i • L i
  onRow : ∀ i ∈ I, L i ⬝ᵥ point = b i

variable {L : ι → D → ℝ} {b : ι → ℝ} {c : D → ℝ} {I J : Finset ι}

/-- Solve the Gram equations on the selected rows, including the empty set. -/
theorem projection_exists (ind : LinearIndependent ℝ (fun i : I => L i))
    (b : ι → ℝ) (c : D → ℝ) : Nonempty (Projection L b c I) := by
  classical
  let gram : (I → ℝ) →ₗ[ℝ] (I → ℝ) := {
    toFun := fun a i => L i ⬝ᵥ (∑ j : I, a j • L j)
    map_add' := by
      intro a d
      ext i
      simp only [Pi.add_apply, add_smul, sum_add_distrib, dotProduct_add]
    map_smul' := by
      intro r a
      ext i
      simp only [Pi.smul_apply, RingHom.id_apply, smul_eq_mul, mul_smul,
        ← smul_sum, dotProduct_smul] }
  have inj : Function.Injective gram := by
    apply LinearMap.ker_eq_bot.mp
    refine LinearMap.ker_eq_bot'.mpr fun a ha => ?_
    have hz : (∑ j : I, a j • L j) = 0 := by
      apply dotProduct_self_eq_zero.mp
      rw [sum_dotProduct]
      refine sum_eq_zero fun i _ => ?_
      rw [smul_dotProduct]
      change a i • gram a i = 0
      rw [ha, Pi.zero_apply, smul_zero]
    exact funext (Fintype.linearIndependent_iff.mp ind a hz)
  obtain ⟨a, ha⟩ := LinearMap.surjective_of_injective inj (fun i => b i - L i ⬝ᵥ c)
  let w : ι → ℝ := fun i => if h : i ∈ I then a ⟨i, h⟩ else 0
  refine ⟨⟨c + ∑ j : I, a j • L j, w, ?_, ?_⟩⟩
  · rw [add_sub_cancel_left, ← sum_coe_sort I (fun i => w i • L i)]
    exact sum_congr rfl fun i _ => by simp [w, i.property]
  · intro i hi
    rw [dotProduct_add]
    change L i ⬝ᵥ c + gram a ⟨i, hi⟩ = b i
    rw [ha]
    exact add_sub_cancel _ _

namespace Projection

variable (p : Projection L b c I) (q : Projection L b c J)

/-- No unselected hyperplane passes through the projected point. -/
def OffSet : Prop := ∀ i ∉ I, L i ⬝ᵥ p.point ≠ b i

/-- Pair the projection equation with the displacement to any test point. -/
theorem weighted_slack (y : D → ℝ) :
    ∑ i ∈ I, p.coeff i * (L i ⬝ᵥ y - b i) = (p.point - c) ⬝ᵥ (y - p.point) := by
  rw [p.normal, sum_dotProduct]
  refine sum_congr rfl fun i hi => ?_
  rw [smul_dotProduct, smul_eq_mul, dotProduct_sub, p.onRow i hi]

variable [DecidableEq ι]

/-- Only the new constraints contribute, since both points lie on the old ones. -/
theorem nested_slack (h : I ⊆ J) :
    ∑ j ∈ J \ I, q.coeff j * (L j ⬝ᵥ p.point - b j) =
      -((p.point - q.point) ⬝ᵥ (p.point - q.point)) := by
  have zero (w : ι → ℝ) : ∑ i ∈ I, w i * (L i ⬝ᵥ p.point - b i) = 0 := by
    exact sum_eq_zero fun i hi => by rw [p.onRow i hi, sub_self, mul_zero]
  have orth := p.weighted_slack q.point
  rw [sum_eq_zero (fun i hi => by rw [q.onRow i (h hi), sub_self, mul_zero]),
    dotProduct_sub] at orth
  rw [← add_zero (∑ j ∈ J \ I, _), ← zero q.coeff, sum_sdiff h, q.weighted_slack,
    sub_dotProduct, sub_dotProduct, dotProduct_sub, dotProduct_sub, dotProduct_sub]
  rw [sub_dotProduct, sub_dotProduct] at orth
  linarith

theorem nested_slack_neg (h : I ⊂ J) (hoff : p.OffSet) :
    ∑ j ∈ J \ I, q.coeff j * (L j ⬝ᵥ p.point - b j) < 0 := by
  obtain ⟨j, hj, hj'⟩ := exists_of_ssubset h
  have hne : p.point ≠ q.point := fun he => hoff j hj' (he.symm ▸ q.onRow j hj)
  rw [p.nested_slack q h.1, neg_lt_zero]
  refine lt_of_le_of_ne ?_ (Ne.symm (mt dotProduct_self_eq_zero.mp (sub_ne_zero.mpr hne)))
  exact sum_nonneg fun _ _ => mul_self_nonneg _

/-- Genericity at the one-row deletions already rules out zero multipliers. -/
theorem coeff_ne_zero {i : ι} (hi : i ∈ I) (r : Projection L b c (I.erase i))
    (hoff : r.OffSet) : p.coeff i ≠ 0 := by
  have hneg := r.nested_slack_neg p (erase_ssubset hi) hoff
  rw [sdiff_erase_self hi, sum_singleton] at hneg
  intro he
  rw [he, zero_mul] at hneg
  exact lt_irrefl _ hneg

/-- The sign of the multiplier selects the required Boolean answer. -/
def orientation (i : ι) : Bool := decide (0 < p.coeff i)

def answer (i : ι) : Bool := decide (b i < L i ⬝ᵥ p.point)

theorem failing_extra_guard (h : I ⊂ J) (hoff : p.OffSet) :
    ∃ j ∈ J \ I, p.answer j ≠ q.orientation j := by
  have hneg := p.nested_slack_neg q h hoff
  obtain ⟨j, hj, hlt⟩ := exists_lt_of_sum_lt (g := fun _ => (0 : ℝ)) (by simpa using hneg)
  refine ⟨j, hj, ?_⟩
  rcases mul_neg_iff.mp hlt with ⟨hpos, hlt⟩ | ⟨hlt, hpos⟩
  · simp [answer, orientation, hpos, (sub_neg.mp hlt).not_gt]
  · simp [answer, orientation, hlt.not_gt, sub_pos.mp hpos]

/-- For equal selected sets even separately supplied projections orient the
same guards: the projection point is unique, then so are the coefficients. -/
theorem coeff_unique (p' : Projection L b c I)
    (ind : LinearIndependent ℝ (fun i : I => L i)) :
    ∀ i ∈ I, p.coeff i = p'.coeff i := by
  have hz := p.nested_slack p' (Subset.refl I)
  have he : p.point = p'.point := by
    apply sub_eq_zero.mp
    apply dotProduct_self_eq_zero.mp
    have hempty : I \ I = ∅ := by simp
    simpa only [hempty, sum_empty, neg_eq_zero] using hz.symm
  have hdiff : ∑ i : I, (p.coeff i - p'.coeff i) • L i = 0 := by
    simp only [sub_smul, sum_sub_distrib]
    rw [sum_coe_sort I (fun i => p.coeff i • L i),
      sum_coe_sort I (fun i => p'.coeff i • L i), ← p.normal, ← p'.normal, he, sub_self]
  intro i hi
  exact sub_eq_zero.mp (Fintype.linearIndependent_iff.mp ind
    (fun j => p.coeff j - p'.coeff j) hdiff ⟨i, hi⟩)

/-- Indicator of all the selected orientations. -/
def guard (u : ι → Bool) : ℝ := if ∀ i ∈ I, u i = p.orientation i then 1 else 0

/-- Replace exactly the selected answers; all others come from the projection. -/
def patch (η : I → Bool) (i : ι) : Bool := if h : i ∈ I then η ⟨i, h⟩ else p.answer i

open Filter Topology in
/-- Every patched pattern is attained off all hyperplanes, arbitrarily close
to the projection, on a ray solving the prescribed selected signs. -/
theorem patch_realized [Finite ι] (ind : LinearIndependent ℝ (fun i : I => L i))
    (hoff : p.OffSet) (η : I → Bool) :
    ∃ v : D → ℝ, ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ i,
      if p.patch η i then b i < L i ⬝ᵥ (p.point + t • v)
      else L i ⬝ᵥ (p.point + t • v) < b i := by
  obtain ⟨r⟩ := projection_exists ind (fun i => if p.patch η i then 1 else -1) 0
  refine ⟨r.point, eventually_all.mpr fun i => ?_⟩
  by_cases hi : i ∈ I
  · have hpos : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
    refine hpos.mono fun t ht => ?_
    rw [dotProduct_add, dotProduct_smul, smul_eq_mul, p.onRow i hi, r.onRow i hi]
    cases p.patch η i <;> simp [ht]
  · have lim : Tendsto (fun t : ℝ => L i ⬝ᵥ (p.point + t • r.point)) (𝓝[>] 0)
        (𝓝 (L i ⬝ᵥ p.point)) := by
      apply tendsto_nhdsWithin_of_tendsto_nhds
      have tid : Tendsto (fun t : ℝ => t) (𝓝 0) (𝓝 0) := Filter.tendsto_id
      simpa only [dotProduct_add, dotProduct_smul, smul_eq_mul, zero_mul, add_zero] using
        (tendsto_const_nhds (x := L i ⬝ᵥ p.point)).add
          (tid.mul (tendsto_const_nhds (x := L i ⬝ᵥ r.point)))
    rcases lt_or_gt_of_ne (hoff i hi) with hlt | hgt
    · simpa [patch, hi, answer, hlt.not_gt] using lim.eventually (eventually_lt_nhds hlt)
    · simpa [patch, hi, answer, hgt] using lim.eventually (eventually_gt_nhds hgt)

def weight (η : I → Bool) : ℝ := ∏ i : I, if η i = p.orientation i then 1 else -1

def difference (f : (ι → Bool) → ℝ) : ℝ := ∑ η : I → Bool, p.weight η * f (p.patch η)

private def flip (i : I) (η : I → Bool) := Function.update η i (!η i)

private theorem weight_flip (i : I) (η : I → Bool) :
    p.weight (flip i η) = -p.weight η := by
  unfold weight
  rw [← prod_erase_mul _ _ (mem_univ i), ← prod_erase_mul _
    (fun j : I => if η j = p.orientation j then (1 : ℝ) else -1) (mem_univ i)]
  have rest : ∏ j ∈ univ.erase i, (if flip i η j = p.orientation j then (1 : ℝ) else -1) =
      ∏ j ∈ univ.erase i, (if η j = p.orientation j then (1 : ℝ) else -1) := by
    exact prod_congr rfl fun j hj => by rw [flip, Function.update_of_ne (mem_erase.mp hj).1]
  rw [rest, flip]
  simp only [Function.update_self]
  cases η i <;> cases p.orientation i <;> simp

/-- Cancellation by pairing assignments that differ at one unread row. -/
theorem difference_unread (i : I) (f : (ι → Bool) → ℝ)
    (hf : ∀ u v, (∀ j, j ≠ i.val → u j = v j) → f u = f v) : p.difference f = 0 := by
  refine sum_involution (fun η _ => flip i η) ?_ ?_ (fun _ _ => mem_univ _) ?_
  · intro η _
    have he : f (p.patch (flip i η)) = f (p.patch η) := by
      refine hf _ _ fun j hj => ?_
      by_cases h : j ∈ I
      · have hn : (⟨j, h⟩ : I) ≠ i := fun hji => hj (congrArg Subtype.val hji)
        simp [patch, h, flip, hn]
      · simp [patch, h]
    rw [p.weight_flip, he, neg_mul, add_neg_cancel]
  · intro η _ _ he
    have := congrFun he i
    simp [flip] at this
  · intro η _
    simp [flip, Function.update_eq_self]

private theorem difference_self (p' : Projection L b c I)
    (ind : LinearIndependent ℝ (fun i : I => L i)) : p.difference p'.guard = 1 := by
  let σ : I → Bool := fun i => p.orientation i
  have same (i : ι) (hi : i ∈ I) : p.orientation i = p'.orientation i := by
    simp only [orientation, p.coeff_unique p' ind i hi]
  unfold difference
  rw [sum_eq_single σ]
  · have hit : ∀ i ∈ I, p.patch σ i = p'.orientation i := by
      intro i hi
      simp [patch, σ, hi, same i hi]
    rw [guard, ite_eq_left hit]
    simp [weight, σ]
  · intro η _ hne
    have miss : ¬∀ i ∈ I, p.patch η i = p'.orientation i := by
      intro h
      apply hne
      funext i
      simpa [patch, i.property, σ, ← same i i.property] using h i i.property
    simp [guard, miss]
  · simp

/-- Kronecker duality for the actual alternating differences and projection
indicators. No finiteness of the ambient row type is needed. -/
theorem difference_guard (ind : LinearIndependent ℝ (fun i : I => L i))
    (hoff : p.OffSet) : p.difference q.guard = if I = J then 1 else 0 := by
  split
  · next he => subst J; exact p.difference_self q ind
  · next hne =>
      by_cases h : I ⊆ J
      · obtain ⟨j, hj, hfail⟩ := p.failing_extra_guard q
          (Finset.ssubset_iff_subset_ne.mpr ⟨h, hne⟩) hoff
        obtain ⟨hjJ, hjI⟩ := mem_sdiff.mp hj
        refine sum_eq_zero fun η _ => ?_
        have miss : ¬∀ i ∈ J, p.patch η i = q.orientation i := by
          intro hg
          exact hfail (by simpa [patch, hjI] using hg j hjJ)
        simp [guard, miss]
      · obtain ⟨i, hi, hi'⟩ := not_subset.mp h
        refine p.difference_unread ⟨i, hi⟩ q.guard fun u v huv => ?_
        have he : (∀ j ∈ J, u j = q.orientation j) ↔ ∀ j ∈ J, v j = q.orientation j := by
          refine forall_congr' fun j => forall_congr' fun hj => ?_
          rw [huv j (by rintro rfl; exact hi' hj)]
        simp only [guard, he]

end Projection
end
end ThresholdCounting.ProjectionGuard
