module

public import ProjectionGuard

@[expose] public section

/-!
# Interpolation on strict sign patterns

The residual of the proposed formula kills one Boolean cylinder on each
support: a guard on independent rows, an impossible cylinder otherwise.
Splitting cylinders one coordinate at a time then forces the residual to vanish.
-/

namespace ThresholdCounting.ProjectionGuard
noncomputable section
open Finset

variable {ι D : Type*} [Fintype D] {L : ι → D → ℝ} {b : ι → ℝ} {c : D → ℝ}

/-- Dependent rows cannot realize every strict pattern, for any offsets.
Otherwise the two patterns given by a dependence and its opposite produce
points whose displacement pairs strictly positively with the zero vector. -/
theorem impossible_pattern {I : Finset ι}
    (dep : ¬LinearIndependent ℝ (fun i : I => L i)) (b : ι → ℝ) :
    ∃ σ : ι → Bool, ∀ x : D → ℝ,
      ¬∀ i ∈ I, if σ i then b i < L i ⬝ᵥ x else L i ⬝ᵥ x < b i := by
  classical
  by_contra! hall
  apply dep
  refine Fintype.linearIndependent_iff.mpr fun a ha i => ?_
  by_contra hi
  let σ : ι → Bool := fun j => if hj : j ∈ I then decide (0 < a ⟨j, hj⟩) else false
  obtain ⟨x, hx⟩ := hall σ
  obtain ⟨y, hy⟩ := hall (fun j => !σ j)
  have pos (j : I) (hj : a j ≠ 0) : 0 < (a j • L j) ⬝ᵥ (x - y) := by
    have px := hx j j.property
    have py := hy j j.property
    rw [smul_dotProduct, smul_eq_mul, dotProduct_sub]
    rcases lt_or_gt_of_ne hj with hneg | hpos
    · simp [σ, j.property, hneg.not_gt] at px py
      exact mul_pos_of_neg_of_neg hneg (sub_neg.mpr (px.trans py))
    · simp [σ, j.property, hpos] at px py
      exact mul_pos hpos (sub_pos.mpr (py.trans px))
  have h : 0 < (∑ j : I, a j • L j) ⬝ᵥ (x - y) := by
    rw [sum_dotProduct]
    refine sum_pos' (fun j _ => ?_) ⟨i, mem_univ i, pos i hi⟩
    by_cases hj : a j = 0
    · simp [hj]
    · exact (pos j hj).le
  rw [ha, zero_dotProduct] at h
  exact lt_irrefl _ h

private def cylinder (I : Finset ι) (σ u : ι → Bool) : ℝ :=
  if ∀ i ∈ I, u i = σ i then 1 else 0

private theorem cylinder_congr {I : Finset ι} {v w : ι → Bool}
    (he : ∀ i ∈ I, v i = w i) : cylinder I v = cylinder I w := by
  funext u
  have same : (∀ j ∈ I, u j = v j) ↔ (∀ j ∈ I, u j = w j) := by
    exact forall_congr' fun j => forall_congr' fun hj => by rw [he j hj]
  exact ite_congr (propext same) (fun _ => rfl) (fun _ => rfl)

variable [DecidableEq ι]

private theorem cylinder_split {I : Finset ι} {i : ι} (hi : i ∈ I)
    {v w : ι → Bool} (hne : v i ≠ w i) (he : ∀ j, j ≠ i → v j = w j) :
    cylinder I v + cylinder I w = cylinder (I.erase i) w := by
  funext u
  have splitAt (z : ι → Bool) : (∀ j ∈ I, u j = z j) ↔
      u i = z i ∧ ∀ j ∈ I.erase i, u j = z j := by
    rw [← forall_mem_insert i (I.erase i) (fun j => u j = z j), insert_erase hi]
  have same : (∀ j ∈ I.erase i, u j = v j) ↔ (∀ j ∈ I.erase i, u j = w j) := by
    exact forall_congr' fun j => forall_congr' fun hj => by rw [he j (mem_erase.mp hj).1]
  simp only [Pi.add_apply, cylinder]
  by_cases h : ∀ j ∈ I.erase i, u j = w j
  · rw [ite_eq_left h]
    rcases Bool.eq_or_eq_not (u i) (w i) with hit | miss
    · rw [ite_eq_left ((splitAt w).mpr ⟨hit, h⟩),
        ite_eq_right (fun hv => hne (((splitAt v).mp hv).1.symm.trans hit)), zero_add]
    · rw [ite_eq_right (fun hw => Bool.eq_not_iff.mp miss ((splitAt w).mp hw).1),
        ite_eq_left ((splitAt v).mpr ⟨miss.trans (Bool.eq_not_of_ne hne).symm, same.mpr h⟩),
        add_zero]
  · rw [ite_eq_right h, ite_eq_right (fun hw => h ((splitAt w).mp hw).2),
      ite_eq_right (fun hv => h (same.mp ((splitAt v).mp hv).2)), add_zero]

variable [Fintype ι]

/-- A linear functional killing one cylinder per support kills every function.
The outer induction removes a coordinate; the inner one changes the initial
cylinder's answers to the requested answers, one at a time. -/
private theorem vanish_of_cylinders (R : ((ι → Bool) → ℝ) →ₗ[ℝ] ℝ)
    (seed : ∀ I : Finset ι, ∃ σ, R (cylinder I σ) = 0) (f : (ι → Bool) → ℝ) : R f = 0 := by
  have vanish (I : Finset ι) (σ : ι → Bool) : R (cylinder I σ) = 0 := by
    induction I using Finset.strongInductionOn generalizing σ with
    | _ I ih =>
      obtain ⟨v, hv⟩ := seed I
      let w (S : Finset ι) (j : ι) := if j ∈ S then σ j else v j
      have step (S : Finset ι) : R (cylinder I (w S)) = 0 := by
        induction S using Finset.induction_on with
        | empty => simpa [w] using hv
        | @insert i S _ prev =>
          have he (j : ι) (hj : j ≠ i) : w (insert i S) j = w S j := by simp [w, hj]
          by_cases h : i ∈ I ∧ w (insert i S) i ≠ w S i
          · have eq := congrArg R (cylinder_split h.1 h.2 he)
            rwa [map_add, prev, add_zero, ih _ (erase_ssubset h.1)] at eq
          · have same : ∀ j ∈ I, w (insert i S) j = w S j := by
              intro j hj
              by_cases hji : j = i
              · subst j
                exact not_ne_iff.mp (fun hn => h ⟨hj, hn⟩)
              · exact he j hji
            rwa [cylinder_congr same]
      simpa [w] using step univ
  have expand : f = ∑ σ : ι → Bool, f σ • cylinder univ σ := by
    funext u
    simp [Pi.smul_apply, cylinder, ← funext_iff]
  rw [expand, map_sum]
  exact sum_eq_zero fun σ _ => by rw [map_smul, vanish, smul_zero]

/-- Supports in the interpolation sum, including the empty support. -/
abbrev IndependentSet (L : ι → D → ℝ) :=
  {I : Finset ι // LinearIndependent ℝ (fun i : I => L i)}

open scoped Classical in
/-- Exact scalar interpolation at every strictly realized pattern. Only the
chosen projections need be generic; no assumption about dependent sets or
which sign patterns they omit is required. -/
theorem interpolation
    (p : ∀ I : Finset ι, LinearIndependent ℝ (fun i : I => L i) → Projection L b c I)
    (hoff : ∀ I hI, (p I hI).OffSet)
    (u : ι → Bool) (x : D → ℝ) (hx : ∀ i, if u i then b i < L i ⬝ᵥ x else L i ⬝ᵥ x < b i)
    (f : (ι → Bool) → ℝ) :
    f u = ∑ I : IndependentSet L, (p I.val I.property).guard u *
      (p I.val I.property).difference f := by
  let q (I : IndependentSet L) := p I.val I.property
  let ev (v : ι → Bool) : ((ι → Bool) → ℝ) →ₗ[ℝ] ℝ := LinearMap.proj v
  let R : ((ι → Bool) → ℝ) →ₗ[ℝ] ℝ := ev u - ∑ I : IndependentSet L,
    (q I).guard u • ∑ η : I.val → Bool, (q I).weight η • ev ((q I).patch η)
  have applyR (g : (ι → Bool) → ℝ) : R g = g u -
      ∑ I : IndependentSet L, (q I).guard u * (q I).difference g := by
    simp only [R, ev, LinearMap.sub_apply, LinearMap.proj_apply, LinearMap.sum_apply,
      LinearMap.smul_apply, smul_eq_mul, Projection.difference]
  apply sub_eq_zero.mp
  change f u - ∑ I : IndependentSet L, (q I).guard u * (q I).difference f = 0
  rw [← applyR]
  refine vanish_of_cylinders R (fun J => ?_) f
  by_cases ind : LinearIndependent ℝ (fun j : J => L j)
  · let K : IndependentSet L := ⟨J, ind⟩
    refine ⟨(q K).orientation, ?_⟩
    change R (q K).guard = 0
    rw [applyR, sum_eq_single_of_mem K (mem_univ K)]
    · rw [(q K).difference_guard (q K) ind (hoff J ind), ite_eq_left rfl, mul_one, sub_self]
    · intro I _ hne
      rw [(q I).difference_guard (q K) I.property (hoff _ _),
        ite_eq_right (fun h => hne (Subtype.ext h)), mul_zero]
  · obtain ⟨σ, impossible⟩ := impossible_pattern ind b
    have miss (v : ι → Bool) (y : D → ℝ)
        (hy : ∀ j, if v j then b j < L j ⬝ᵥ y else L j ⬝ᵥ y < b j) : cylinder J σ v = 0 := by
      refine ite_eq_right fun he => impossible y fun j hj => ?_
      rw [← he j hj]
      exact hy j
    refine ⟨σ, ?_⟩
    rw [applyR, miss u x hx, sum_eq_zero, sub_zero]
    intro I _
    apply mul_eq_zero_of_right
    refine sum_eq_zero fun η _ => ?_
    obtain ⟨v, hv⟩ := (q I).patch_realized I.property (hoff _ _) η
    obtain ⟨t, ht⟩ := hv.exists
    rw [miss _ ((q I).point + t • v) ht, mul_zero]

open scoped Classical in
/-- At a point off the hyperplanes, the uniform genericity hypothesis alone
suffices: choose the projections supplied by the independent Gram systems. -/
theorem interpolation_at
    (hoff : ∀ I : Finset ι, LinearIndependent ℝ (fun i : I => L i) →
      ∀ p : Projection L b c I, p.OffSet)
    (x : D → ℝ) (hx : ∀ i, L i ⬝ᵥ x ≠ b i) (f : (ι → Bool) → ℝ) :
    let u : ι → Bool := fun i => decide (b i < L i ⬝ᵥ x)
    f u = ∑ I : IndependentSet L,
      let p := Classical.choice (projection_exists I.property b c)
      p.guard u * p.difference f := by
  refine interpolation (fun _ hI => Classical.choice (projection_exists hI b c))
    (fun I hI => hoff I hI _) _ x ?_ f
  intro i
  rcases lt_or_gt_of_ne (hx i) with h | h
  · simp [h.not_gt, h]
  · simp [h]

end
end ThresholdCounting.ProjectionGuard
