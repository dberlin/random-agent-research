module

public import Parameters

@[expose] public section

/-! A sensitive edge charges two orientations of each ordered pair of conflicting
occurrences. Distinct coordinates cannot charge the same pair. -/

namespace LeakyCovers
open Finset
open scoped Classical
noncomputable section

variable {I G T : Type*} [Fintype I] [DecidableEq I] [Fintype T]
variable {a : T → Term I G} {w : T → ℝ} {f : Input I → G} {ρ A : ℝ}

def relevant (f : Input I → G) : Finset I :=
  univ.filter fun i => ∃ x y, f x ≠ f y ∧ ∀ j, j ≠ i → x j = y j

theorem relevant_nonempty {x y : Input I} (diff : f x ≠ f y) : (relevant f).Nonempty := by
  classical
  let D := fun z : Input I => univ.filter fun i => x i ≠ z i
  obtain ⟨z, hz, least⟩ := exists_min_image (univ.filter fun z => f x ≠ f z)
    (fun z => (D z).card) ⟨y, mem_filter.mpr ⟨mem_univ _, diff⟩⟩
  have ne := (mem_filter.mp hz).2
  obtain ⟨i, hi⟩ : ∃ i, x i ≠ z i := by
    by_contra! bad
    exact ne (congrArg f (funext bad))
  let u := Function.update z i (x i)
  have sub : D u ⊂ D z := by
    constructor
    · intro j hj
      by_cases e : j = i
      · simp [D, e, u] at hj
      · simpa [D, u, e] using hj
    · intro h
      have bad := h (show i ∈ D z from mem_filter.mpr ⟨mem_univ _, hi⟩)
      simp [D, u] at bad
  have eq : f x = f u := by
    by_contra bad
    exact (least u (mem_filter.mpr ⟨mem_univ _, bad⟩)).not_gt (card_lt_card sub)
  exact ⟨i, mem_filter.mpr ⟨mem_univ _, u, z, eq ▸ ne,
    fun j hj => Function.update_of_ne hj _ _⟩⟩

omit [Fintype I] [DecidableEq I] in
theorem Cover.one_le (h : Cover a w f ρ) (hA : ∑ t, w t ≤ A) : 1 ≤ A := by
  let x : Input I := fun _ => false
  exact (h.correct x).trans ((sum_le_sum_of_subset_of_nonneg (subset_univ _)
    (fun t _ _ => h.nonneg t)).trans hA)

private def conflictAt (a : T → Term I G) (p : T × T) (i : I) : Prop :=
  i ∈ (a p.1).bits ∧ i ∈ (a p.2).bits ∧ (a p.1).value i ≠ (a p.2).value i

private def charged (a : T → Term I G) (i : I) : Finset (T × T) :=
  univ.filter fun p => conflictAt a p i ∧ ∀ j, conflictAt a p j → j = i

private def through (a : T → Term I G) (f : Input I → G) (x : Input I) (i : I) :=
  (hits a x (f x)).filter fun t => i ∈ (a t).bits

omit [Fintype I] in
private theorem through_mass (h : Cover a w f ρ) {i : I} {x y : Input I}
    (ne : f x ≠ f y) (edge : ∀ j, j ≠ i → x j = y j) :
    1 - ρ ≤ ∑ t ∈ through a f x i, w t := by
  have sub : (hits a x (f x)).filter (fun t => i ∉ (a t).bits) ⊆ hits a y (f x) := by
    intro t ht
    obtain ⟨ht, hi⟩ := mem_filter.mp ht
    obtain ⟨hit, lab⟩ := mem_hits.mp ht
    refine mem_hits.mpr ⟨?_, lab⟩
    intro j hj
    exact (edge j (by rintro rfl; exact hi hj)).symm.trans (hit j hj)
  have bad := (sum_le_sum_of_subset_of_nonneg sub (fun t _ _ => h.nonneg t)).trans
    (h.wrong y (f x) ne)
  unfold through
  linarith [h.correct x, sum_filter_add_sum_filter_not (hits a x (f x))
    (fun t => i ∈ (a t).bits) w]

private theorem through_charged {i : I} {x y : Input I} (ne : f x ≠ f y)
    (edge : ∀ j, j ≠ i → x j = y j) :
    through a f x i ×ˢ through a f y i ⊆ charged a i := by
  rintro ⟨t, u⟩ hp
  obtain ⟨ht, hu⟩ := mem_product.mp hp
  obtain ⟨ht, hti⟩ := mem_filter.mp ht
  obtain ⟨hu, hui⟩ := mem_filter.mp hu
  have hx := (mem_hits.mp ht).1
  have hy := (mem_hits.mp hu).1
  refine mem_filter.mpr ⟨mem_univ _, ⟨hti, hui, ?_⟩, ?_⟩
  · intro eq
    apply ne
    apply congrArg f
    funext j
    by_cases e : j = i
    · subst j
      exact (hx i hti).trans (eq.trans (hy i hui).symm)
    · exact edge j e
  · rintro j ⟨htj, huj, hd⟩
    by_contra hj
    exact hd ((hx j htj).symm.trans ((edge j hj).trans (hy j huj)))

private theorem charge_mass (h : Cover a w f ρ) {i : I} (hi : i ∈ relevant f) :
    2 * (1 - ρ)^2 ≤ ∑ p ∈ charged a i, w p.1 * w p.2 := by
  obtain ⟨x, y, ne, edge⟩ := (mem_filter.mp hi).2
  have rev := fun j hj => (edge j hj).symm
  let X := through a f x i
  let Y := through a f y i
  have disj : Disjoint (X ×ˢ Y) (Y ×ˢ X) := by
    refine disjoint_left.mpr fun p hp hq => ne ?_
    have lx := (mem_hits.mp (mem_filter.mp (mem_product.mp hp).1).1).2
    have ly := (mem_hits.mp (mem_filter.mp (mem_product.mp hq).1).1).2
    exact lx.symm.trans ly
  have sub : (X ×ˢ Y) ∪ (Y ×ˢ X) ⊆ charged a i :=
    union_subset (through_charged ne edge) (through_charged ne.symm rev)
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg sub
    (fun p _ _ => mul_nonneg (h.nonneg p.1) (h.nonneg p.2)))
  have pos : 0 ≤ 1 - ρ := by linarith [h.leakage.2]
  have hx : 1 - ρ ≤ ∑ t ∈ X, w t := through_mass h ne edge
  have hy : 1 - ρ ≤ ∑ t ∈ Y, w t := through_mass h ne.symm rev
  rw [sum_union disj, sum_product, sum_product]
  simp only [← mul_sum, ← sum_mul]
  nlinarith [mul_le_mul hx hy pos (pos.trans hx)]

theorem relevant_weight (h : Cover a w f ρ) (hA : ∑ t, w t ≤ A) :
    (relevant f).card * (2 * (1 - ρ)^2) ≤ A^2 := by
  have disj : Set.PairwiseDisjoint (↑(relevant f)) (charged a) := by
    intro i _ j _ ne
    exact disjoint_left.mpr fun p hi hj =>
      ne ((mem_filter.mp hj).2.2 i (mem_filter.mp hi).2.1)
  calc
    _ = ∑ _i ∈ relevant f, 2 * (1 - ρ)^2 := by simp
    _ ≤ ∑ i ∈ relevant f, ∑ p ∈ charged a i, w p.1 * w p.2 :=
      sum_le_sum fun _ hi => charge_mass h hi
    _ = ∑ p ∈ (relevant f).biUnion (charged a), w p.1 * w p.2 := (sum_biUnion disj).symm
    _ ≤ ∑ p ∈ (univ : Finset T) ×ˢ (univ : Finset T), w p.1 * w p.2 :=
      sum_le_sum_of_subset_of_nonneg (by simp) fun p _ _ => mul_nonneg (h.nonneg _) (h.nonneg _)
    _ = (∑ t, w t)^2 := by rw [sum_product, sq]; simp only [← mul_sum, ← sum_mul]
    _ ≤ A^2 := pow_le_pow_left₀ (sum_nonneg fun t _ => h.nonneg t) hA _

theorem relevantBound (h : Cover a w f ρ) (hA : ∑ t, w t ≤ A) :
    ((relevant f).card : ℝ) ≤ 2*A^2 := by
  have gap : 1/2 ≤ 2*(1-ρ)^2 := by nlinarith [h.leakage.2]
  have lower := mul_le_mul_of_nonneg_left gap (Nat.cast_nonneg (α := ℝ) (relevant f).card)
  linarith [relevant_weight h hA]

end
end LeakyCovers
