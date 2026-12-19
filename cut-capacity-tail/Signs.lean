module
public import TailModel
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Fintype.Prod

@[expose] public section
noncomputable section
namespace CutTail
open Finset

private theorem line_signatures {I J : Type} [Fintype I] [Fintype J]
    (u v : J → ℝ) (q : I → Point)
    (inj : ∀ x y, (∀ j, (q x).1 ≤ u j - v j * (q x).2 ↔
      (q y).1 ≤ u j - v j * (q y).2) → x = y) :
    Fintype.card I ≤ (Fintype.card J + 1)^2 := by
  classical
  let height (j : J) (t : ℝ) := u j - v j * t
  let above (o : Option J) (t : ℝ) (j : J) : Prop :=
    ∃ k, o = some k ∧ height k t ≤ height j t
  -- Project onto a lowest true line; none represents the all-false signature.
  have pivot (x : I) : ∃ o, ∀ j, (q x).1 ≤ height j (q x).2 ↔ above o (q x).2 j := by
    let s := univ.filter fun j => (q x).1 ≤ height j (q x).2
    by_cases hs : s.Nonempty
    · obtain ⟨k, hk, hmin⟩ := s.exists_min_image (fun j => height j (q x).2) hs
      refine ⟨some k, fun j => ?_⟩
      simp only [above, Option.some.injEq, exists_eq_left']
      exact ⟨fun hj => hmin j (mem_filter.mpr ⟨mem_univ j, hj⟩),
        fun h => ((mem_filter.mp hk).2).trans h⟩
    · refine ⟨none, fun j => ?_⟩
      simp only [above, reduceCtorEq, false_and, exists_false, iff_false]
      exact fun hj => hs ⟨j, mem_filter.mpr ⟨mem_univ j, hj⟩⟩
  choose base hbase using pivot
  -- Complement exactly the decreasing comparisons. The oriented sets are nested,
  -- even at ties, so their cardinalities recover the original comparisons.
  let rising (o : Option J) (j : J) : Prop := ∃ k, o = some k ∧ v j ≤ v k
  let marks (o : Option J) (t : ℝ) := univ.filter fun j => rising o j ↔ above o t j
  have mono (o : Option J) {s t : ℝ} (hst : s ≤ t) : marks o s ⊆ marks o t := by
    intro j hj
    simp only [marks, mem_filter, mem_univ, true_and] at hj ⊢
    cases o with
    | none => simp [rising, above]
    | some k =>
      simp only [rising, above, Option.some.injEq, exists_eq_left', height] at hj ⊢
      by_cases h : v j ≤ v k
      · have hs := hj.mp h
        exact iff_of_true h (by linarith [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr hst)])
      · have hs := mt hj.mpr h
        exact iff_of_false h (by
          linarith [mul_nonneg (sub_nonneg.mpr (le_of_not_ge h)) (sub_nonneg.mpr hst)])
  let rank (o : Option J) (t : ℝ) : Fin (Fintype.card J + 1) :=
    ⟨(marks o t).card, Nat.lt_succ_of_le (card_le_univ _)⟩
  let code (x : I) := (base x, rank (base x) (q x).2)
  have hinj : Function.Injective code := by
    intro x y h
    obtain ⟨hb, hr⟩ := Prod.mk.inj h
    rw [hb] at hr
    have hc : (marks (base y) (q x).2).card = (marks (base y) (q y).2).card :=
      congrArg Fin.val hr
    have he : marks (base y) (q x).2 = marks (base y) (q y).2 := by
      rcases le_total (q x).2 (q y).2 with hxy | hyx
      · exact eq_of_subset_of_card_le (mono _ hxy) hc.ge
      · exact (eq_of_subset_of_card_le (mono _ hyx) hc.le).symm
    apply inj x y
    intro j
    change (q x).1 ≤ height j (q x).2 ↔ (q y).1 ≤ height j (q y).2
    rw [hbase, hbase, hb]
    have hm := Finset.ext_iff.mp he j
    simp only [marks, mem_filter, mem_univ, true_and] at hm
    by_cases h : rising (base y) j
    · simpa [h] using hm
    · apply not_iff_not.mp
      simpa [h] using hm
  simpa [pow_two] using Fintype.card_le_of_injective code hinj

variable {V : Type} [Fintype V]

theorem signatures {I : Type} [Fintype I] (a r : V → ℝ) (ha : ∀ i, 0 < a i)
    (D : V → Finset ℝ) (q : I → Point)
    (inj : ∀ x y, (∀ i, ∀ d ∈ D i, price a r (q x) i ≤ d ↔ price a r (q y) i ≤ d) → x = y) :
    Fintype.card I ≤ ((∑ i, (D i).card) + 1)^2 := by
  let J := Σ i, ↥(D i)
  have hcard : Fintype.card J = ∑ i, (D i).card := by simp [J, Fintype.card_sigma]
  rw [← hcard]
  apply line_signatures (fun j : J => (j.2 : ℝ) / a j.1) (fun j => r j.1) q
  intro x y h
  apply inj x y
  intro i d hd
  simpa only [price, le_sub_iff_add_le, le_div_iff₀' (ha i)] using h ⟨i, d, hd⟩

end CutTail
