module
public import FourUpperTags

@[expose] public section
namespace ThreePoint.Four
open Construction Finset
open scoped Classical
noncomputable section

variable {I : Type} (X : Rows I)

private theorem bit_norm (v : Row → Bool) (j : Row) : bit (norm v) j = (v j ^^ v 0) := by
  have h := (show ∀ k : Row, k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 by decide) j
  rcases h with rfl | rfl | rfl | rfl
  · exact (Bool.xor_self _).symm
  · rfl
  · rfl
  · rfl

private theorem occurs (i : I) (hv : tag X (input i) ≠ zero) : tag X (input i) ∈ types X [] :=
  mem_filter.mpr ⟨mem_univ _, hv, input i, .inr (.inl ⟨i, Signed.refl _⟩), rfl⟩

private theorem nzTag (t : Tag) (ht : t ∈ types X []) : t ≠ zero := (mem_filter.mp ht).2.1

private theorem represented (t : Tag) (ht : t ∈ types X []) : ∃ i, tag X (input i) = t := by
  obtain ⟨_, nz, f, af, rfl⟩ := mem_filter.mp ht
  rcases af with ⟨b, h⟩ | ⟨i, b, h⟩ | ⟨g, hg, _⟩
  · exact (nz (by simp [tag, norm, h, zero])).elim
  · have cancel (x y : Bool) : ((x ^^ b) ^^ (y ^^ b)) = (x ^^ y) := by
      cases x <;> cases y <;> cases b <;> rfl
    exact ⟨i, by simp only [tag, norm, h, cancel]⟩
  · cases hg

private def oriented (i : I) : Wire I := fun u =>
  u i ^^ (X 0 i ^^ phase (tag X (input i)))

private theorem oriented_row (i : I) (j : Row) :
    oriented X i (X j) = val (tag X (input i)) j := by
  unfold oriented Construction.val tag
  rw [bit_norm, Bool.xor_assoc]
  rfl

private theorem oriented_free (i : I) : Avail [] (oriented X i) :=
  .inr (.inl ⟨i, _, fun _ => rfl⟩)

private theorem fixed (i : I) (h : tag X (input i) = zero) (j : Row) : X j i = X 0 i := by
  apply (Bool.xor_left_inj (z := X 0 i ^^ phase (tag X (input i)))).mp
  change oriented X i (X j) = oriented X i (X 0)
  rw [oriented_row, oriented_row, h]
  have hz : ∀ k, val zero k = val zero 0 := by decide
  exact hz j

private theorem separation (inj : Function.Injective X) : Separates (types X []) := by
  intro j k ne
  obtain ⟨i, d⟩ := Function.ne_iff.mp (inj.ne ne)
  have hv : tag X (input i) ≠ zero := fun e => d ((fixed X i e j).trans (fixed X i e k).symm)
  refine ⟨_, occurs X i hv, ?_⟩
  rw [← oriented_row, ← oriented_row]
  exact fun e => d (Bool.xor_left_inj.mp e)

-- A common coordinate is one literal. A repeated type needs one comparison
-- with its representative, regardless of the signs of the two primaries.
private def agrees (w : Tag → Wire I) (i : I) : Wire I := fun u =>
  if tag X (input i) = zero then decide (u i = X 0 i)
  else decide (oriented X i u = w (tag X (input i)) u)

private def rest (w : Tag → Wire I) (S : Finset I) : Wire I := fun u =>
  decide (∀ i ∈ S, agrees X w i u = true)

private theorem extras (w : Tag → Wire I) (hw : ∀ t, Avail [] (w t)) (S : Finset I) :
    Checks (rest X w S) (S.card + (S.filter fun i => tag X (input i) ≠ zero).card) := by
  induction S using Finset.induction_on with
  | empty => exact .inl (by simp [rest])
  | @insert i S ni ih =>
    have eq : rest X w (insert i S) = fun u => rest X w S u && agrees X w i u := by
      funext u
      apply Bool.eq_iff_iff.mpr
      simp [rest, and_comm]
    rw [eq, card_insert_of_notMem ni, filter_insert]
    by_cases hv : tag X (input i) ≠ zero
    · have a : Checks (agrees X w i) 2 := by
        unfold agrees
        simp only [ite_eq_right hv]
        exact .inr ⟨_, combine (fun x y => decide (x = y))
          (free (oriented_free X i)) (free (hw _)), le_rfl⟩
      have hn : i ∉ S.filter (fun j => tag X (input j) ≠ zero) := fun h => ni (mem_filter.mp h).1
      rw [ite_eq_left hv, card_insert_of_notMem hn]
      exact (ih.join a).mono (by omega)
    · have a : Checks (agrees X w i) 1 := by
        unfold agrees
        simp only [ite_eq_left (not_not.mp hv)]
        refine .inr ⟨0, free (.inr (.inl ⟨i, !(X 0 i), fun u => ?_⟩)), le_rfl⟩
        change decide (u i = X 0 i) = (u i ^^ !(X 0 i))
        cases X 0 i <;> cases u i <;> rfl
      rw [ite_eq_right hv]
      exact (ih.join a).mono (by omega)

private theorem factor (r : Tag → I) (hr : ∀ t ∈ types X [], tag X (input (r t)) = t)
    [Fintype I] : indicator X = fun u =>
      test (fun t => oriented X (r t)) (types X []) u &&
      rest X (fun t => oriented X (r t)) (univ \ (types X []).image r) u := by
  funext u
  apply Bool.eq_iff_iff.mpr
  simp only [indicator, test, rest, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨j, rfl⟩
    refine ⟨⟨j, fun t ht => by rw [oriented_row, hr t ht]⟩, fun i _ => ?_⟩
    unfold agrees
    split
    · next e => exact decide_eq_true (fixed X i e j)
    · next e =>
      apply decide_eq_true
      simp only [oriented_row, hr _ (occurs X i e)]
  · rintro ⟨⟨j, hj⟩, h⟩
    refine ⟨j, ?_⟩
    funext i
    by_cases hi : i ∈ (types X []).image r
    · obtain ⟨t, ht, rfl⟩ := mem_image.mp hi
      have e : oriented X (r t) (X j) = oriented X (r t) u := by
        rw [oriented_row, hr t ht, hj t ht]
      exact Bool.xor_left_inj.mp e
    have e := h i (mem_sdiff.mpr ⟨mem_univ _, hi⟩)
    unfold agrees at e
    split at e
    · next eq => exact (fixed X i eq j).trans (of_decide_eq_true e).symm
    · next ne =>
      have d : oriented X i (X j) = oriented X i u := by
        exact (oriented_row X i j).trans ((hj _ (occurs X i ne)).symm.trans (of_decide_eq_true e).symm)
      exact Bool.xor_left_inj.mp d

/-- Four distinct accepting rows attain the signature price, including the
case of two free balanced coordinates and any number of common coordinates. -/
theorem upper [Fintype I] (X : Rows I) (inj : Function.Injective X) : Fits (indicator X) (price X) := by
  obtain ⟨i, _⟩ := Function.ne_iff.mp (inj.ne (show (0 : Row) ≠ 1 by decide))
  have pick : ∀ t, ∃ k, t ∈ types X [] → tag X (input k) = t := by
    intro t
    by_cases h : t ∈ types X []
    · obtain ⟨k, hk⟩ := represented X t h
      exact ⟨k, fun _ => hk⟩
    · exact ⟨i, fun ht => (h ht).elim⟩
  choose r hr using pick
  let T := types X []
  let S := T.image r
  have sub : T ⊆ allTags := by
    have nonzero : ∀ t : Tag, t ≠ zero → t ∈ allTags := by decide
    exact fun t ht => nonzero t (nzTag X t ht)
  have size : S.card = T.card := by
    apply card_image_of_injOn
    intro a ha b hb h
    exact (hr a ha).symm.trans (by rw [h, hr b hb])
  have var : S ⊆ spanCols X := by
    intro k hk
    obtain ⟨t, ht, rfl⟩ := mem_image.mp hk
    exact mem_filter.mpr ⟨mem_univ _, by rw [hr t ht]; exact nzTag X t ht⟩
  have eq : ((univ \ S).filter fun k => tag X (input k) ≠ zero) = spanCols X \ S := by
    ext k
    simp [spanCols, and_comm]
  have hc := canonical (fun t => oriented X (r t)) (fun t => oriented_free X (r t))
    (separation X inj) sub
  have he := extras X (fun t => oriented X (r t)) (fun t => oriented_free X (r t)) (univ \ S)
  have total := hc.join he
  have h := card_sdiff_add_card_eq_card (subset_univ S)
  rw [card_univ] at h
  have v := card_sdiff_add_card_eq_card var
  rw [eq] at total
  rw [factor X r hr]
  unfold price
  have count : 2 ≤ T.card := by
    have small : ∀ t : Tag, ∃ j k : Row, j ≠ k ∧ val t j = val t k := by decide
    have sep := separation X inj
    obtain ⟨t, ht, _⟩ := sep 0 1 (by decide)
    obtain ⟨j, k, ne, e⟩ := small t
    obtain ⟨s, hs, d⟩ := sep j k ne
    have diff : t ≠ s := by rintro rfl; exact d e
    have lo : {t, s} ⊆ T := insert_subset_iff.mpr ⟨ht, singleton_subset_iff.mpr hs⟩
    simpa [diff] using card_le_card lo
  rw [show Fintype.card I + (spanCols X).card + fee (types X []) - 5 =
    Fintype.card I + (spanCols X).card + fee T - 4 - 1 by unfold T; omega]
  apply Checks.finish
  apply total.mono
  change budget T + _ ≤ _
  unfold budget
  omega

#check upper
#print axioms upper
end
end ThreePoint.Four
