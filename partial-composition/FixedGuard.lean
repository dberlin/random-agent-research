module
public import FixedRead

@[expose] public section
namespace PartialComposition.Secret.Linear

/-- Guard group zero in every slot and all groups in the fixed slots. A competing
    support must hit group zero, so it cannot use any slot outside the fixed ones. -/
theorem guard_exists {N : ℕ} (large : 16 ≤ depth N) (v : Valid N) :
    ∃ S : Finset (Fin N),
      S.card ≤ N / (2 * groups N) + alphabet 4 * groups N ^ (plan N).length ∧
      ∀ c : Choices N (plan N), Fixed N (plan N) c →
        (∀ i : Fin N, supportInput v c i = true → i ∈ S) ∧
        ∀ x : Cube (Fin N), (∀ i ∈ S, x i = supportInput v c i) →
        ∀ b : Choices N (plan N),
          (∀ p, ∃ i : Fin N, keyAt v (plan N) b p = i.val ∧ x i = true) →
          ∀ p, ∃ q, keyAt v (plan N) b p = keyAt v (plan N) c q := by
  obtain ⟨_, _, head, _, chain, total, _⟩ := plan_spec large
  generalize plan N = l at head chain total ⊢
  cases l with
  | nil => contradiction
  | cons t l =>
    simp only [List.head?_cons, Option.some.injEq] at head
    subst t
    have cap := (final_bounds large chain total).1
    let r := weight (bits N) l
    change 2 * (groups N * alphabet 4 * r) ≤ N at cap
    have fit : r * (groups N * alphabet 4) ≤ N := by
      rw [mul_comm]
      exact (Nat.le_mul_of_pos_left _ (by decide : 0 < 2)).trans cap
    let zero : Group N := ⟨0, by unfold groups; positivity⟩
    let addr (s : Fin r) (j : Group N) (a : Letter 4) : Fin N :=
      Fin.castLE fit (flatten N 4 r ((s, ()), j, a))
    let first := Finset.univ.image fun z : Fin r × Letter 4 => addr z.1 zero z.2
    let active := Finset.univ.image fun z : Fin (groups N ^ l.length) × Group N × Letter 4 =>
      addr (Fin.castLE (slot_capacity N l) z.1) z.2.1 z.2.2
    refine ⟨first ∪ active, ?_, ?_⟩
    · apply (Finset.card_union_le _ _).trans
      apply Nat.add_le_add
      · apply Finset.card_image_le.trans
        rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin,
          Nat.le_div_iff_mul_le (by unfold groups; positivity)]
        exact le_trans (by ac_rfl : r * alphabet 4 * (2 * groups N) =
          2 * (groups N * alphabet 4 * r)).le cap
      · apply Finset.card_image_le.trans
        rw [Finset.card_univ, Fintype.card_prod, Fintype.card_prod, Fintype.card_fin,
          Fintype.card_fin, Fintype.card_fin, List.length_cons, pow_succ]
        exact le_of_eq (by ac_rfl)
    have guarded (d : Choices N (4 :: l)) (p : Place N l) (j : Group N) (i : Fin N)
        (h : keyAt v (4 :: l) d (p, j) = i.val)
        (hg : j = zero ∨ ∃ q, (d.2 p).1 = slotAt N l q) : i ∈ first ∪ active := by
      let a := symbol v 4 (keyAt v l d.1 p) (d.2 p).2 j
      have eq : addr (d.2 p).1 j a = i := Fin.ext h
      rw [← eq]
      apply Finset.mem_union.mpr
      rcases hg with rfl | ⟨q, hq⟩
      · exact Or.inl (Finset.mem_image.mpr ⟨((d.2 p).1, a), Finset.mem_univ _, rfl⟩)
      · rw [hq]
        exact Or.inr (Finset.mem_image.mpr
          ⟨((position N l).symm q, j, a), Finset.mem_univ _, rfl⟩)
    intro c hc
    rw [Fixed] at hc
    constructor
    · intro i hi
      obtain ⟨⟨p, j⟩, h⟩ := (supportInput_true v c i).mp hi
      exact guarded c p j i h (.inr ⟨p, hc.2 p⟩)
    intro x agree b hit
    have capture (p : Place N l) (j : Group N)
        (hg : j = zero ∨ ∃ q, (b.2 p).1 = slotAt N l q) :
        ∃ q, keyAt v (4 :: l) b (p, j) = keyAt v (4 :: l) c q := by
      obtain ⟨i, hi, hx⟩ := hit (p, j)
      obtain ⟨q, hq⟩ := (supportInput_true v c i).mp
        ((agree i (guarded b p j i hi hg)).symm.trans hx)
      exact ⟨q, hi.trans hq.symm⟩
    rintro ⟨p, j⟩
    obtain ⟨⟨q, k⟩, h⟩ := capture p zero (.inl rfl)
    have parts : (((b.2 p).1, ()), zero, symbol v 4 (keyAt v l b.1 p) (b.2 p).2 zero) =
        (((c.2 q).1, ()), k, symbol v 4 (keyAt v l c.1 q) (c.2 q).2 k) :=
      (flatten N 4 r).injective (Fin.ext h)
    exact capture p j (.inr ⟨q, (congrArg (fun z => z.1.1) parts).trans (hc.2 q)⟩)

#check guard_exists
#print axioms guard_exists
end PartialComposition.Secret.Linear
