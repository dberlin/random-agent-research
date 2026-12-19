module

public import MachineLang
public import Reduction

@[expose] public section
namespace Multi.Exec
noncomputable section
open scoped Classical

def before {D : Type} (idx : D → ℕ) (a b : Finset D) : Prop :=
  (a.image idx).sort (· ≤ ·) < (b.image idx).sort (· ≤ ·)

theorem ordered_at {D : Type} (idx : D → ℕ) (hinj : Function.Injective idx)
    (A : Finset (Finset D)) (i : ℕ) (a : Finset D) :
    (ordered idx A)[i]? = some a ↔ a ∈ A ∧ (A.filter (fun b => before idx b a)).card = i := by
  let key := fun b : Finset D => (b.image idx).sort (· ≤ ·)
  have inj : Function.Injective key := by
    intro b c h
    apply Finset.image_injective hinj
    ext j
    simpa [key] using (show j ∈ key b ↔ j ∈ key c by rw [h])
  let l := ordered idx A
  have nd : l.Nodup := (List.mergeSort_perm A.toList _).nodup_iff.mpr A.nodup_toList
  have pw : l.Pairwise (fun b c => key b ≤ key c) := by
    have h := List.pairwise_mergeSort (le := fun b c => decide (key b ≤ key c))
      (by simp only [decide_eq_true_eq]; exact fun _ _ _ => le_trans)
      (by simp only [Bool.or_eq_true, decide_eq_true_eq]; exact fun _ _ => le_total _ _) A.toList
    simp only [decide_eq_true_eq] at h
    exact h
  have strict : l.Pairwise (fun b c => key b < key c) :=
    (pw.and nd).imp fun h => lt_of_le_of_ne h.1 (inj.ne h.2)
  have rank (j : ℕ) (hj : j < l.length) :
      (A.filter (fun b => before idx b l[j])).card = j := by
    calc
      _ = (Finset.range j).card := by
        symm
        refine Finset.card_bij (s := Finset.range j)
          (fun k hk => l[k]'(lt_trans (Finset.mem_range.mp hk) hj)) ?_ ?_ ?_
        · intro k hk
          exact Finset.mem_filter.mpr ⟨(ordered_mem ..).mp (List.getElem_mem _),
            List.pairwise_iff_getElem.mp strict _ _ _ _ (Finset.mem_range.mp hk)⟩
        · intro k hk m hm h
          exact nd.eq_of_getElem_eq _ _ h
        · intro b hb
          obtain ⟨hb, hlt⟩ := Finset.mem_filter.mp hb
          obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp (show b ∈ l from (ordered_mem ..).mpr hb)
          refine ⟨k, Finset.mem_range.mpr ?_, rfl⟩
          rcases lt_trichotomy k j with h | rfl | h
          · exact h
          · exact (lt_irrefl _ hlt).elim
          · exact (not_lt_of_ge (List.pairwise_iff_getElem.mp pw _ _ _ _ h) hlt).elim
      _ = j := Finset.card_range _
  rw [List.getElem?_eq_some_iff]
  constructor
  · rintro ⟨hi, rfl⟩
    exact ⟨(ordered_mem ..).mp (List.getElem_mem _), rank i hi⟩
  · rintro ⟨ha, hi⟩
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp (show a ∈ l from (ordered_mem ..).mpr ha)
    have : i = j := hi.symm.trans (rank j hj)
    rw [this]
    exact ⟨hj, rfl⟩

/-- At the first differing coordinate, the side containing it comes first,
    unless the other side has already ended (proper prefix). -/
private def wins (a b : ℕ → Prop) (i : ℕ) : Prop :=
  (∀ j, j < i → (a j ↔ b j)) ∧
  ((a i ∧ ¬ b i ∧ ∃ j, i < j ∧ b j) ∨ (b i ∧ ¬ a i ∧ ¬ ∃ j, i < j ∧ a j))

private theorem witness {a b : List ℕ} (ha : a.SortedLT) (hb : b.SortedLT) (h : a < b) :
    ∃ i, wins (· ∈ a) (· ∈ b) i := by
  induction a generalizing b with
  | nil =>
    obtain _ | ⟨y, ys⟩ := b
    · exact (lt_irrefl _ h).elim
    refine ⟨y, ?_⟩
    have hy := (List.sortedLT_cons.mp hb).1
    simp only [wins, List.mem_cons, List.not_mem_nil]
    grind
  | cons x xs ih =>
    obtain _ | ⟨y, ys⟩ := b
    · simp at h
    obtain ⟨hx, hxs⟩ := List.sortedLT_cons.mp ha
    obtain ⟨hy, hys⟩ := List.sortedLT_cons.mp hb
    rcases List.cons_lt_cons_iff.mp h with hxy | ⟨rfl, htail⟩
    · refine ⟨x, ?_, .inl ⟨List.mem_cons_self, ?_, y, hxy, List.mem_cons_self⟩⟩ <;>
        simp only [List.mem_cons] <;> grind
    · obtain ⟨i, hi⟩ := ih hxs hys htail
      refine ⟨i, ?_⟩
      unfold wins at hi ⊢
      simp only [List.mem_cons]
      grind

private theorem lex_iff (a b : List ℕ) (ha : a.SortedLT) (hb : b.SortedLT) :
    a < b ↔ ∃ i, wins (· ∈ a) (· ∈ b) i := by
  refine ⟨witness ha hb, ?_⟩
  rintro ⟨i, hi⟩
  rcases lt_trichotomy a b with h | rfl | h
  · exact h
  · unfold wins at hi; grind
  · obtain ⟨j, hj⟩ := witness hb ha h
    unfold wins at hi hj
    rcases lt_trichotomy i j with hij | rfl | hij <;> grind

private theorem bounded_iff {u : ℕ} (a b : List ℕ) (ha : a.SortedLT) (hb : b.SortedLT)
    (p q : Fin u → Prop) (hp : ∀ i : Fin u, i.val ∈ a ↔ p i)
    (hq : ∀ i : Fin u, i.val ∈ b ↔ q i)
    (ba : ∀ i ∈ a, i < u) (bb : ∀ i ∈ b, i < u) :
    a < b ↔ ∃ i : Fin u, (∀ j : Fin u, j.val < i.val → (p j ↔ q j)) ∧
      ((p i ∧ ¬ q i ∧ ∃ j : Fin u, i.val < j.val ∧ q j) ∨
       (q i ∧ ¬ p i ∧ ¬ ∃ j : Fin u, i.val < j.val ∧ p j)) := by
  rw [lex_iff a b ha hb]
  have later (s : List ℕ) (r : Fin u → Prop) (hr : ∀ i : Fin u, i.val ∈ s ↔ r i)
      (hs : ∀ i ∈ s, i < u) (i : ℕ) :
      (∃ j, i < j ∧ j ∈ s) ↔ ∃ j : Fin u, i < j.val ∧ r j := by
    constructor
    · rintro ⟨j, hj, hm⟩
      exact ⟨⟨j, hs j hm⟩, hj, (hr _).mp hm⟩
    · rintro ⟨j, hj, hm⟩
      exact ⟨j.val, hj, (hr _).mpr hm⟩
  have earlier (i : Fin u) : (∀ j, j < i.val → (j ∈ a ↔ j ∈ b)) ↔
      (∀ j : Fin u, j.val < i.val → (p j ↔ q j)) := by
    simp only [← hp, ← hq]
    exact ⟨fun h j => h j.val, fun h j hj => h ⟨j, lt_trans hj i.isLt⟩ hj⟩
  rw [show (∃ i, wins (· ∈ a) (· ∈ b) i) ↔ ∃ i : Fin u, wins (· ∈ a) (· ∈ b) i.val by
    constructor
    · rintro ⟨i, hi⟩
      have h : i < u := hi.2.elim (fun h => ba i h.1) (fun h => bb i h.1)
      exact ⟨⟨i,h⟩, hi⟩
    · rintro ⟨i, hi⟩
      exact ⟨i.val, hi⟩]
  simp only [wins, earlier, later a p hp ba, later b q hq bb, hp, hq]

private theorem inner {X : Type} {Γ : X → Env} {u : X → ℕ}
    {p : (Σ x, Fin (u x)) → Prop} (h : P (ext Γ u) p) :
    P (ext (ext Γ u) (fun y => u y.1)) (fun z => p ⟨z.1.1, z.2⟩) := by
  obtain ⟨e, he⟩ := h
  refine ⟨.swap (.drop e), fun z => ?_⟩
  rw [Expr.eval, Expr.eval, ← he]
  congr 1
  funext j
  cases j with
  | zero => simp only [Nat.zero_add, Equiv.swap_apply_right]; rfl
  | succ j =>
    rw [Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)]
    rfl

theorem beforeP {X : Type} {Γ : X → Env} {u : X → ℕ} {D : X → Type}
    (hu : N Γ u) (e : ∀ x, D x ≃ Fin (u x)) (a b : ∀ x, Finset (D x))
    (ha : P (ext Γ u) (fun y => (e y.1).symm y.2 ∈ a y.1))
    (hb : P (ext Γ u) (fun y => (e y.1).symm y.2 ∈ b y.1)) :
    P Γ (fun x => before (fun c => (e x c).val) (a x) (b x)) := by
  let p := fun x i => (e x).symm i ∈ a x
  let q := fun x i => (e x).symm i ∈ b x
  let v := fun y : Σ x, Fin (u x) => u y.1
  have hi := (N.idx Γ u).up v
  have hj := N.idx (ext Γ u) v
  have agree := (hu.up u).all (fun y j => j.val < y.2.val → (p y.1 j ↔ q y.1 j))
    ((hj.lt hi).imp ((inner ha).iff (inner hb)))
  have laterA := (hu.up u).ex (fun y j => y.2.val < j.val ∧ p y.1 j)
    ((hi.lt hj).and (inner ha))
  have laterB := (hu.up u).ex (fun y j => y.2.val < j.val ∧ q y.1 j)
    ((hi.lt hj).and (inner hb))
  refine (hu.ex (fun x i => (∀ j : Fin (u x), j.val < i.val → (p x j ↔ q x j)) ∧
      ((p x i ∧ ¬ q x i ∧ ∃ j : Fin (u x), i.val < j.val ∧ q x j) ∨
       (q x i ∧ ¬ p x i ∧ ¬ ∃ j : Fin (u x), i.val < j.val ∧ p x j)))
    (agree.and ((ha.and (hb.not.and laterB)).or (hb.and (ha.not.and laterA.not))))).congr ?_
  intro x
  symm
  unfold before
  apply bounded_iff _ _ (Finset.sortedLT_sort _) (Finset.sortedLT_sort _) (p x) (q x)
  · intro i
    simp [p, Fin.val_inj, ← Equiv.eq_symm_apply]
  · intro i
    simp [q, Fin.val_inj, ← Equiv.eq_symm_apply]
  all_goals
    intro i h
    rw [Finset.mem_sort] at h
    obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp h
    exact (e x c).isLt

end
end Multi.Exec
