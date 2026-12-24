module

public import Windows

@[expose] public section
namespace MonoidRestrictions.Physical

variable {I M : Type} {R : ℕ} {hit : I → ℕ → Prop} {l : List (Window I)}
  {z : Window I} {w : Finset I → ℕ → M}

private theorem separated {y : Window I}
    (hs : l.Pairwise (fun u v => u.hi < v.lo)) (hz : z ∈ l) (hy : y ∈ l) :
    z = y ∨ z.hi < y.lo ∨ y.hi < z.lo := by
  induction l with
  | nil => simp at hz
  | cons x xs ih =>
    obtain ⟨head, tail⟩ := List.pairwise_cons.mp hs
    rcases List.mem_cons.mp hz with rfl | hz' <;> rcases List.mem_cons.mp hy with rfl | hy'
    · exact .inl rfl
    · exact .inr (.inl (head _ hy'))
    · exact .inr (.inr (head _ hz'))
    · exact ih tail hz' hy'

private theorem hit_in_window (hl : Layout R hit l) (hz : z ∈ l) {i : I} {p : ℕ}
    (hp : z.lo ≤ p) (hq : p ≤ z.hi) (hi : hit i p) :
    z.site = i ∧ z.lo < p ∧ p < z.hi := by
  obtain ⟨y, hy, he, hlo, hhi⟩ := hl.covers i p hi
  rcases separated hl.sorted hz hy with rfl | h | h
  · exact ⟨he, hlo, hhi⟩
  · omega
  · omega

variable [Monoid M]

private theorem piece_congr_local (hw : Local R hit w) {a b : ℕ} (hab : a ≤ b) (hb : b ≤ R)
    {B C : Finset I} (h : ∀ p, a ≤ p → p < b → ∀ i, hit i p → (i ∈ B ↔ i ∈ C)) :
    piece w B a b = piece w C a b := by
  unfold piece
  apply congrArg List.prod
  apply List.map_congr_left
  intro p hp
  obtain ⟨k, hk, rfl⟩ := List.mem_range'.mp hp
  have hq := Nat.add_lt_add_left hk a
  rw [Nat.add_sub_of_le hab] at hq
  simp only [Nat.one_mul]
  exact hw _ (hq.trans_le hb) B C (h _ (Nat.le_add_right _ _) hq)

omit [Monoid M] in
theorem Layout.flanks (hl : Layout R hit l) (hw : Local R hit w) (hz : z ∈ l)
    (B : Finset I) : w B z.lo = w ∅ z.lo ∧ w B z.hi = w ∅ z.hi := by
  obtain ⟨hspan, hR⟩ := hl.bounds z hz
  constructor
  · apply hw _ (by omega)
    intro i hi
    exact (lt_irrefl _ (hit_in_window hl hz le_rfl (by omega) hi).2.1).elim
  · apply hw _ hR
    intro i hi
    exact (lt_irrefl _ (hit_in_window hl hz (by omega) le_rfl hi).2.2).elim

theorem Layout.piece_inside [DecidableEq I] (hl : Layout R hit l) (hw : Local R hit w)
    (hz : z ∈ l) (B : Finset I) :
    piece w B (z.lo + 1) z.hi =
      piece w (if z.site ∈ B then {z.site} else ∅) (z.lo + 1) z.hi := by
  obtain ⟨hspan, hR⟩ := hl.bounds z hz
  apply piece_congr_local hw hspan.le hR.le
  intro p hp hq i hi
  have he := (hit_in_window hl hz (by omega) hq.le hi).1
  subst i
  by_cases hB : z.site ∈ B <;> simp [hB]

theorem Layout.piece_gap (hl : Layout R hit l) (hw : Local R hit w)
    {xs ys : List (Window I)} (hs : l = xs ++ ys) {a b : ℕ} (hab : a ≤ b) (hb : b ≤ R)
    (hx : ∀ z ∈ xs, z.hi < a) (hy : ∀ z ∈ ys, b ≤ z.lo) (B : Finset I) :
    piece w B a b = piece w ∅ a b := by
  apply piece_congr_local hw hab hb
  intro p hp hq i hi
  obtain ⟨y, hm, _, hlo, hhi⟩ := hl.covers i p hi
  rw [hs] at hm
  rcases List.mem_append.mp hm with h | h
  · have := hx y h
    omega
  · have := hy y h
    omega

end MonoidRestrictions.Physical
