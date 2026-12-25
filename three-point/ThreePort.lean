module
public import ThreeTrace

@[expose] public section
namespace ThreePoint
open Finset
open scoped Classical
noncomputable section
variable {I : Type} {L : List (Gate I)}

private def hit (f : Wire I) (i : I) : ℕ := if Signed f (input i) then 1 else 0

private def uses (i : I) : List (Gate I) → ℕ
  | [] => 0
  | g :: T => hit g.left i + hit g.right i + uses i T

private theorem avoids_zero {i : I} (h : uses i L = 0) : Avoids i L := by
  induction L with
  | nil => simp [Avoids]
  | cons g T ih =>
    simp only [uses, Nat.add_eq_zero_iff, hit, ite_eq_right_iff, one_ne_zero, imp_false] at h
    intro k hk
    rcases List.mem_cons.mp hk with rfl | hk
    · exact h.1
    · exact ih h.2 k hk

private theorem single_one {i : I} (h : uses i L = 1) : Single L i := by
  induction L with
  | nil => simp [uses] at h
  | cons g T ih =>
    rw [uses] at h
    by_cases l : Signed g.left (input i)
    · have r : ¬ Signed g.right (input i) := by
        intro r
        simp only [hit, ite_eq_left l, ite_eq_left r] at h
        omega
      simp [hit, l, r] at h
      exact ⟨[], g, T, rfl, by simp [Avoids], avoids_zero h, Or.inl ⟨l, r⟩⟩
    by_cases r : Signed g.right (input i)
    · simp [hit, l, r] at h
      exact ⟨[], g, T, rfl, by simp [Avoids], avoids_zero h, Or.inr ⟨r, l⟩⟩
    simp [hit, l, r] at h
    obtain ⟨P, k, Q, ht, hp, hq, hk⟩ := ih h
    refine ⟨g :: P, k, Q, by simp [ht], ?_, hq, hk⟩
    intro a ha
    rcases List.mem_cons.mp ha with rfl | ha
    · exact ⟨l, r⟩
    · exact hp a ha

private theorem avoids_agree {i : I} {a b : Point I} (same : ∀ j, j ≠ i → a j = b j)
    (pr : Program L) (av : Avoids i L) :
    ∀ f, Avail L f → ¬ Signed f (input i) → f a = f b := by
  have step {M : List (Gate I)} (eq : ∀ g ∈ M, g.val a = g.val b) :
      ∀ f, Avail M f → ¬ Signed f (input i) → f a = f b := by
    rintro f (⟨_, c⟩ | ⟨j, s⟩ | ⟨g, hg, _, s⟩) hn
    · exact (c a).trans (c b).symm
    · have ji : j ≠ i := by rintro rfl; exact hn s
      obtain ⟨_, s⟩ := s
      rw [s a, s b, input, input, same j ji]
    · rw [s a, s b, eq g hg]
  apply step
  induction pr with
  | nil => simp
  | @cons T g pr left right ih =>
    have tail := ih (fun k hk => av k (List.mem_cons_of_mem _ hk))
    intro k hk
    rcases List.mem_cons.mp hk with rfl | hk
    · have hg := av k (by simp)
      simp only [Gate.val, step tail _ left hg.1, step tail _ right hg.2]
    · exact tail k hk

variable [Fintype I]

private theorem hit_bound (f : Wire I) : ∑ i, hit f i ≤ 1 := by
  by_cases h : ∃ i, Signed f (input i)
  · obtain ⟨i, hi⟩ := h
    rw [sum_eq_single i]
    · simp [hit, hi]
    · intro j _ ne
      have notj : ¬ Signed f (input j) := by
        intro hj
        obtain ⟨b, e⟩ := hj.symm.trans hi
        have e₀ := e (fun _ => false)
        have e₁ := e (fun k => decide (k = i))
        simp [input, ne] at e₀ e₁
        grind
      simp [hit, notj]
    · simp
  · have none : ∀ i, ¬ Signed f (input i) := not_exists.mp h
    simp [hit, none]

private def primaries : List (Wire I) → ℕ
  | [] => 0
  | f :: D => (∑ i, hit f i) + primaries D

private theorem primaries_bound (D : List (Wire I)) : primaries D ≤ D.length := by
  induction D with
  | nil => simp [primaries]
  | cons f D ih =>
    have := hit_bound f
    rw [primaries, List.length_cons]
    omega

-- Filtering demands by availability never drops a signed primary.
private theorem primaries_filter (D : List (Wire I)) (T : List (Gate I)) :
    primaries (D.filter fun f => decide (Avail T f)) = primaries D := by
  induction D with
  | nil => rfl
  | cons f D ih =>
    by_cases h : Avail T f
    · simp [h, primaries, ih]
    · have none : ∀ i, ¬ Signed f (input i) := fun i s => h (Or.inr (Or.inl ⟨i, s⟩))
      simp [h, primaries, ih, hit, none]

-- Peel the latest gate, replacing all demands that require it by its two
-- arguments. Minimality ensures at least one demand disappears at each step.
private theorem port_bound (pr : Program L) (D : List (Wire I))
    (out : ∀ f ∈ D, Avail L f)
    (minimal : ∀ M : List (Gate I), Program M → (∀ f ∈ D, Avail M f) → L.length ≤ M.length) :
    (∑ i, uses i L) + primaries D ≤ L.length + D.length := by
  induction pr generalizing D with
  | nil => simpa [uses] using primaries_bound D
  | @cons T g pr left right ih =>
    let R := D.filter fun f => decide (Avail T f)
    have short : R.length < D.length := by
      apply List.length_filter_lt_length_iff_exists.mpr
      by_contra! hall
      exact Nat.not_succ_le_self _ (minimal T pr (fun f hf => of_decide_eq_true (hall f hf)))
    have avail : ∀ f ∈ g.left :: g.right :: R, Avail T f := by
      intro f hf
      rcases List.mem_cons.mp hf with rfl | hf
      · exact left
      rcases List.mem_cons.mp hf with rfl | hf
      · exact right
      exact of_decide_eq_true (List.mem_filter.mp hf).2
    have bound := ih _ avail (by
      intro M pm hm
      have p : Program (g :: M) := .cons pm (hm _ (by simp)) (hm _ (by simp))
      apply Nat.le_of_succ_le_succ
      apply minimal _ p
      intro f hf
      by_cases h : Avail T f
      · have mem : f ∈ R := List.mem_filter.mpr ⟨hf, decide_eq_true h⟩
        rcases hm f (by simp [mem]) with c | v | ⟨k, hk, s⟩
        · exact Or.inl c
        · exact Or.inr (Or.inl v)
        · exact Or.inr (Or.inr ⟨k, List.mem_cons_of_mem _ hk, s⟩)
      · rcases out f hf with c | v | ⟨k, hk, s⟩
        · exact (h (Or.inl c)).elim
        · exact (h (Or.inr (Or.inl v))).elim
        rcases List.mem_cons.mp hk with rfl | hk
        · exact Or.inr (Or.inr ⟨k, by simp, s⟩)
        · exact (h (Or.inr (Or.inr ⟨k, hk, s⟩))).elim)
    have eq : primaries R = primaries D := primaries_filter D T
    simp only [primaries, eq, List.length_cons] at bound
    simp only [uses, sum_add_distrib, List.length_cons]
    omega

omit [Fintype I] in
private theorem small_count (f : I → ℕ) (s : Finset I)
    (small : ∑ i ∈ s, f i < 2 * s.card) : ∃ i ∈ s, f i < 2 := by
  induction s using Finset.induction_on with
  | empty => simp at small
  | @insert i s hi ih =>
    rw [sum_insert hi, card_insert_of_notMem hi] at small
    by_cases h : f i < 2
    · exact ⟨i, mem_insert_self .., h⟩
    obtain ⟨j, hj, lt⟩ := ih (by omega)
    exact ⟨j, mem_insert_of_mem hj, lt⟩

/-- A cheap minimal program has two primary inputs used exactly once,
at least one of which can be deleted injectively on the accepting set. -/
theorem single_safe {x y z : Point I} {L : List (Gate I)} (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z)
    (pr : Program L) (out : Avail L (triple x y z))
    (minimal : ∀ M : List (Gate I), Program M → Avail M (triple x y z) → L.length ≤ M.length)
    (full : Full x y z) (big : 3 ≤ Fintype.card I) (cheap : L.length + 3 ≤ 2 * Fintype.card I) :
    ∃ i, Safe x y z i ∧ Single L i := by
  have positive (i : I) : uses i L ≠ 0 := by
    intro h
    obtain ⟨a, b, same, diff⟩ := triple_essential x y z xy xz yz i
    apply diff
    apply avoids_agree same pr (avoids_zero h) _ out
    exact fun s => triple_not_avail_nil x y z xy xz yz (Or.inr (Or.inl ⟨i, s⟩))
  have bound := port_bound pr [triple x y z] (by simpa using out)
    (fun M pm hm => minimal M pm (hm _ (by simp)))
  rw [List.length_singleton] at bound
  let f := fun i => uses i L
  have small : ∑ i, f i + 2 ≤ 2 * Fintype.card I := by
    dsimp [f]
    omega
  obtain ⟨i, hi, li⟩ := small_count f univ (by rw [card_univ]; omega)
  have one (k : I) (lt : f k < 2) : f k = 1 := by
    have nz : f k ≠ 0 := positive k
    omega
  have cut := sum_erase_add univ f hi
  obtain ⟨j, hj, lj⟩ := small_count f (univ.erase i) (by
    rw [card_erase_of_mem hi, card_univ]
    have := one i li
    omega)
  rcases sensitive_pair x y z full big j i (mem_erase.mp hj).1 with sj | si
  · exact ⟨j, sj, single_one (one j lj)⟩
  · exact ⟨i, si, single_one (one i li)⟩

#check single_safe
#print axioms single_safe
end
end ThreePoint
