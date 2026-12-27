module

public import Model

@[expose] public section

/-!
Half-free restrictions of a designated family of variables, by counting.

A restriction is a map `ρ : A → Bool × Bool`; `(true, _)` leaves the variable free and
`(false, b)` pins it to `b`. The uniform count over all `4^|A|` maps is the half-free
distribution of the paper.
-/

namespace VectorScores

open Finset

variable {V A : Type} [DecidableEq V] [Fintype A] [DecidableEq A]

/-- Maps with prescribed allowed values on a set `T`. -/
theorem card_restrictions (T : Finset A) (allowed : A → Finset (Bool × Bool)) :
    (univ.filter fun ρ : A → Bool × Bool => ∀ a ∈ T, ρ a ∈ allowed a).card =
      (∏ a ∈ T, (allowed a).card) * 4 ^ (Fintype.card A - T.card) := by
  have h : (univ.filter fun ρ : A → Bool × Bool => ∀ a ∈ T, ρ a ∈ allowed a) =
      Fintype.piFinset fun a => if a ∈ T then allowed a else univ := by
    ext ρ
    simp only [mem_filter, mem_univ, true_and, Fintype.mem_piFinset]
    constructor
    · intro h a
      split_ifs with ha
      · exact h a ha
      · exact mem_univ _
    · intro h a ha
      simpa [ha] using h a
  have hc (i : A) : (if i ∈ T then allowed i else univ).card =
      if i ∈ T then (allowed i).card else 4 := by
    split_ifs
    · rfl
    · rfl
  rw [h, Fintype.card_piFinset]
  simp only [hc]
  rw [prod_ite, prod_const]
  have h1 : (univ.filter fun a => a ∈ T) = T := by ext; simp
  have h2 : (univ.filter fun a => a ∉ T).card = Fintype.card A - T.card := by
    rw [← h1, filter_not, card_sdiff_of_subset (filter_subset _ _), card_univ, h1]
    simp
  rw [h1, h2]

namespace BGate

variable (g : BGate V) (e : A → V)

/-- Designated variables occurring in the gate. -/
def dvars : Finset A := univ.filter fun a => ∃ s, (e a, s) ∈ g.lits

/-- A pinned value of a designated variable of the gate that makes the gate constant. -/
def killVal (a : A) : Bool := if (e a, true) ∈ g.lits then g.isOr else !g.isOr

/-- Some designated variable of the gate is pinned to its killing value. -/
def Killed (ρ : A → Bool × Bool) : Prop := ∃ a ∈ g.dvars e, ρ a = (false, g.killVal e a)

instance (ρ : A → Bool × Bool) : Decidable (g.Killed e ρ) := by unfold Killed; infer_instance

omit [Fintype A] [DecidableEq A] in
theorem eval_of_pin {a : A} (ha : ∃ s, (e a, s) ∈ g.lits) (x : V → Bool)
    (hx : x (e a) = g.killVal e a) : g.eval x = g.isOr := by
  obtain ⟨s, hs⟩ := ha
  unfold killVal at hx
  unfold eval
  by_cases ht : (e a, true) ∈ g.lits
  · simp only [ht, ↓reduceIte] at hx
    cases hor : g.isOr
    · rw [hor] at hx
      simp only [Bool.false_eq_true, ↓reduceIte, decide_eq_false_iff_not, not_forall]
      exact ⟨(e a, true), ht, by simp [hx]⟩
    · rw [hor] at hx
      simp only [↓reduceIte, decide_eq_true_eq]
      exact ⟨(e a, true), ht, hx⟩
  · simp only [ht, ↓reduceIte] at hx
    have hs' : s = false := by
      cases s
      · rfl
      · exact absurd hs ht
    subst hs'
    cases hor : g.isOr
    · rw [hor] at hx
      simp only [Bool.false_eq_true, ↓reduceIte, decide_eq_false_iff_not, not_forall]
      exact ⟨(e a, false), hs, by simp at hx; simp [hx]⟩
    · rw [hor] at hx
      simp only [↓reduceIte, decide_eq_true_eq]
      exact ⟨(e a, false), hs, by simpa using hx⟩

omit [DecidableEq A] in
/-- A killed gate is constant on all assignments consistent with the restriction. -/
theorem eval_of_killed {ρ : A → Bool × Bool} (h : g.Killed e ρ) (x : V → Bool)
    (hx : ∀ a, (ρ a).1 = false → x (e a) = (ρ a).2) : g.eval x = g.isOr := by
  obtain ⟨a, ha, hρ⟩ := h
  refine g.eval_of_pin e (mem_filter.mp ha).2 x ?_
  rw [hx a (by rw [hρ]), hρ]

theorem card_not_killed :
    (univ.filter fun ρ : A → Bool × Bool => ¬ g.Killed e ρ).card =
      3 ^ (g.dvars e).card * 4 ^ (Fintype.card A - (g.dvars e).card) := by
  have h := card_restrictions (g.dvars e)
    (fun a => (univ : Finset (Bool × Bool)).erase (false, g.killVal e a))
  simp only [mem_erase, mem_univ, and_true, card_erase_of_mem, card_univ, Fintype.card_prod,
    Fintype.card_bool, prod_const] at h
  rw [← h]
  congr 1
  ext ρ
  simp [Killed]

/-- Two prescribed designated variables of the gate are free and the gate is not killed. -/
theorem card_free_free_not_killed {a b : A} (ha : a ∈ g.dvars e) (hb : b ∈ g.dvars e)
    (hab : a ≠ b) :
    9 * (univ.filter fun ρ : A → Bool × Bool =>
      (ρ a).1 = true ∧ (ρ b).1 = true ∧ ¬ g.Killed e ρ).card ≤
      4 * (3 ^ (g.dvars e).card * 4 ^ (Fintype.card A - (g.dvars e).card)) := by
  let fr : Finset (Bool × Bool) := univ.filter fun p => p.1 = true
  have hfr : fr.card = 2 := by decide
  have h := card_restrictions (g.dvars e)
    (fun c => if c = a ∨ c = b then fr else
      (univ : Finset (Bool × Bool)).erase (false, g.killVal e c))
  have hsub : (univ.filter fun ρ : A → Bool × Bool =>
      (ρ a).1 = true ∧ (ρ b).1 = true ∧ ¬ g.Killed e ρ) ⊆
      univ.filter fun ρ : A → Bool × Bool => ∀ c ∈ g.dvars e, ρ c ∈
        (if c = a ∨ c = b then fr else
          (univ : Finset (Bool × Bool)).erase (false, g.killVal e c)) := by
    intro ρ hρ
    obtain ⟨h1, h2, h3⟩ := (mem_filter.mp hρ).2
    refine mem_filter.mpr ⟨mem_univ _, fun c hc => ?_⟩
    split_ifs with hcab
    · rcases hcab with rfl | rfl
      · exact mem_filter.mpr ⟨mem_univ _, h1⟩
      · exact mem_filter.mpr ⟨mem_univ _, h2⟩
    · exact mem_erase.mpr ⟨fun hk => h3 ⟨c, hc, hk⟩, mem_univ _⟩
  have hprod : (∏ c ∈ g.dvars e, (if c = a ∨ c = b then fr else
      (univ : Finset (Bool × Bool)).erase (false, g.killVal e c)).card) =
      2 ^ 2 * 3 ^ ((g.dvars e).card - 2) := by
    have hc (c : A) : (if c = a ∨ c = b then fr else
        (univ : Finset (Bool × Bool)).erase (false, g.killVal e c)).card =
        if c = a ∨ c = b then 2 else 3 := by
      split_ifs
      · exact hfr
      · rw [card_erase_of_mem (mem_univ _)]; rfl
    simp only [hc]
    rw [prod_ite, prod_const, prod_const]
    have hf : (g.dvars e).filter (fun c => c = a ∨ c = b) = {a, b} := by
      ext c
      simp only [mem_filter, mem_insert, mem_singleton]
      constructor
      · exact fun h => h.2
      · rintro (rfl | rfl)
        · exact ⟨ha, Or.inl rfl⟩
        · exact ⟨hb, Or.inr rfl⟩
    have hn : ((g.dvars e).filter fun c => ¬ (c = a ∨ c = b)).card = (g.dvars e).card - 2 := by
      rw [filter_not, card_sdiff_of_subset (filter_subset _ _), hf, card_pair hab]
    rw [hf, card_pair hab, hn]
  have h2le : 2 ≤ (g.dvars e).card := by
    rw [← card_pair hab]
    exact card_le_card (by
      intro c hc
      rcases mem_insert.mp hc with rfl | hc
      · exact ha
      · rw [mem_singleton.mp hc]; exact hb)
  calc _ ≤ 9 * ((2 ^ 2 * 3 ^ ((g.dvars e).card - 2)) *
        4 ^ (Fintype.card A - (g.dvars e).card)) := by
        rw [← hprod, ← h]
        exact Nat.mul_le_mul_left _ (card_le_card hsub)
    _ = _ := by
        obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le h2le
        rw [hj, Nat.add_sub_cancel_left, pow_add]
        ring

end BGate

/-- The total number of free variables over all restrictions. -/
theorem sum_free_card :
    2 * ∑ ρ : A → Bool × Bool, (univ.filter fun a => (ρ a).1 = true).card =
      Fintype.card A * 4 ^ Fintype.card A := by
  have h1 : ∑ ρ : A → Bool × Bool, (univ.filter fun a => (ρ a).1 = true).card =
      ∑ a : A, (univ.filter fun ρ : A → Bool × Bool => (ρ a).1 = true).card := by
    simp only [card_filter]
    exact sum_comm
  have h2 (a : A) : 2 * (univ.filter fun ρ : A → Bool × Bool => (ρ a).1 = true).card =
      4 ^ Fintype.card A := by
    have h := card_restrictions ({a} : Finset A)
      (fun _ => (univ : Finset (Bool × Bool)).filter fun p => p.1 = true)
    simp only [mem_singleton, forall_eq, mem_filter, mem_univ, true_and, prod_singleton,
      card_singleton] at h
    rw [h, show ((univ : Finset (Bool × Bool)).filter fun p => p.1 = true).card = 2 by decide,
      ← mul_assoc]
    have hpos : 1 ≤ Fintype.card A := Fintype.card_pos_iff.mpr ⟨a⟩
    obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le hpos
    rw [hj, Nat.add_sub_cancel_left, pow_add]
    norm_num
  rw [h1, mul_sum, sum_congr rfl fun a _ => h2 a, sum_const, card_univ, smul_eq_mul]

/-- `a (a-1) 3^a ≤ 6·4^a`: the edge expectation per gate is bounded. -/
theorem pair_weight_le (a : ℕ) : a * (a - 1) * 3 ^ a ≤ 6 * 4 ^ a := by
  rcases Nat.lt_or_ge a 8 with h | h
  · interval_cases a <;> norm_num
  · induction a, h using Nat.le_induction with
    | base => norm_num
    | succ a ha ih =>
      have h1 : (a + 1) * (a + 1 - 1) * 3 ^ (a + 1) = 3 * (a + 1) * (a * 3 ^ a) := by
        rw [Nat.add_sub_cancel, pow_succ]; ring
      have h2 : 3 * (a + 1) * (a * 3 ^ a) ≤ 4 * (a * (a - 1) * 3 ^ a) := by
        obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le ha
        have : 3 * (8 + j + 1) ≤ 4 * (8 + j - 1) := by omega
        calc _ = (3 * (8 + j + 1)) * ((8 + j) * 3 ^ (8 + j)) := by ring
          _ ≤ (4 * (8 + j - 1)) * ((8 + j) * 3 ^ (8 + j)) := Nat.mul_le_mul_right _ this
          _ = _ := by ring
      rw [h1, pow_succ]
      omega

end VectorScores
