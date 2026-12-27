module

public import Model
public import Family
public import Restrict
public import Selection
public import VectorPacking

@[expose] public section

/-!
A restriction leaving three separated words.

With few bottom gates, a half-free restriction of the value bits followed by the selection of
three lists of free sites in distinct groups fixes all inputs except three words `x, y, z`, so
that the selected weight is `wt(x ⊕ y ⊕ z)` up to a constant, every bottom gate depends on at
most one word and every input coordinate is a constant or a coordinate of one word.
-/

namespace VectorScores

open Finset

/-- A Boolean function of three arguments that depends on at most one of them. -/
def OneWord {X Y Z : Type} (φ : X → Y → Z → Bool) : Prop :=
  (∃ f : X → Bool, ∀ x y z, φ x y z = f x) ∨ (∃ f : Y → Bool, ∀ x y z, φ x y z = f y) ∨
    (∃ f : Z → Bool, ∀ x y z, φ x y z = f z)

/-- The value of a gate only depends on the variables in its literals. -/
theorem BGate.eval_congr_lits {V : Type} (g : BGate V) {x y : V → Bool}
    (h : ∀ p ∈ g.lits, x p.1 = y p.1) : g.eval x = g.eval y := by
  unfold BGate.eval
  have h1 : (∃ p ∈ g.lits, x p.1 = p.2) ↔ (∃ p ∈ g.lits, y p.1 = p.2) :=
    exists_congr fun p => and_congr_right fun hp => by rw [h p hp]
  have h2 : (∀ p ∈ g.lits, x p.1 = p.2) ↔ ∀ p ∈ g.lits, y p.1 = p.2 :=
    forall_congr' fun p => forall_congr' fun hp => by rw [h p hp]
  simp only [h1, h2]

theorem oneWord_of {ℓ : ℕ} (F : (Fin 3 → BitWord ℓ) → Bool) (c0 : Fin 3)
    (H : ∀ w w', w c0 = w' c0 → F w = F w') : OneWord fun x y z => F ![x, y, z] := by
  fin_cases c0
  · exact Or.inl ⟨fun x => F ![x, fun _ => false, fun _ => false], fun x y z => H _ _ rfl⟩
  · exact Or.inr (Or.inl
      ⟨fun y => F ![fun _ => false, y, fun _ => false], fun x y z => H _ _ rfl⟩)
  · exact Or.inr (Or.inr
      ⟨fun z => F ![fun _ => false, fun _ => false, z], fun x y z => H _ _ rfl⟩)

/-! ### Counting restrictions -/

section Count

variable {V A Γ : Type} [DecidableEq V] [Fintype A] [DecidableEq A] [Fintype Γ]

/-- Two distinct designated variables occur in a common gate that is not killed. -/
def adjR (bottom : Γ → BGate V) (e : A → V) (ρ : A → Bool × Bool) (a b : A) : Prop :=
  a ≠ b ∧ ∃ g, ¬ (bottom g).Killed e ρ ∧ a ∈ (bottom g).dvars e ∧ b ∈ (bottom g).dvars e

instance (bottom : Γ → BGate V) (e : A → V) (ρ : A → Bool × Bool) :
    DecidableRel (adjR bottom e ρ) := fun _ _ => by unfold adjR; infer_instance

omit [Fintype Γ] [DecidableEq A] in
theorem adjR_symm (bottom : Γ → BGate V) (e : A → V) (ρ : A → Bool × Bool) (a b : A)
    (h : adjR bottom e ρ a b) : adjR bottom e ρ b a := by
  obtain ⟨hne, g, hk, ha, hb⟩ := h
  exact ⟨hne.symm, g, hk, hb, ha⟩

/-- The free designated variables. -/
def freeSet (ρ : A → Bool × Bool) : Finset A := univ.filter fun a => (ρ a).1 = true

theorem pairs_le (bottom : Γ → BGate V) (e : A → V) (ρ : A → Bool × Bool) :
    ((freeSet ρ ×ˢ freeSet ρ).filter fun p => adjR bottom e ρ p.1 p.2).card ≤
      ∑ g, ∑ p ∈ ((bottom g).dvars e).offDiag,
        if (ρ p.1).1 = true ∧ (ρ p.2).1 = true ∧ ¬ (bottom g).Killed e ρ then 1 else 0 := by
  have hsub : ((freeSet ρ ×ˢ freeSet ρ).filter fun p => adjR bottom e ρ p.1 p.2) ⊆
      univ.biUnion fun g => ((bottom g).dvars e).offDiag.filter fun p =>
        (ρ p.1).1 = true ∧ (ρ p.2).1 = true ∧ ¬ (bottom g).Killed e ρ := by
    intro p hp
    obtain ⟨hp1, hne, g, hk, ha, hb⟩ := mem_filter.mp hp
    obtain ⟨hf1, hf2⟩ := mem_product.mp hp1
    refine mem_biUnion.mpr ⟨g, mem_univ _, mem_filter.mpr ⟨mem_offDiag.mpr ⟨ha, hb, hne⟩,
      (mem_filter.mp hf1).2, (mem_filter.mp hf2).2, hk⟩⟩
  refine (card_le_card hsub).trans (card_biUnion_le.trans ?_)
  refine sum_le_sum fun g _ => ?_
  rw [card_filter]

private lemma arith1 (c n : ℕ) (hc : c ≤ n) :
    (c * c - c) * (4 * (3 ^ c * 4 ^ (n - c))) ≤ 24 * 4 ^ n := by
  have hp := pair_weight_le c
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hc
  have h : c * c - c = c * (c - 1) := by rw [Nat.mul_sub_one]
  rw [h, Nat.add_sub_cancel_left, pow_add]
  calc c * (c - 1) * (4 * (3 ^ c * 4 ^ j)) = (c * (c - 1) * 3 ^ c) * (4 * 4 ^ j) := by ring
    _ ≤ (6 * 4 ^ c) * (4 * 4 ^ j) := Nat.mul_le_mul_right _ hp
    _ = _ := by ring

theorem sum_pairs_le (bottom : Γ → BGate V) (e : A → V) :
    9 * ∑ ρ : A → Bool × Bool,
      ((freeSet ρ ×ˢ freeSet ρ).filter fun p => adjR bottom e ρ p.1 p.2).card ≤
      24 * Fintype.card Γ * 4 ^ Fintype.card A := by
  have h1 : ∑ ρ : A → Bool × Bool,
      ((freeSet ρ ×ˢ freeSet ρ).filter fun p => adjR bottom e ρ p.1 p.2).card ≤
      ∑ g, ∑ p ∈ ((bottom g).dvars e).offDiag, (univ.filter fun ρ : A → Bool × Bool =>
        (ρ p.1).1 = true ∧ (ρ p.2).1 = true ∧ ¬ (bottom g).Killed e ρ).card := by
    refine (sum_le_sum fun ρ _ => pairs_le bottom e ρ).trans (le_of_eq ?_)
    rw [sum_comm]
    refine sum_congr rfl fun g _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun p _ => ?_
    rw [card_filter]
  have h2 : ∀ g, 9 * ∑ p ∈ ((bottom g).dvars e).offDiag,
      (univ.filter fun ρ : A → Bool × Bool =>
        (ρ p.1).1 = true ∧ (ρ p.2).1 = true ∧ ¬ (bottom g).Killed e ρ).card ≤
      24 * 4 ^ Fintype.card A := by
    intro g
    rw [mul_sum]
    calc _ ≤ ∑ _p ∈ ((bottom g).dvars e).offDiag, 4 * (3 ^ ((bottom g).dvars e).card *
          4 ^ (Fintype.card A - ((bottom g).dvars e).card)) := sum_le_sum fun p hp => by
          obtain ⟨ha, hb, hab⟩ := mem_offDiag.mp hp
          exact (bottom g).card_free_free_not_killed e ha hb hab
      _ = (((bottom g).dvars e).card * ((bottom g).dvars e).card - ((bottom g).dvars e).card) *
          (4 * (3 ^ ((bottom g).dvars e).card *
            4 ^ (Fintype.card A - ((bottom g).dvars e).card))) := by
          rw [sum_const, offDiag_card, smul_eq_mul]
      _ ≤ _ := arith1 _ _ (card_le_univ _)
  calc _ ≤ 9 * ∑ g, ∑ p ∈ ((bottom g).dvars e).offDiag, (univ.filter fun ρ : A → Bool × Bool =>
        (ρ p.1).1 = true ∧ (ρ p.2).1 = true ∧ ¬ (bottom g).Killed e ρ).card :=
        Nat.mul_le_mul_left _ h1
    _ = ∑ g, 9 * ∑ p ∈ ((bottom g).dvars e).offDiag, (univ.filter fun ρ : A → Bool × Bool =>
        (ρ p.1).1 = true ∧ (ρ p.2).1 = true ∧ ¬ (bottom g).Killed e ρ).card := mul_sum _ _ _
    _ ≤ ∑ _g : Γ, 24 * 4 ^ Fintype.card A := sum_le_sum fun g _ => h2 g
    _ = _ := by rw [sum_const, card_univ, smul_eq_mul]; ring

/-- Some restriction has many free variables and few surviving pairs. -/
theorem exists_value_restriction (bottom : Γ → BGate V) (e : A → V) (Q : ℕ)
    (hQ : Q * Fintype.card Γ ≤ Fintype.card A ^ 2) :
    ∃ ρ : A → Bool × Bool, 40 * Fintype.card A ^ 2 +
      3 * Q * ((freeSet ρ ×ˢ freeSet ρ).filter fun p => adjR bottom e ρ p.1 p.2).card ≤
      96 * Fintype.card A * (freeSet ρ).card := by
  have hS1 : 2 * ∑ ρ : A → Bool × Bool, (freeSet ρ).card =
      Fintype.card A * 4 ^ Fintype.card A := sum_free_card
  have hS2 := sum_pairs_le bottom e
  have hcard : Fintype.card (A → Bool × Bool) = 4 ^ Fintype.card A := by
    rw [Fintype.card_fun]; rfl
  have hsum : ∑ ρ : A → Bool × Bool, (40 * Fintype.card A ^ 2 +
      3 * Q * ((freeSet ρ ×ˢ freeSet ρ).filter fun p => adjR bottom e ρ p.1 p.2).card) ≤
      ∑ ρ : A → Bool × Bool, 96 * Fintype.card A * (freeSet ρ).card := by
    rw [sum_add_distrib, sum_const, card_univ, hcard, smul_eq_mul, ← mul_sum, ← mul_sum]
    generalize (∑ ρ : A → Bool × Bool, (freeSet ρ).card) = S1 at hS1 ⊢
    generalize (∑ ρ : A → Bool × Bool,
      ((freeSet ρ ×ˢ freeSet ρ).filter fun p => adjR bottom e ρ p.1 p.2).card) = S2 at hS2 ⊢
    generalize Fintype.card A = n at *
    generalize (4 : ℕ) ^ n = E at *
    generalize Fintype.card Γ = G at *
    have h3 : Q * (9 * S2) ≤ Q * (24 * G * E) := Nat.mul_le_mul_left _ hS2
    have h4 : (Q * G) * (24 * E) ≤ n ^ 2 * (24 * E) := Nat.mul_le_mul_right _ hQ
    have h5 : n * (2 * S1) = n * (n * E) := by rw [hS1]
    nlinarith
  obtain ⟨ρ, -, h⟩ := exists_le_of_sum_le univ_nonempty hsum
  exact ⟨ρ, h⟩

end Count

/-! ### The embedding -/

/-- The data selected by the restriction: three lists of free sites, a spare free site and an
unused group, with all groups distinct. -/
structure Sel (k ℓ : ℕ) where
  R : Fin 3 → Fin ℓ → Site k
  s : Site k
  g0 : Fin (2 ^ k)
  ρ : Site k → Bool × Bool
  inj : ∀ c i c' i', (R c i).1 = (R c' i').1 → c = c' ∧ i = i'
  hs : ∀ c i, (R c i).1 ≠ s.1
  hg : ∀ c i, (R c i).1 ≠ g0
  hsg : s.1 ≠ g0
  freeR : ∀ c i, (ρ (R c i)).1 = true
  freeS : (ρ s).1 = true

namespace Sel

variable {k ℓ N L : ℕ} (S : Sel k ℓ)

open Classical in
/-- The value bit of a site. -/
noncomputable def valOf (w : Fin 3 → BitWord ℓ) (a : Site k) : Bool :=
  if h : ∃ ci : Fin 3 × Fin ℓ, S.R ci.1 ci.2 = a then
    w (Classical.choose h).1 (Classical.choose h).2
  else if a = S.s then true else if (S.ρ a).1 = true then false else (S.ρ a).2

/-- The group addressed by position `p` of word `c`. -/
def tgt (t : ℕ) (c : Fin 3) (p : ℕ) : Fin (2 ^ k) :=
  if h : p < ℓ then (S.R c ⟨p, h⟩).1
  else if p < ℓ + t then (if c = 2 then S.s.1 else S.g0) else S.g0

open Classical in
/-- The assignment given by three words. -/
noncomputable def emb (t : ℕ) (σ : Fin L → Bool) (w : Fin 3 → BitWord ℓ) : Var k N L → Bool
  | .inl (.inl a) => S.valOf w a
  | .inl (.inr a) => decide ((∃ ci : Fin 3 × Fin ℓ, S.R ci.1 ci.2 = a) ∨ a = S.s)
  | .inr (.inl (c, p, j)) => (S.tgt t c p : ℕ).testBit j
  | .inr (.inr a) => σ a

variable {S} {w w' : Fin 3 → BitWord ℓ} {t : ℕ} {σ : Fin L → Bool}

theorem valOf_R (c : Fin 3) (i : Fin ℓ) : S.valOf w (S.R c i) = w c i := by
  unfold valOf
  split
  · next h =>
    obtain ⟨h1, h2⟩ := S.inj _ _ _ _ (congrArg Prod.fst (Classical.choose_spec h))
    rw [h1, h2]
  · next h => exact absurd ⟨(c, i), rfl⟩ h

theorem valOf_congr {a : Site k} (h : ¬ ∃ ci : Fin 3 × Fin ℓ, S.R ci.1 ci.2 = a) :
    S.valOf w a = S.valOf w' a := by
  unfold valOf
  simp only [h, ↓reduceDIte]

theorem not_R_s : ¬ ∃ ci : Fin 3 × Fin ℓ, S.R ci.1 ci.2 = S.s := by
  rintro ⟨ci, h⟩
  exact S.hs _ _ (congrArg Prod.fst h)

theorem valOf_s : S.valOf w S.s = true := by
  unfold valOf
  simp only [S.not_R_s, ↓reduceDIte, ↓reduceIte]

theorem valOf_pinned {a : Site k} (h : (S.ρ a).1 = false) : S.valOf w a = (S.ρ a).2 := by
  have h1 : ¬ ∃ ci : Fin 3 × Fin ℓ, S.R ci.1 ci.2 = a := by
    rintro ⟨ci, rfl⟩
    rw [S.freeR] at h
    exact Bool.noConfusion h
  have h2 : a ≠ S.s := by
    rintro rfl
    rw [S.freeS] at h
    exact Bool.noConfusion h
  unfold valOf
  simp only [h1, ↓reduceDIte, h2, ↓reduceIte, h, Bool.false_eq_true]

theorem emb_mask (a : Site k) : S.emb (N := N) t σ w (.mask a) = true ↔
    (∃ ci : Fin 3 × Fin ℓ, S.R ci.1 ci.2 = a) ∨ a = S.s := by
  unfold emb
  exact decide_eq_true_iff

theorem emb_congr {u : Var k N L}
    (H : ∀ c i, u = Var.val (S.R c i) → w c i = w' c i) :
    S.emb t σ w u = S.emb t σ w' u := by
  rcases u with (a | a) | (⟨c, p, j⟩ | a)
  · show S.valOf w a = S.valOf w' a
    by_cases h : ∃ ci : Fin 3 × Fin ℓ, S.R ci.1 ci.2 = a
    · obtain ⟨⟨c, i⟩, rfl⟩ := h
      rw [valOf_R, valOf_R]
      exact H c i rfl
    · exact valOf_congr h
  · rfl
  · rfl
  · rfl

theorem groupOut_R (c : Fin 3) (i : Fin ℓ) :
    groupOut (S.emb (N := N) t σ w) (S.R c i).1 = w c i := by
  rw [Bool.eq_iff_iff]
  unfold groupOut
  rw [decide_eq_true_iff]
  constructor
  · rintro ⟨j, hv, hm⟩
    rcases (emb_mask _).mp hm with ⟨⟨c', i'⟩, h⟩ | h
    · have hh : (S.R c' i').1 = (S.R c i).1 := by
        have h0 := congrArg Prod.fst h
        exact h0
      obtain ⟨rfl, rfl⟩ := S.inj _ _ _ _ hh
      rw [← h] at hv
      exact (valOf_R (w := w) c' i').symm.trans hv
    · have hh : (S.R c i).1 = S.s.1 := by
        have h0 := congrArg Prod.fst h
        exact h0
      exact absurd hh (S.hs c i)
  · intro h
    refine ⟨(S.R c i).2, ?_, ?_⟩
    · show S.valOf w (S.R c i) = true
      rw [valOf_R]
      exact h
    · exact (emb_mask (S.R c i)).mpr (Or.inl ⟨(c, i), rfl⟩)

theorem groupOut_s : groupOut (S.emb (N := N) t σ w) S.s.1 = true := by
  unfold groupOut
  rw [decide_eq_true_iff]
  exact ⟨S.s.2, valOf_s, (emb_mask S.s).mpr (Or.inr rfl)⟩

theorem groupOut_g0 : groupOut (S.emb (N := N) t σ w) S.g0 = false := by
  unfold groupOut
  rw [decide_eq_false_iff_not]
  rintro ⟨j, -, hm⟩
  rcases (emb_mask _).mp hm with ⟨⟨c', i'⟩, h⟩ | h
  · have hh : (S.R c' i').1 = S.g0 := congrArg Prod.fst h
    exact S.hg _ _ hh
  · have hh : S.g0 = S.s.1 := congrArg Prod.fst h
    exact S.hsg hh.symm

theorem selBit_emb (c : Fin 3) (p : Fin N) :
    selBit (S.emb t σ w) c p = groupOut (S.emb (N := N) t σ w) (S.tgt t c p) := by
  rw [Bool.eq_iff_iff]
  unfold selBit
  rw [decide_eq_true_iff]
  constructor
  · rintro ⟨g, hg, ho⟩
    have h : S.tgt t c p = g := by
      apply Fin.ext
      apply Nat.eq_of_testBit_eq
      intro j
      by_cases hj : j < k
      · exact hg ⟨j, hj⟩
      · have hjk : 2 ^ k ≤ 2 ^ j := Nat.pow_le_pow_right (by norm_num) (Nat.le_of_not_lt hj)
        rw [Nat.testBit_eq_false_of_lt (lt_of_lt_of_le (S.tgt t c p).isLt hjk),
          Nat.testBit_eq_false_of_lt (lt_of_lt_of_le g.isLt hjk)]
    rw [h]
    exact ho
  · intro h
    exact ⟨_, fun j => rfl, h⟩

theorem xorBit_lt {p : Fin N} (h : (p : ℕ) < ℓ) :
    xorBit (S.emb t σ w) p = ((w 0 ⟨p, h⟩ ^^ w 1 ⟨p, h⟩) ^^ w 2 ⟨p, h⟩) := by
  have ht (c : Fin 3) : S.tgt t c p = (S.R c ⟨p, h⟩).1 := by
    unfold tgt
    simp only [h, ↓reduceDIte]
  unfold xorBit
  rw [selBit_emb, selBit_emb, selBit_emb, ht, ht, ht, groupOut_R, groupOut_R, groupOut_R]

theorem xorBit_mid {p : Fin N} (h1 : ¬ (p : ℕ) < ℓ) (h2 : (p : ℕ) < ℓ + t) :
    xorBit (S.emb t σ w) p = true := by
  have ht0 : S.tgt t 0 p = S.g0 := by
    unfold tgt
    simp only [h1, ↓reduceDIte, h2, ↓reduceIte]
    rfl
  have ht1 : S.tgt t 1 p = S.g0 := by
    unfold tgt
    simp only [h1, ↓reduceDIte, h2, ↓reduceIte]
    rfl
  have ht2 : S.tgt t 2 p = S.s.1 := by
    unfold tgt
    simp only [h1, ↓reduceDIte, h2, ↓reduceIte]
  unfold xorBit
  rw [selBit_emb, selBit_emb, selBit_emb, ht0, ht1, ht2, groupOut_g0, groupOut_s]
  rfl

theorem xorBit_ge {p : Fin N} (h1 : ¬ (p : ℕ) < ℓ) (h2 : ¬ (p : ℕ) < ℓ + t) :
    xorBit (S.emb t σ w) p = false := by
  have ht (c : Fin 3) : S.tgt t c p = S.g0 := by
    unfold tgt
    simp only [h1, ↓reduceDIte, h2, ↓reduceIte]
  unfold xorBit
  rw [selBit_emb, selBit_emb, selBit_emb, ht, ht, ht, groupOut_g0]
  rfl

theorem xorWeight_emb (hN : ℓ + t ≤ N) :
    xorWeight (S.emb (N := N) t σ w) = hammingDist (wordXor (w 0) (w 1)) (w 2) + t := by
  let F : ℕ → ℕ := fun p => if h : p < ℓ then
    (if wordXor (w 0) (w 1) ⟨p, h⟩ ≠ w 2 ⟨p, h⟩ then 1 else 0)
    else if p < ℓ + t then 1 else 0
  have hbool : ∀ a b c : Bool,
      (if ((a ^^ b) ^^ c) = true then 1 else 0) = if (a ^^ b) ≠ c then 1 else 0 := by decide
  have hF : ∀ p : Fin N, (if xorBit (S.emb t σ w) p = true then 1 else 0) = F p := by
    intro p
    by_cases h1 : (p : ℕ) < ℓ
    · simp only [F, h1, ↓reduceDIte, xorBit_lt h1, wordXor]
      exact hbool _ _ _
    · by_cases h2 : (p : ℕ) < ℓ + t
      · simp only [F, h1, ↓reduceDIte, h2, ↓reduceIte, xorBit_mid h1 h2]
      · simp only [F, h1, ↓reduceDIte, h2, ↓reduceIte, xorBit_ge h1 h2, Bool.false_eq_true]
  have hA : ∑ p ∈ range ℓ, F p = hammingDist (wordXor (w 0) (w 1)) (w 2) := by
    rw [← Fin.sum_univ_eq_sum_range, hammingDist, card_filter]
    refine sum_congr rfl fun i _ => ?_
    simp only [F, i.isLt, ↓reduceDIte, Fin.eta]
  have hB : ∑ p ∈ Ico ℓ (ℓ + t), F p = t := by
    rw [sum_congr rfl (g := fun _ => 1) fun p hp => ?_, sum_const, Nat.card_Ico, smul_eq_mul]
    · omega
    · obtain ⟨hp1, hp2⟩ := mem_Ico.mp hp
      simp only [F, Nat.not_lt.mpr hp1, ↓reduceDIte, hp2, ↓reduceIte]
  have hC : ∑ p ∈ Ico (ℓ + t) N, F p = 0 := by
    refine sum_eq_zero fun p hp => ?_
    obtain ⟨hp1, -⟩ := mem_Ico.mp hp
    have h1 : ¬ p < ℓ := by omega
    simp only [F, h1, ↓reduceDIte, Nat.not_lt.mpr hp1, ↓reduceIte]
  unfold xorWeight
  rw [card_filter, sum_congr rfl fun p _ => hF p, Fin.sum_univ_eq_sum_range,
    ← sum_range_add_sum_Ico _ hN, ← sum_range_add_sum_Ico _ (Nat.le_add_right ℓ t), hA, hB, hC,
    add_zero]

/-! ### One word per coordinate and per gate -/

variable {V : Type} {ι : Var k N L → V}

theorem ext_emb_congr (hι : Function.Injective ι) {v : V}
    (H : ∀ c i, v = ι (Var.val (S.R c i)) → w c i = w' c i) :
    ext ι (S.emb t σ w) v = ext ι (S.emb t σ w') v := by
  by_cases hv : ∃ u, ι u = v
  · obtain ⟨u, rfl⟩ := hv
    rw [ext_apply hι, ext_apply hι]
    exact emb_congr fun c i hu => H c i (congrArg ι hu)
  · unfold ext
    rw [Function.extend_apply' _ _ _ hv, Function.extend_apply' _ _ _ hv]

theorem oneWord_coord (hι : Function.Injective ι) (t : ℕ) (σ : Fin L → Bool) (v : V) :
    OneWord fun x y z => ext ι (S.emb t σ ![x, y, z]) v := by
  by_cases h : ∃ c i, v = ι (Var.val (S.R c i))
  · obtain ⟨c, i, rfl⟩ := h
    refine oneWord_of (fun w => ext ι (S.emb t σ w) _) c fun w w' hw => ?_
    refine ext_emb_congr hι fun c' i' hv => ?_
    have h1 : S.R c i = S.R c' i' := Sum.inl.inj (Sum.inl.inj (hι hv))
    obtain ⟨rfl, rfl⟩ := S.inj _ _ _ _ (congrArg Prod.fst h1)
    rw [hw]
  · refine oneWord_of (fun w => ext ι (S.emb t σ w) v) 0 fun w w' _ => ?_
    exact ext_emb_congr hι fun c i hv => absurd ⟨c, i, hv⟩ h

theorem oneWord_gate [DecidableEq V] {Γ : Type} (bottom : Γ → BGate V)
    (hι : Function.Injective ι) (t : ℕ) (σ : Fin L → Bool)
    (hna : ∀ c c' i i', c ≠ c' →
      ¬ adjR bottom (fun a : Site k => ι (Var.val a)) S.ρ (S.R c i) (S.R c' i')) (g : Γ) :
    OneWord fun x y z => (bottom g).eval (ext ι (S.emb t σ ![x, y, z])) := by
  by_cases hk : (bottom g).Killed (fun a : Site k => ι (Var.val a)) S.ρ
  · refine Or.inl ⟨fun _ => (bottom g).isOr, fun x y z => ?_⟩
    refine (bottom g).eval_of_killed _ hk _ fun a ha => ?_
    show ext ι _ (ι (Var.val a)) = _
    rw [ext_apply hι]
    exact valOf_pinned ha
  · obtain ⟨c0, hc0⟩ : ∃ c0 : Fin 3, ∀ c, c ≠ c0 → ∀ i,
        S.R c i ∉ (bottom g).dvars (fun a : Site k => ι (Var.val a)) := by
      by_cases hex : ∃ c i, S.R c i ∈ (bottom g).dvars (fun a : Site k => ι (Var.val a))
      · obtain ⟨c0, i0, h0⟩ := hex
        refine ⟨c0, fun c hc i hi => hna c c0 i i0 hc ⟨fun h => ?_, g, hk, hi, h0⟩⟩
        exact hc (S.inj _ _ _ _ (congrArg Prod.fst h)).1
      · exact ⟨0, fun c _ i hi => hex ⟨c, i, hi⟩⟩
    refine oneWord_of (fun w => (bottom g).eval (ext ι (S.emb t σ w))) c0 fun w w' hw => ?_
    refine (bottom g).eval_congr_lits fun p hp => ext_emb_congr hι fun c i hv => ?_
    by_cases hc : c = c0
    · rw [hc, hw]
    · refine absurd (mem_filter.mpr ⟨mem_univ _, p.2, ?_⟩) (hc0 c hc i)
      show (ι (Var.val (S.R c i)), p.2) ∈ _
      rw [← hv]
      exact hp

end Sel

/-! ### The restriction lemma -/

private lemma pow_bound_aux : ∀ k : ℕ, 200 ≤ k → 200 * k ^ 3 ≤ 2 ^ k := by
  intro k hk
  induction k, hk using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    have h : (k + 1) ^ 3 ≤ 2 * k ^ 3 := by nlinarith [mul_le_mul hk hk (by norm_num) (Nat.zero_le k)]
    have h2 : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
    omega

private theorem select_words {k m' L d r : ℕ} {V Γ : Type} [Fintype V] [DecidableEq V] [Fintype Γ]
    (bottom : Γ → BGate V) (ι : Var k (16 * m') L → V)
    (hk : 200 ≤ k) (hd : 1 ≤ d) (hdk : d ≤ 4 * k ^ 2) (hr : r = d * k)
    (hG : 10 ^ 7 * d * Fintype.card Γ ≤ (4 ^ k) ^ 2) :
    ∃ S : Sel k (16 * r), ∀ c c' i i', c ≠ c' →
      ¬ adjR bottom (fun a : Site k => ι (Var.val a)) S.ρ (S.R c i) (S.R c' i') := by
  classical
  have hcard : Fintype.card (Site k) = 4 ^ k := by
    rw [Fintype.card_prod, Fintype.card_fin, ← mul_pow]; norm_num
  obtain ⟨ρ, hρ⟩ := exists_value_restriction bottom (fun a : Site k => ι (Var.val a)) (10 ^ 7 * d)
    (by rw [hcard]; exact hG)
  rw [hcard] at hρ
  have hWn : (freeSet ρ).card ≤ 4 ^ k := by rw [← hcard]; exact card_le_univ _
  have hpos : 0 < 4 ^ k := by positivity
  have hW : 5 * 4 ^ k ≤ 12 * (freeSet ρ).card := by
    by_contra hlt
    have := Nat.mul_le_mul_left (4 ^ k) hWn
    nlinarith
  have hP : 3 * (10 ^ 7 * d) * ((freeSet ρ ×ˢ freeSet ρ).filter fun p =>
      adjR bottom (fun a : Site k => ι (Var.val a)) ρ p.1 p.2).card ≤ 56 * (4 ^ k) ^ 2 := by
    have := Nat.mul_le_mul_left (4 ^ k) hWn
    nlinarith
  have hgrp : ∀ g : Fin (2 ^ k), ((freeSet ρ).filter fun v : Site k => v.1 = g).card ≤ 2 ^ k := by
    intro g
    have h := card_le_card_of_injOn (s := (freeSet ρ).filter fun v : Site k => v.1 = g)
      (t := (univ : Finset (Fin (2 ^ k)))) Prod.snd (fun _ _ => mem_univ _) (by
        intro a ha b hb hab
        have ha' := (mem_filter.mp (mem_coe.mp ha)).2
        have hb' := (mem_filter.mp (mem_coe.mp hb)).2
        exact Prod.ext (ha'.trans hb'.symm) hab)
    simpa using h
  obtain ⟨X, Y, Z, s, hX, hY, hZ, hs, hinj, hna⟩ := exists_three_lists (ℓ := 16 * r)
    (Prod.fst : Site k → Fin (2 ^ k)) (adjR bottom (fun a : Site k => ι (Var.val a)) ρ)
    (adjR_symm bottom _ ρ) (freeSet ρ) hk hd hdk (by rw [hr]; ring) hgrp hW hP
  -- an unused group
  have hsmall : 3 * (16 * r) + 1 < 2 ^ k := by
    have h1 := pow_bound_aux k hk
    have h2 : r ≤ 4 * k ^ 3 := by
      rw [hr]
      calc d * k ≤ 4 * k ^ 2 * k := Nat.mul_le_mul_right _ hdk
        _ = _ := by ring
    have h3 : 1 ≤ k ^ 3 := Nat.one_le_pow _ _ (by omega)
    omega
  obtain ⟨g0, hg0⟩ : ∃ g0 : Fin (2 ^ k), ∀ a : (Fin (16 * r) ⊕ Fin (16 * r) ⊕ Fin (16 * r)) ⊕ Unit,
      (Sum.elim (Sum.elim X (Sum.elim Y Z)) (fun _ => s) a).1 ≠ g0 := by
    by_contra h
    push Not at h
    have h' := Fintype.card_le_of_surjective _ h
    simp only [Fintype.card_fin, Fintype.card_sum, Fintype.card_unit] at h'
    omega
  let q : Fin 3 → Fin (16 * r) → (Fin (16 * r) ⊕ Fin (16 * r) ⊕ Fin (16 * r)) ⊕ Unit :=
    fun c i => ![.inl (.inl i), .inl (.inr (.inl i)), .inl (.inr (.inr i))] c
  have hq : ∀ c i c' i', q c i = q c' i' → c = c' ∧ i = i' := by
    intro c i c' i'
    fin_cases c <;> fin_cases c' <;> simp [q]
  have hqs : ∀ c i, q c i ≠ .inr () := by
    intro c i
    fin_cases c <;> simp [q]
  let S : Sel k (16 * r) :=
    { R := fun c i => Sum.elim (Sum.elim X (Sum.elim Y Z)) (fun _ => s) (q c i)
      s := s
      g0 := g0
      ρ := ρ
      inj := fun c i c' i' h => hq c i c' i' (hinj h)
      hs := fun c i h => hqs c i (hinj (a₂ := .inr ()) h)
      hg := fun c i => hg0 _
      hsg := hg0 (.inr ())
      freeR := by
        intro c i
        fin_cases c
        · exact (mem_filter.mp (hX i)).2
        · exact (mem_filter.mp (hY i)).2
        · exact (mem_filter.mp (hZ i)).2
      freeS := (mem_filter.mp hs).2 }
  have hna' : ∀ c c' i i', c ≠ c' →
      ¬ adjR bottom (fun a : Site k => ι (Var.val a)) S.ρ (S.R c i) (S.R c' i') := by
    intro c c' i i' hne h
    fin_cases c <;> fin_cases c'
    · exact hne rfl
    · exact (hna i i').1 h
    · exact (hna i i').2.1 h
    · exact (hna i' i).1 (adjR_symm _ _ _ _ _ h)
    · exact hne rfl
    · exact (hna i i').2.2 h
    · exact (hna i' i).2.1 (adjR_symm _ _ _ _ _ h)
    · exact (hna i' i).2.2 (adjR_symm _ _ _ _ _ h)
    · exact hne rfl
  exact ⟨S, hna'⟩

/-- Lemma 4 with an actual literal restriction. Each word bit has its own input;
all other coordinates (including padding) are constant. -/
theorem three_words_literal {k m' L d r : ℕ} {V Γ : Type} [Fintype V] [DecidableEq V] [Fintype Γ]
    (bottom : Γ → BGate V) (ι : Var k (16 * m') L → V) (hι : Function.Injective ι)
    (hk : 200 ≤ k) (hd : 1 ≤ d) (hdk : d ≤ 4 * k ^ 2) (hr : r = d * k) (hrm : r ≤ m')
    (hG : 10 ^ 7 * d * Fintype.card Γ ≤ (4 ^ k) ^ 2) (σ : Fin L → Bool) :
    ∃ (e : BitWord (16 * r) → BitWord (16 * r) → BitWord (16 * r) → (Var k (16 * m') L → Bool))
      (f : Fin 3 × Fin (16 * r) ↪ V),
      (∀ x y z c i, ext ι (e x y z) (f (c,i)) = ![x,y,z] c i) ∧
      (∀ v, v ∉ Set.range f → ∃ b, ∀ x y z, ext ι (e x y z) v = b) ∧
      (∀ x y z a, e x y z (.aux a) = σ a) ∧
      (∀ x y z, xorWeight (e x y z) ≤ m' ↔ hammingDist (wordXor x y) z ≤ r) ∧
      (∀ g, OneWord fun x y z => (bottom g).eval (ext ι (e x y z))) ∧
      (∀ v, OneWord fun x y z => ext ι (e x y z) v) := by
  obtain ⟨S, hna⟩ := select_words bottom ι hk hd hdk hr hG
  let f : Fin 3 × Fin (16 * r) ↪ V :=
    ⟨fun p => ι (Var.val (S.R p.1 p.2)), by
      intro p q h
      have h₁ := S.inj p.1 p.2 q.1 q.2
        (congrArg Prod.fst (Sum.inl.inj (Sum.inl.inj (hι h))))
      exact Prod.ext h₁.1 h₁.2⟩
  refine ⟨fun x y z => S.emb (m' - r) σ ![x, y, z], f, ?_, ?_, fun x y z a => rfl, ?_,
    fun g => Sel.oneWord_gate bottom hι (m' - r) σ hna g,
    fun v => Sel.oneWord_coord hι (m' - r) σ v⟩
  · intro x y z c i
    change ext ι _ (ι (Var.val (S.R c i))) = _
    rw [ext_apply hι]
    exact Sel.valOf_R c i
  · intro v hv
    refine ⟨ext ι (S.emb (m' - r) σ (fun _ _ => false)) v, fun _ _ _ => ?_⟩
    exact Sel.ext_emb_congr hι fun c i h => (hv ⟨(c,i), h.symm⟩).elim
  intro x y z
  have hw := Sel.xorWeight_emb (S := S) (N := 16 * m') (t := m' - r) (σ := σ) (w := ![x, y, z])
    (by omega)
  rw [hw]
  show hammingDist (wordXor x y) z + (m' - r) ≤ m' ↔ _
  omega

theorem three_words {k m' L d r : ℕ} {V Γ : Type} [Fintype V] [DecidableEq V] [Fintype Γ]
    (bottom : Γ → BGate V) (ι : Var k (16 * m') L → V) (hι : Function.Injective ι)
    (hk : 200 ≤ k) (hd : 1 ≤ d) (hdk : d ≤ 4 * k ^ 2) (hr : r = d * k) (hrm : r ≤ m')
    (hG : 10 ^ 7 * d * Fintype.card Γ ≤ (4 ^ k) ^ 2) (σ : Fin L → Bool) :
    ∃ e : BitWord (16 * r) → BitWord (16 * r) → BitWord (16 * r) → (Var k (16 * m') L → Bool),
      (∀ x y z a, e x y z (.aux a) = σ a) ∧
      (∀ x y z, xorWeight (e x y z) ≤ m' ↔ hammingDist (wordXor x y) z ≤ r) ∧
      (∀ g, OneWord fun x y z => (bottom g).eval (ext ι (e x y z))) ∧
      (∀ v, OneWord fun x y z => ext ι (e x y z) v) := by
  obtain ⟨e, _, _, _, h⟩ := three_words_literal bottom ι hι hk hd hdk hr hrm hG σ
  exact ⟨e, h⟩

end VectorScores
