module

public import Thm8_Tree
public import FiberWeight

/-!
# Theorem 8: the exact number of messages at zero probes

Paper, "Attainment": at zero probes the exact minimal number of messages is
`∑_{j ≤ B, j ≡ B mod 2} binom(M, j)`, since distinct odd sets give distinct characters
and every indicated set occurs.
-/

set_option autoImplicit false

@[expose] public section

namespace SelectiveLookup

namespace ReadPrice

open Finset Real
open scoped Classical BigOperators

noncomputable section

variable {b B : ℕ}

private theorem tableSign_parity' (n : ℕ) : tableSign (decide (n % 2 = 1)) = (-1) ^ n := by
  rcases Nat.even_or_odd n with h | h
  · simp [tableSign, Nat.even_iff.mp h, h.neg_one_pow]
  · simp [tableSign, Nat.odd_iff.mp h, h.neg_one_pow]

private theorem prod_tableSign' (s : Finset (Word b)) (Y : Word b → Bool) :
    ∏ a ∈ s, tableSign (Y a) = (-1) ^ (s.filter fun a => Y a = true).card := by
  rw [← prod_filter_mul_prod_filter_not s (fun a => Y a = true)]
  have h1 : ∏ a ∈ s.filter (fun a => Y a = true), tableSign (Y a) =
      ∏ _a ∈ s.filter (fun a => Y a = true), (-1 : ℝ) :=
    prod_congr rfl fun a ha => by simp [tableSign, (mem_filter.1 ha).2]
  have h2 : ∏ a ∈ s.filter (fun a => ¬ Y a = true), tableSign (Y a) = 1 :=
    prod_eq_one fun a ha => by simp [tableSign, (mem_filter.1 ha).2]
  rw [h1, h2, prod_const, mul_one]

/-- The multiplicity of the word `a` among the rows of `x`. -/
def rowCount (x : Tuple b B) (a : Word b) : ℕ :=
  ∑ i, @ite ℕ (x i = a) (Classical.propDecidable _) 1 0

private theorem rowCount_eq (x : Tuple b B) (a : Word b) :
    rowCount x a = (univ.filter fun i => x i = a).card := by
  simp only [rowCount, card_filter]
  exact sum_congr rfl fun i _ => by by_cases h : x i = a <;> simp [h]

theorem rowCount_sum (x : Tuple b B) : ∑ a, rowCount x a = B := by
  simp only [rowCount]
  rw [sum_comm]
  have h : ∀ i : Fin B, (∑ a : Word b, @ite ℕ (x i = a) (Classical.propDecidable _) 1 0) = 1 := by
    intro i
    rw [sum_congr rfl fun a _ => (by by_cases h : x i = a <;> simp [h] :
      @ite ℕ (x i = a) (Classical.propDecidable _) 1 0 = if x i = a then 1 else 0)]
    simp
  simp [h]

theorem mem_fiberOdd (x : Tuple b B) (a : Word b) :
    a ∈ fiberOdd univ x ↔ Odd (rowCount x a) := by
  rw [fiberOdd, mem_filter]
  exact ⟨fun h => h.2, fun h => ⟨mem_univ a, h⟩⟩

theorem fiberOdd_card_le_rows (x : Tuple b B) : (fiberOdd univ x).card ≤ B := by
  calc (fiberOdd univ x).card = ∑ _a ∈ fiberOdd univ x, 1 := by simp
    _ ≤ ∑ a ∈ fiberOdd univ x, rowCount x a := by
        refine sum_le_sum fun a ha => ?_
        obtain ⟨k, hk⟩ := (mem_fiberOdd x a).mp ha
        omega
    _ ≤ ∑ a, rowCount x a := sum_le_sum_of_subset (subset_univ _)
    _ = B := rowCount_sum x

theorem fiberOdd_card_mod (x : Tuple b B) : (fiberOdd univ x).card % 2 = B % 2 := by
  have h1 : B % 2 = (∑ a, rowCount x a % 2) % 2 := by
    rw [← Finset.sum_nat_mod, rowCount_sum]
  have h2 : (fiberOdd univ x).card = ∑ a, rowCount x a % 2 := by
    rw [fiberOdd, card_filter]
    refine sum_congr rfl fun a _ => ?_
    show (if Odd (rowCount x a) then 1 else 0) = rowCount x a % 2
    by_cases h : Odd (rowCount x a)
    · simp [h, Nat.odd_iff.mp h]
    · simp [h, Nat.even_iff.mp (Nat.not_odd_iff_even.mp h)]
  omega

/-- An injective tuple realizes exactly its image as the odd set. -/
theorem fiberOdd_of_injective {n : ℕ} (x : Tuple b n) (hx : Function.Injective x) :
    fiberOdd univ x = univ.image x := by
  ext a
  rw [mem_fiberOdd, mem_image]
  have hle : (univ.filter fun i => x i = a).card ≤ 1 := by
    refine card_le_one.mpr fun p hp q hq => ?_
    exact hx ((mem_filter.mp hp).2.trans (mem_filter.mp hq).2.symm)
  have hcount : rowCount x a = (univ.filter fun i => x i = a).card := rowCount_eq x a
  constructor
  · intro h
    rw [hcount] at h
    have hpos : 0 < (univ.filter fun i => x i = a).card := by
      obtain ⟨k, hk⟩ := h
      omega
    obtain ⟨i, hi⟩ := card_pos.mp hpos
    exact ⟨i, mem_univ i, (mem_filter.mp hi).2⟩
  · rintro ⟨i, -, rfl⟩
    have hmem : i ∈ univ.filter fun j => x j = x i := by simp
    have hpos : 0 < (univ.filter fun j => x j = x i).card := card_pos.mpr ⟨i, hmem⟩
    rw [hcount]
    have : (univ.filter fun j => x j = x i).card = 1 := le_antisymm hle hpos
    rw [this]
    exact odd_one

/-- Two extra rows at the same word do not change the odd set. -/
theorem fiberOdd_cons2 {n : ℕ} (w : Word b) (y : Tuple b n) :
    fiberOdd univ (Fin.cons w (Fin.cons w y) : Tuple b (n + 2)) = fiberOdd univ y := by
  ext a
  rw [mem_fiberOdd, mem_fiberOdd]
  have h : rowCount (Fin.cons w (Fin.cons w y) : Tuple b (n + 2)) a
      = rowCount y a + 2 * (if w = a then 1 else 0) := by
    simp only [rowCount]
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ]
    ring_nf
  rw [h]
  generalize (if w = a then 1 else 0) = c
  simp only [Nat.odd_iff]
  omega

/-- Every set of the right size and parity is the odd set of some tuple. -/
theorem exists_tuple_fiberOdd (T : Finset (Word b)) :
    ∀ n : ℕ, T.card ≤ n → T.card % 2 = n % 2 → ∃ x : Tuple b n, fiberOdd univ x = T := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro h1 h2
    rcases eq_or_lt_of_le h1 with heq | hlt
    · subst heq
      refine ⟨fun i => ((T.equivFin.symm i : {z // z ∈ T}) : Word b), ?_⟩
      have hinj : Function.Injective
          (fun i => ((T.equivFin.symm i : {z // z ∈ T}) : Word b)) := by
        intro p q hpq
        exact T.equivFin.symm.injective (Subtype.ext hpq)
      rw [fiberOdd_of_injective _ hinj]
      ext a
      rw [mem_image]
      constructor
      · rintro ⟨i, -, rfl⟩
        exact (T.equivFin.symm i).2
      · intro ha
        exact ⟨T.equivFin ⟨a, ha⟩, mem_univ _, by simp⟩
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
      obtain ⟨y, hy⟩ := ih m (by omega) (by omega) (by omega)
      refine ⟨Fin.cons (fun _ => false) (Fin.cons (fun _ => false) y), ?_⟩
      rw [fiberOdd_cons2, hy]

/-- The sets realized as odd sets of `B` rows. -/
def oddSets (b B : ℕ) : Finset (Finset (Word b)) :=
  (univ : Finset (Tuple b B)).image (fun x => fiberOdd univ x)

theorem mem_oddSets {T : Finset (Word b)} :
    T ∈ oddSets b B ↔ T.card ≤ B ∧ T.card % 2 = B % 2 := by
  constructor
  · intro h
    obtain ⟨x, -, rfl⟩ := mem_image.mp h
    exact ⟨fiberOdd_card_le_rows x, fiberOdd_card_mod x⟩
  · rintro ⟨h1, h2⟩
    obtain ⟨x, hx⟩ := exists_tuple_fiberOdd T B h1 h2
    exact mem_image.mpr ⟨x, mem_univ x, hx⟩

theorem oddSets_card : (oddSets b B).card = oddCount (2 ^ b) B := by
  have h1 : oddSets b B
      = (univ : Finset (Finset (Word b))).filter
        (fun T => T.card ≤ B ∧ T.card % 2 = B % 2) := by
    ext T
    simp [mem_oddSets]
  have hfib : ∀ T ∈ (univ : Finset (Finset (Word b))).filter
      (fun T => T.card ≤ B ∧ T.card % 2 = B % 2), T.card ∈ range (B + 1) := by
    intro T hT
    simp only [mem_filter] at hT
    simp only [mem_range]
    omega
  rw [h1, card_eq_sum_card_fiberwise hfib]
  unfold oddCount
  refine sum_congr rfl fun j hj => ?_
  have hjB : j ≤ B := by simpa [Nat.lt_succ_iff] using hj
  by_cases hp : j % 2 = B % 2
  · have hset : ((univ : Finset (Finset (Word b))).filter
        (fun T => T.card ≤ B ∧ T.card % 2 = B % 2)).filter (fun T => T.card = j)
        = powersetCard j (univ : Finset (Word b)) := by
      ext T
      simp only [mem_filter, mem_univ, true_and, mem_powersetCard_univ]
      constructor
      · rintro ⟨-, h⟩; exact h
      · intro h; exact ⟨⟨h ▸ hjB, h ▸ hp⟩, h⟩
    rw [hset, card_powersetCard, card_univ]
    have : Fintype.card (Word b) = 2 ^ b := by simp
    rw [this]
    simp [hp]
  · have hset : ((univ : Finset (Finset (Word b))).filter
        (fun T => T.card ≤ B ∧ T.card % 2 = B % 2)).filter (fun T => T.card = j) = ∅ := by
      ext T
      simp only [mem_filter, mem_univ, true_and, notMem_empty, iff_false, not_and]
      rintro ⟨-, h2⟩ h3
      exact hp (h3 ▸ h2)
    rw [hset]
    simp [hp]

/-- Distinct odd sets give distinct characters. -/
theorem fiberOdd_eq_of_character {S T : Finset (Word b)}
    (h : ∀ g : Table b, fiberCharacter S g = fiberCharacter T g) : S = T := by
  by_contra hne
  have hsq : ∀ g : Table b, fiberCharacter S g * fiberCharacter T g = 1 := by
    intro g
    rw [← h g]
    unfold fiberCharacter
    rw [← prod_mul_distrib]
    exact prod_eq_one fun a _ => by cases hg : g a <;> norm_num [tableSign, hg]
  have hor := fiberCharacter_orthogonal S T
  rw [expect_congr rfl fun g _ => hsq g] at hor
  simp [hne] at hor

/-- **Theorem 8**, attainment paragraph: the exact minimal number of messages at zero
probes. -/
theorem theorem8_exactMessages : Theorem8ExactMessages := by
  intro b B
  rw [← oddSets_card]
  unfold exactMessages
  have hmem : (oddSets b B).card ∈ {n | ∃ (enc : Tuple b B → Fin n) (dec : Table b → Fin n → ProbeTree (Pos b B)),
      (∀ g u, (dec g u).depth ≤ 0) ∧ Exact enc dec} := by
    classical
    refine ⟨fun x => (oddSets b B).equivFin ⟨fiberOdd univ x, ?_⟩, ?_, ?_, ?_⟩
    · exact mem_image.mpr ⟨x, mem_univ x, rfl⟩
    · exact fun g u => ProbeTree.out
        (decide (Odd ((((oddSets b B).equivFin.symm u : {T // T ∈ oddSets b B}) : Finset (Word b)).filter
          fun z => g z = true).card))
    · intro g u
      simp [ProbeTree.depth]
    · intro g x
      have hsymm : (oddSets b B).equivFin.symm
          ((oddSets b B).equivFin ⟨fiberOdd univ x, mem_image.mpr ⟨x, mem_univ x, rfl⟩⟩)
          = ⟨fiberOdd univ x, mem_image.mpr ⟨x, mem_univ x, rfl⟩⟩ := by
        simp
      simp only [ProbeTree.eval, hsymm]
      have hchar := fiberCharacter_odd (univ : Finset (Fin B)) x g
      unfold fiberCharacter at hchar
      unfold lookupSign
      rw [show (decide (Odd (((fiberOdd univ x).filter fun z => g z = true).card)))
          = (decide ((((fiberOdd univ x).filter fun z => g z = true).card) % 2 = 1)) by
        simp [Nat.odd_iff]]
      rw [tableSign_parity', ← prod_tableSign', hchar]
  have hmin : ∀ n ∈ {n | ∃ (enc : Tuple b B → Fin n)
      (dec : Table b → Fin n → ProbeTree (Pos b B)),
      (∀ g u, (dec g u).depth ≤ 0) ∧ Exact enc dec}, (oddSets b B).card ≤ n := by
    rintro n ⟨enc, dec, hdep, hex⟩
    have hinj : ∀ x y : Tuple b B, enc x = enc y → fiberOdd univ x = fiberOdd univ y := by
      intro x y hxy
      refine fiberOdd_eq_of_character fun g => ?_
      have hx := hex g x
      have hy := hex g y
      rw [fiberCharacter_odd, fiberCharacter_odd]
      unfold lookupSign at hx hy
      rw [← hx, ← hy, hxy]
      congr 1
      exact ProbeTree.eval_eq_of_depth_eq_zero _ (Nat.le_zero.mp (hdep g (enc y))) _ _
    have hex2 : ∀ T : {T // T ∈ oddSets b B},
        ∃ x : Tuple b B, fiberOdd univ x = (T : Finset (Word b)) := by
      intro T
      obtain ⟨x, -, hx⟩ := mem_image.mp T.2
      exact ⟨x, hx⟩
    choose pre hpre using hex2
    have hmap : Function.Injective fun T : {T // T ∈ oddSets b B} => enc (pre T) := by
      intro S T hST
      have hfo := hinj _ _ hST
      rw [hpre S, hpre T] at hfo
      exact Subtype.ext hfo
    have := Fintype.card_le_of_injective _ hmap
    simpa [Fintype.card_coe] using this
  exact le_antisymm (Nat.sInf_le hmem) (hmin _ (Nat.sInf_mem ⟨_, hmem⟩))

end

end ReadPrice

end SelectiveLookup
