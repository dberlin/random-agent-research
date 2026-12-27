module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum

@[expose] public section

/-! Theorem 5, necessity at constant error. The two examples use uniform
finite inputs. Sampling is by index, so repeated words count repeatedly. -/

namespace ThresholdCounting.Families.Necessary
open Finset

variable {X Y : Type} [DecidableEq Y] {m : ℕ}

def probability [Fintype X] (out : X → Y) (E : Finset Y) : ℚ :=
  ((univ.filter fun x => out x ∈ E).card : ℚ) / Fintype.card X

def frequency (xs : Fin m → X) (out : X → Y) (E : Finset Y) : ℚ :=
  probability (out ∘ xs) E

def discrepancy [Fintype X] (xs : Fin m → X) (out : X → Y) (E : Finset Y) : ℚ :=
  |frequency xs out E - probability out E|

section Patterns
variable {K k : ℕ}

/-- A single uniform coordinate in `Fin K`. Each table has scope one and
entries ±1. The family has one comparison per bit of the chosen encoding. -/
def letterAnswers (code : Fin K ↪ (Fin k → Bool)) (x : Fin K) (i : Fin k) : Bool :=
  decide (0 ≤ if code x i then (1 : ℚ) else -1)

private lemma letter_eq (code : Fin K ↪ (Fin k → Bool)) : letterAnswers code = code := by
  funext x i
  unfold letterAnswers
  cases code x i <;> norm_num

/-- Every subset of the `K` encoded patterns has its uniform probability. -/
theorem letter_uniform (code : Fin K ↪ (Fin k → Bool)) (S : Finset (Fin K)) :
    probability (letterAnswers code) (S.image code) = (S.card : ℚ) / K := by
  have eq : (univ.filter fun x => code x ∈ S.image code) = S := by
    ext x
    simp [code.injective.eq_iff]
  rw [letter_eq, probability, eq, Fintype.card_fin]

/-- An event omitted by the list has mass at least `1 - m/K`. -/
theorem missed_patterns (hK : 0 < K) (code : Fin K ↪ (Fin k → Bool)) (xs : Fin m → Fin K) :
    ∃ E, frequency xs (letterAnswers code) E = 0 ∧
      1 - (m : ℚ) / K ≤ discrepancy xs (letterAnswers code) E := by
  let seen := univ.image xs
  let S := univ \ seen
  have none (j : Fin m) : letterAnswers code (xs j) ∉ S.image code := by
    rw [letter_eq]
    simp [code.injective.eq_iff, S, seen]
  have zero : frequency xs (letterAnswers code) (S.image code) = 0 := by
    simp [frequency, probability, none]
  refine ⟨S.image code, zero, ?_⟩
  rw [discrepancy, zero, letter_uniform, zero_sub, abs_neg]
  apply le_trans _ (le_abs_self _)
  have size : S.card + seen.card = K := by
    simpa [S] using card_sdiff_add_card_eq_card (subset_univ seen)
  have small : seen.card ≤ m := card_image_le.trans_eq (by simp)
  have bound : (K : ℚ) ≤ S.card + (m : ℚ) := by exact_mod_cast (by omega : K ≤ S.card + m)
  have pos : (0 : ℚ) < K := by exact_mod_cast hK
  rw [sub_le_iff_le_add, ← add_div, le_div_iff₀ pos, one_mul]
  exact bound

/-- Any `K ≥ 1` is realizable (take `k = K`, or any positive `k` with
`2^k ≥ K`). At error `ε` the one family needs at least `(1-ε)K` words. -/
theorem necessity_patterns (hK : 0 < K) (room : K ≤ 2 ^ k) :
    ∃ code : Fin K ↪ (Fin k → Bool),
      (∀ S : Finset (Fin K), probability (letterAnswers code) (S.image code) = (S.card : ℚ) / K) ∧
      ∀ {n : ℕ} (xs : Fin n → Fin K) (ε : ℚ),
        (∀ E, discrepancy xs (letterAnswers code) E ≤ ε) → (1 - ε) * K ≤ n := by
  obtain ⟨code⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin K) ≤ Fintype.card (Fin k → Bool) by simpa using room)
  refine ⟨code, letter_uniform code, ?_⟩
  intro n xs ε close
  obtain ⟨E, _, lower⟩ := missed_patterns hK code xs
  have pos : (0 : ℚ) < K := by exact_mod_cast hK
  rw [← le_div_iff₀ pos]
  linarith [close E]

/-- In particular no condition on `K` other than positivity is required. -/
theorem arbitrary_patterns (hK : 0 < K) :
    ∃ code : Fin K ↪ (Fin K → Bool),
      (∀ S : Finset (Fin K), probability (letterAnswers code) (S.image code) = (S.card : ℚ) / K) ∧
      ∀ {n : ℕ} (xs : Fin n → Fin K) (ε : ℚ),
        (∀ E, discrepancy xs (letterAnswers code) E ≤ ε) → (1 - ε) * K ≤ n :=
  necessity_patterns hK (Nat.lt_two_pow_self (n := K)).le

end Patterns

section Parities
variable {v : ℕ}

abbrev Cube (v : ℕ) := Fin v → ZMod 2
abbrev Mask (v : ℕ) := {a : Cube v // a ≠ 0}

theorem family_count (v : ℕ) : Fintype.card (Mask v) = 2 ^ v - 1 := by
  rw [Fintype.card_subtype_compl (fun a : Cube v => a = 0)]
  simp [Cube, ZMod.card]

def support (a : Mask v) : Finset (Fin v) := univ.filter fun i => a.val i ≠ 0

/-- Each subset of the mask supplies one multilinear monomial, with
coefficient `(-2)^|S|`; bits are evaluated as the rational numbers 0 and 1. -/
def parityScore (a : Mask v) (x : Cube v) : ℚ :=
  ∑ S ∈ (support a).powerset, (-2 : ℚ) ^ S.card * ∏ i ∈ S, ((x i).val : ℚ)

def parityAnswer (a : Mask v) (x : Cube v) : Bool := decide (0 ≤ parityScore a x)

theorem parity_expansion (a : Mask v) (x : Cube v) :
    parityScore a x = ∏ i ∈ support a, (1 + (-2 : ℚ) * (x i).val) := by
  rw [prod_one_add]
  simp only [parityScore, prod_mul_distrib, prod_const]

private def signBit (b : ZMod 2) : ℚ := if b = 0 then 1 else -1

private lemma sign_sum (s : Finset (Fin v)) (f : Fin v → ZMod 2) :
    signBit (∑ i ∈ s, f i) = ∏ i ∈ s, signBit (f i) := by
  have add (b c : ZMod 2) : signBit (b + c) = signBit b * signBit c := by
    have bits : ∀ y : ZMod 2, y = 0 ∨ y = 1 := by decide
    rcases bits b with rfl | rfl <;> rcases bits c with rfl | rfl <;>
      norm_num [signBit]
    decide
  induction s using Finset.induction_on with
  | empty => simp [signBit]
  | @insert i s hi ih => rw [sum_insert hi, prod_insert hi, add, ih]

theorem parity_correct (a : Mask v) (x : Cube v) :
    parityAnswer a x = decide ((∑ i, a.val i * x i) = 0) := by
  have eq : parityScore a x = signBit (∑ i, a.val i * x i) := by
    rw [parity_expansion, sign_sum, support, prod_filter]
    refine prod_congr rfl fun i _ => ?_
    have bits : ∀ y : ZMod 2, y = 0 ∨ y = 1 := by decide
    rcases bits (a.val i) with h | h <;> rcases bits (x i) with g | g <;>
      norm_num [h, g, signBit, ZMod.val_one]
  rw [parityAnswer, eq]
  unfold signBit
  split <;> simp_all

/-- Translation by one selected unit vector swaps the two answer classes. -/
theorem parity_fair (a : Mask v) (b : Bool) : probability (parityAnswer a) {b} = 1 / 2 := by
  obtain ⟨i₀, hi⟩ := Function.ne_iff.mp a.property
  have one : a.val i₀ = 1 := by
    have key : ∀ y : ZMod 2, y ≠ 0 → y = 1 := by decide
    exact key _ hi
  let e : Cube v := Pi.single i₀ 1
  let p := fun x => parityAnswer a x ∈ ({b} : Finset Bool)
  have swap (x : Cube v) : p (x + e) ↔ ¬p x := by
    have flip : ∑ i, a.val i * (x + e) i = ∑ i, a.val i * x i + 1 := by
      simp only [Pi.add_apply, mul_add, sum_add_distrib]
      congr 1
      rw [sum_eq_single i₀ (fun i _ h => by simp [e, Pi.single_eq_of_ne h]) (by simp)]
      simp [e, one]
    simp only [p, mem_singleton, parity_correct, flip]
    have key : ∀ (y : ZMod 2) (c : Bool),
        decide (y + 1 = 0) = c ↔ ¬decide (y = 0) = c := by decide
    exact key _ _
  have twice (x : Cube v) : x + e + e = x := by
    have two : e + e = 0 := by
      funext i
      have key : ∀ y : ZMod 2, y + y = 0 := by decide
      exact key _
    rw [add_assoc, two, add_zero]
  have same : (univ.filter fun x => ¬p x).card = (univ.filter p).card := by
    refine card_bij' (fun x _ => x + e) (fun x _ => x + e) ?_ ?_
      (fun x _ => twice x) (fun x _ => twice x)
    · intro x hx
      simpa only [mem_filter, mem_univ, true_and, swap] using hx
    · intro x hx
      simpa only [mem_filter, mem_univ, true_and, swap, not_not] using hx
  have all := card_filter_add_card_filter_not (s := (univ : Finset (Cube v))) p
  rw [same, card_univ] at all
  have pos : (0 : ℚ) < Fintype.card (Cube v) := by exact_mod_cast Fintype.card_pos
  change ((univ.filter p).card : ℚ) / Fintype.card (Cube v) = 1 / 2
  rw [div_eq_div_iff pos.ne' (by norm_num), one_mul, mul_two]
  exact_mod_cast all

private lemma constant_answer {n : ℕ} (hn : n < v) (xs : Fin (n + 1) → Cube v) :
    ∃ a : Mask v, ∀ j, parityAnswer a (xs j) = parityAnswer a (xs 0) := by
  let M : Matrix (Fin n) (Fin v) (ZMod 2) := fun j i => xs j.succ i - xs 0 i
  have ker : LinearMap.ker M.mulVecLin ≠ ⊥ :=
    LinearMap.ker_ne_bot_of_finrank_lt (by simpa using hn)
  obtain ⟨a, ha, ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot ker
  refine ⟨⟨a, ne⟩, fun j => Fin.cases rfl (fun k => ?_) j⟩
  have za : ∑ i, a i * (xs k.succ i - xs 0 i) = 0 := by
    have h := congrFun (LinearMap.mem_ker.mp ha) k
    simp only [M, Pi.zero_apply] at h
    rw [← h]
    exact sum_congr rfl fun i _ => mul_comm _ _
  simp only [mul_sub, sum_sub_distrib] at za
  simp only [parity_correct, sub_eq_zero.mp za]

/-- Any nonempty list of length at most `v` misses a singleton event of
true mass `1/2` in one of the nonzero parity families. -/
theorem missed_parity (hm : 0 < m) (short : m ≤ v) (xs : Fin m → Cube v) :
    ∃ (a : Mask v) (b : Bool), (∀ j, parityAnswer a (xs j) ≠ b) ∧
      frequency xs (parityAnswer a) {b} = 0 ∧ probability (parityAnswer a) {b} = 1 / 2 ∧
      discrepancy xs (parityAnswer a) {b} = 1 / 2 := by
  cases m with
  | zero => omega
  | succ n =>
    obtain ⟨a, eq⟩ := constant_answer (show n < v from short) xs
    let b := !(parityAnswer a (xs 0))
    have none (j) : parityAnswer a (xs j) ≠ b := by rw [eq j]; simp [b]
    have zero : frequency xs (parityAnswer a) {b} = 0 := by simp [frequency, probability, none]
    refine ⟨a, b, none, zero, parity_fair a b, ?_⟩
    rw [discrepancy, zero, parity_fair]
    norm_num

theorem necessity_families (hm : 0 < m) (xs : Fin m → Cube v) {ε : ℚ} (he : ε < 1 / 2)
    (close : ∀ (a : Mask v) E, discrepancy xs (parityAnswer a) E ≤ ε) : v < m := by
  by_contra! short
  obtain ⟨a, b, _, _, _, err⟩ := missed_parity hm short xs
  exact he.not_ge (err ▸ close a {b} : 1 / 2 ≤ ε)

end Parities

#print axioms letter_uniform
#print axioms missed_patterns
#print axioms necessity_patterns
#print axioms arbitrary_patterns
#print axioms family_count
#print axioms parity_expansion
#print axioms parity_correct
#print axioms parity_fair
#print axioms missed_parity
#print axioms necessity_families

end ThresholdCounting.Families.Necessary
