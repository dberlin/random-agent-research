module

public import RationalQueries
public import FamiliesWeights

@[expose] public section

/-! Theorem 5, choosing one word. The coordinates are fixed one at a time.
At each coordinate the first supported symbol with the least estimated
conditional mean is taken. If every estimate at a supported prefix is within
`δ` of the true conditional mean, the value at the final word exceeds the
unconditional mean by at most `2 δ` per coordinate. -/


namespace ThresholdCounting.Families
open Finset ProductPanel

variable {I : Type} {A : I → Type} [DecidableEq I] [∀ i, DecidableEq (A i)]

/-- Make the coordinates in `s` deterministic, with the symbols of `x`. The
other coordinates keep their laws. -/
def pin (w : ∀ i, A i → ℚ) (s : Finset I) (x : Word A) : ∀ i, A i → ℚ :=
  fun i a => if i ∈ s then (if a = x i then 1 else 0) else w i a

/-- The symbols of `x` on `s` have positive probability. -/
def Supported (w : ∀ i, A i → ℚ) (s : Finset I) (x : Word A) : Prop :=
  ∀ j ∈ s, 0 < w j (x j)

lemma pin_empty (w : ∀ i, A i → ℚ) (x : Word A) : pin w ∅ x = w := by
  funext i a
  simp [pin]

lemma pin_nonneg {w : ∀ i, A i → ℚ} (hw : ∀ i a, 0 ≤ w i a) (s : Finset I) (x : Word A)
    (i : I) (a : A i) : 0 ≤ pin w s x i a := by
  unfold pin
  split
  · split <;> simp
  · exact hw i a

lemma pin_total [∀ i, Fintype (A i)] {w : ∀ i, A i → ℚ} (total : ∀ i, ∑ a, w i a = 1)
    (s : Finset I) (x : Word A) (i : I) : ∑ a, pin w s x i a = 1 := by
  unfold pin
  split
  · simp
  · exact total i

section Pick
variable {P : Type}

lemma firstMinimum_mem (cost : P → ℚ) (p : P) (ps : List P) :
    firstMinimum cost p ps ∈ p :: ps := by
  induction ps generalizing p with
  | nil => simp [firstMinimum]
  | cons q qs ih =>
    rw [firstMinimum]
    split
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ih q)

/-- The supported symbols, in the order of the roster. -/
def candidates (w : P → ℚ) (letters : Roster P) : List P :=
  (letters.head :: letters.tail).filter fun a => decide (0 < w a)

/-- The first supported symbol of least score. -/
def pickLetter (w score : P → ℚ) (letters : Roster P) : P :=
  match candidates w letters with
  | [] => letters.head
  | c :: cs => firstMinimum score c cs

theorem pickLetter_spec [Fintype P] (w score : P → ℚ) (letters : Roster P)
    (hw : ∀ a, 0 ≤ w a) (total : ∑ a, w a = 1) :
    0 < w (pickLetter w score letters) ∧
      ∀ b, 0 < w b → score (pickLetter w score letters) ≤ score b := by
  have mem (b : P) : b ∈ candidates w letters ↔ 0 < w b := by
    simp [candidates, List.mem_filter, letters.all b]
  obtain ⟨b, hb⟩ : ∃ b, 0 < w b := by
    by_contra none
    have z : ∑ a, w a = 0 :=
      sum_eq_zero fun a _ => le_antisymm (not_lt.mp fun h => none ⟨a, h⟩) (hw a)
    rw [z] at total
    exact zero_ne_one total
  unfold pickLetter
  generalize e : candidates w letters = l at mem
  cases l with
  | nil => exact absurd ((mem b).mpr hb) (by simp)
  | cons c cs =>
    exact ⟨(mem _).mp (firstMinimum_mem score c cs),
      fun a ha => firstMinimum_le score c cs a ((mem a).mpr ha)⟩

end Pick

/-- Fix the listed coordinates, last one first. `E s x` is the estimated mean
when the coordinates in `s` are pinned to the symbols of `x`. -/
def search (w : ∀ i, A i → ℚ) (letters : ∀ i, Roster (A i)) (E : Finset I → Word A → ℚ) :
    List I → Word A
  | [] => fun i => (letters i).head
  | i :: is =>
    let x := search w letters E is
    Function.update x i
      (pickLetter (w i) (fun b => E (insert i is.toFinset) (Function.update x i b)) (letters i))

variable [Fintype I] [∀ i, Fintype (A i)]

/-- The mean of a rational function of the word under a product law. -/
def mean (w : ∀ i, A i → ℚ) (f : Word A → ℚ) : ℚ := ∑ y, wordMass w y * f y

omit [(i : I) → DecidableEq (A i)] in
lemma eventMass_eq_mean (w : ∀ i, A i → ℚ) (accept : Word A → Bool) :
    eventMass w accept = mean w fun y => if accept y then 1 else 0 := by
  unfold eventMass mean
  exact sum_congr rfl fun y _ => by by_cases h : accept y = true <;> simp [h]

/-- A parent is the average of its children, including children of mass zero. -/
theorem mean_split (w : ∀ i, A i → ℚ) (s : Finset I) (x : Word A) (i : I) (hi : i ∉ s)
    (f : Word A → ℚ) :
    mean (pin w s x) f =
      ∑ b, w i b * mean (pin w (insert i s) (Function.update x i b)) f := by
  unfold mean
  simp only [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun y _ => ?_
  have h (b : A i) : w i b * wordMass (pin w (insert i s) (Function.update x i b)) y =
      if y i = b then wordMass (pin w s x) y else 0 := by
    unfold wordMass
    rw [← mul_prod_erase univ _ (mem_univ i),
      ← mul_prod_erase univ (fun j => pin w s x j (y j)) (mem_univ i)]
    have rest : ∏ j ∈ univ.erase i, pin w (insert i s) (Function.update x i b) j (y j) =
        ∏ j ∈ univ.erase i, pin w s x j (y j) := by
      refine prod_congr rfl fun j hj => ?_
      have ne := (mem_erase.mp hj).1
      simp [pin, ne]
    rw [rest]
    by_cases e : y i = b
    · subst e
      simp [pin, hi]
    · simp [pin, hi, e]
  simp only [← mul_assoc, h, ← sum_mul]
  simp

omit [(i : I) → Fintype (A i)] in
lemma wordMass_pin_univ (w : ∀ i, A i → ℚ) (x y : Word A) :
    wordMass (pin w univ x) y = if y = x then 1 else 0 := by
  unfold wordMass
  split
  next e => subst e; simp [pin]
  next ne =>
    obtain ⟨j, hj⟩ := Function.ne_iff.mp ne
    exact prod_eq_zero (mem_univ j) (by simp [pin, hj])

theorem mean_full (w : ∀ i, A i → ℚ) (x : Word A) (f : Word A → ℚ) :
    mean (pin w univ x) f = f x := by
  unfold mean
  simp [wordMass_pin_univ]

variable {w : ∀ i, A i → ℚ} {letters : ∀ i, Roster (A i)} {E : Finset I → Word A → ℚ}
    {f : Word A → ℚ} {δ : ℚ}

theorem search_spec (hw : ∀ i a, 0 ≤ w i a) (total : ∀ i, ∑ a, w i a = 1)
    (good : ∀ s x, Supported w s x → |E s x - mean (pin w s x) f| ≤ δ)
    (is : List I) (nd : is.Nodup) :
    Supported w is.toFinset (search w letters E is) ∧
      mean (pin w is.toFinset (search w letters E is)) f ≤ mean w f + is.length * (2 * δ) := by
  induction is with
  | nil => simp [Supported, pin_empty]
  | cons i is ih =>
    obtain ⟨hi, tail⟩ := List.nodup_cons.mp nd
    obtain ⟨supp, old⟩ := ih tail
    let x := search w letters E is
    let s := insert i is.toFinset
    let y := fun b => Function.update x i b
    let score := fun b => E s (y b)
    let a := pickLetter (w i) score (letters i)
    obtain ⟨pos, best⟩ := pickLetter_spec (w i) score (letters i) (hw i) (total i)
    have child (b : A i) (hb : 0 < w i b) : Supported w s (y b) := by
      intro j hj
      rcases mem_insert.mp hj with rfl | hj'
      · simpa only [y, Function.update_self] using hb
      · rw [show y b j = x j from
          Function.update_of_ne (fun e => hi (List.mem_toFinset.mp (e ▸ hj'))) _ _]
        exact supp j hj'
    have fin : Supported w (i :: is).toFinset (search w letters E (i :: is)) := by
      rw [List.toFinset_cons]
      exact child a pos
    refine ⟨fin, ?_⟩
    let p := fun b => mean (pin w s (y b)) f
    have step : p a - 2 * δ ≤ mean (pin w is.toFinset x) f := by
      rw [mean_split w _ x i (by simpa using hi)]
      calc
        _ = ∑ b, w i b * (p a - 2 * δ) := by rw [← sum_mul, total, one_mul]
        _ ≤ _ := by
          refine sum_le_sum fun b _ => ?_
          rcases (hw i b).eq_or_lt with zero | hb
          · simp [← zero]
          apply mul_le_mul_of_nonneg_left _ hb.le
          have eb : |score b - p b| ≤ δ := good s (y b) (child b hb)
          have ea : |score a - p a| ≤ δ := good s (y a) (child a pos)
          have bb : score a ≤ score b := best b hb
          change _ ≤ p b
          linarith only [(abs_le.mp eb).2, (abs_le.mp ea).1, bb]
    rw [List.toFinset_cons]
    change p a ≤ mean w f + ((i :: is).length : ℚ) * (2 * δ)
    change mean (pin w is.toFinset x) f ≤ _ at old
    rw [List.length_cons, Nat.cast_succ]
    linarith only [old, step]

/-- The chosen word is supported and its value is at most the mean plus
`2 δ` per coordinate. -/
theorem search_word (hw : ∀ i a, 0 ≤ w i a) (total : ∀ i, ∑ a, w i a = 1)
    (good : ∀ s x, Supported w s x → |E s x - mean (pin w s x) f| ≤ δ) (io : Order I) :
    0 < wordMass w (search w letters E io.items) ∧
      f (search w letters E io.items) ≤ mean w f + Fintype.card I * (2 * δ) := by
  obtain ⟨supp, bound⟩ := search_spec (letters := letters) hw total good _ io.unique
  rw [io.complete, mean_full, io.length] at bound
  exact ⟨prod_pos fun i _ => supp i (by simp [io.complete]), bound⟩

end ThresholdCounting.Families
