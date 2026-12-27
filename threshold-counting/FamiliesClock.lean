module

public import ClockList
public import FamiliesTables

@[expose] public section

/-! Instrumented twins, in the cost model of `ClockModel.lean`, of the list
operations used by the algorithm of Theorem 5: filling a table, the product
`total`, the supported candidates, the first minimum and the coordinate
search. Each twin has a value lemma (it computes the pure function) and a
charge bound. `opB G` bounds the charge of one arithmetic operation on
operands that fit in `G` bits. -/


namespace ThresholdCounting.Families
open Counted Finset ProductPanel

/-- Charge of one rational operation on operands fitting in `G` bits. -/
abbrev opB (G : ℕ) : ℕ := (4 * G + 5) ^ 2

lemma opCost_fit {x y : ℚ} {a b G : ℕ} (hx : Fits x a) (hy : Fits y b) (ha : a ≤ G)
    (hb : b ≤ G) : opCost x y ≤ opB G := opCost_le' hx hy ha hb

section Combinators
variable {P : Type}

/-- Fill a table, possibly of dependent type, one stored entry per listed key. -/
def cfillD [DecidableEq P] {Q : P → Type} (v : ∀ p, Counted (Q p)) (d : ∀ p, Q p) :
    List P → Counted (∀ p, Q p)
  | [] => pure d
  | p :: ps => do
    let r ← v p
    let rest ← cfillD v d ps
    tick 1
    pure (Function.update rest p r)

lemma cfillD_apply [DecidableEq P] {Q : P → Type} (v : ∀ p, Counted (Q p)) (d : ∀ p, Q p)
    (l : List P) (p : P) (hp : p ∈ l) : (cfillD v d l).val p = (v p).val := by
  induction l with
  | nil => simp at hp
  | cons q qs ih =>
    simp only [cfillD, bind_val, pure_val]
    by_cases e : p = q
    · subst e
      simp
    · rw [Function.update_of_ne e]
      exact ih (by simpa [e] using hp)

lemma cfillD_val [DecidableEq P] {Q : P → Type} (v : ∀ p, Counted (Q p)) (d : ∀ p, Q p)
    (o : Order P) : (cfillD v d o.items).val = fun p => (v p).val :=
  funext fun p => cfillD_apply v d _ p (o.all p)

lemma cfillD_cost [DecidableEq P] {Q : P → Type} (v : ∀ p, Counted (Q p)) (d : ∀ p, Q p)
    (l : List P) {c : ℕ} (hc : ∀ p, (v p).cost ≤ c) :
    (cfillD v d l).cost ≤ l.length * (c + 1) := by
  induction l with
  | nil => simp [cfillD]
  | cons q qs ih =>
    have h1 := hc q
    simp only [cfillD, bind_cost, tick_cost, pure_cost, List.length_cons]
    rw [Nat.succ_mul]
    omega

/-- The product `∏ (1 + u a)` over a list. -/
def ctotal (u : P → ℚ) : List P → Counted ℚ
  | [] => pure 1
  | a :: as => do
    let r ← ctotal u as
    let t ← cadd 1 (u a)
    cmul t r

lemma ctotal_val (u : P → ℚ) (l : List P) :
    (ctotal u l).val = (l.map fun a => 1 + u a).prod := by
  induction l with
  | nil => rfl
  | cons a as ih => simp [ctotal, ih]

lemma ctotal_fits (u : P → ℚ) (l : List P) {s : ℕ} (hs : ∀ a, Fits (u a) s) :
    Fits (ctotal u l).val ((s + 1) * l.length) := by
  induction l with
  | nil => exact Fits.one.mono (Nat.zero_le _)
  | cons a as ih =>
    have h := (Fits.one.add (hs a)).mul ih
    simp only [ctotal, bind_val, cadd_val, cmul_val, List.length_cons]
    exact h.mono (by rw [Nat.mul_succ]; omega)

lemma ctotal_cost (u : P → ℚ) (l : List P) {s G : ℕ} (hs : ∀ a, Fits (u a) s)
    (hG : (s + 1) * l.length ≤ G) : (ctotal u l).cost ≤ l.length * (2 * opB G) := by
  induction l with
  | nil => simp [ctotal]
  | cons a as ih =>
    rw [List.length_cons, Nat.mul_succ] at hG
    have s1 : s + 1 ≤ G := le_trans (Nat.le_add_left _ _) hG
    have tailG : (s + 1) * as.length ≤ G := le_trans (Nat.le_add_right _ _) hG
    have h1 := ih tailG
    have h2 := opCost_fit Fits.one (hs a) (Nat.zero_le G) (by omega : s ≤ G)
    have h3 := opCost_fit (Fits.one.add (hs a)) (ctotal_fits u as hs) (by omega : 0 + s + 1 ≤ G)
      tailG
    simp only [ctotal, bind_cost, cadd_cost, cmul_cost, cadd_val, List.length_cons]
    rw [Nat.succ_mul]
    omega

/-- The listed symbols of positive probability, in order. -/
def ccandidates (w : P → ℚ) : List P → Counted (List P)
  | [] => pure []
  | a :: as => do
    let t ← clt 0 (w a)
    let r ← ccandidates w as
    tick 1
    pure (if t then a :: r else r)

lemma ccandidates_val (w : P → ℚ) (l : List P) :
    (ccandidates w l).val = l.filter fun a => decide (0 < w a) := by
  induction l with
  | nil => rfl
  | cons a as ih => simp [ccandidates, List.filter_cons, ih]

lemma ccandidates_cost (w : P → ℚ) (l : List P) {G : ℕ} (hw : ∀ a, Fits (w a) G) :
    (ccandidates w l).cost ≤ l.length * (opB G + 1) := by
  induction l with
  | nil => simp [ccandidates]
  | cons a as ih =>
    have h := opCost_fit (Fits.zero (n := 0)) (hw a) (Nat.zero_le G) le_rfl
    simp only [ccandidates, bind_cost, clt_cost, tick_cost, pure_cost, List.length_cons]
    rw [Nat.succ_mul]
    omega

lemma csum_costG (f : P → Counted ℚ) (l : List P) {c s G : ℕ} (hc : ∀ p ∈ l, (f p).cost ≤ c)
    (hs : ∀ p ∈ l, Fits (f p).val s) (hG : (s + 1) * l.length ≤ G) :
    (csum f l).cost ≤ l.length * (c + opB G) := by
  refine (csum_cost f l hc hs).trans ?_
  rcases Nat.eq_zero_or_pos l.length with z | pos
  · simp [sumB, z]
  have s1 : s + 1 ≤ G := le_trans (Nat.le_mul_of_pos_right _ pos) hG
  refine Nat.mul_le_mul_left _ (Nat.add_le_add_left (Nat.pow_le_pow_left ?_ 2) c)
  generalize (s + 1) * l.length = X at hG ⊢
  omega

lemma cfirstMinimum_costG (cost : P → Counted ℚ) (p : P) (l : List P) {c G : ℕ}
    (hc : ∀ p, (cost p).cost ≤ c) (hs : ∀ p, Fits (cost p).val G) :
    (cfirstMinimum cost p l).cost ≤ l.length * (2 * c + opB G) := by
  refine (cfirstMinimum_cost cost p l hc hs).trans (Nat.mul_le_mul_left _
    (Nat.add_le_add_left (Nat.pow_le_pow_left (by omega) 2) _))

/-- The first supported symbol of least score. -/
def cpick (w : P → ℚ) (score : P → Counted ℚ) (letters : Roster P) : Counted P := do
  let l ← ccandidates w (letters.head :: letters.tail)
  match l with
  | [] => pure letters.head
  | c :: cs => cfirstMinimum score c cs

lemma cpick_val (w : P → ℚ) (score : P → Counted ℚ) (letters : Roster P) :
    (cpick w score letters).val = pickLetter w (fun b => (score b).val) letters := by
  unfold cpick pickLetter candidates
  simp only [bind_val, ccandidates_val]
  generalize List.filter _ _ = l
  cases l with
  | nil => rfl
  | cons c cs => exact cfirstMinimum_val score c cs

lemma cpick_cost (w : P → ℚ) (score : P → Counted ℚ) (letters : Roster P) {c G al : ℕ}
    (hw : ∀ a, Fits (w a) G) (hc : ∀ p, (score p).cost ≤ c)
    (hs : ∀ p, Fits (score p).val G) (hl : letters.tail.length + 1 ≤ al) :
    (cpick w score letters).cost ≤ al * (opB G + 1) + al * (2 * c + opB G) := by
  unfold cpick
  simp only [bind_cost]
  have h1 := (ccandidates_cost w (letters.head :: letters.tail) hw).trans
    (Nat.mul_le_mul_right _ (by simpa using hl))
  refine Nat.add_le_add h1 ?_
  have len : (ccandidates w (letters.head :: letters.tail)).val.length ≤ al := by
    rw [ccandidates_val]
    exact (List.length_filter_le _ _).trans (by simpa using hl)
  generalize (ccandidates w (letters.head :: letters.tail)).val = l at len
  cases l with
  | nil => simp
  | cons c' cs =>
    refine (cfirstMinimum_costG score c' cs hc hs).trans (Nat.mul_le_mul_right _ ?_)
    simp only [List.length_cons] at len
    omega

end Combinators

section Search
variable {I : Type} {A : I → Type} [DecidableEq I] [∀ i, DecidableEq (A i)]

/-- Twin of `search`. -/
def csearch (w : ∀ i, A i → ℚ) (letters : ∀ i, Roster (A i))
    (E : Finset I → Word A → Counted ℚ) : List I → Counted (Word A)
  | [] => pure fun i => (letters i).head
  | i :: is => do
    let x ← csearch w letters E is
    let b ← cpick (w i) (fun b => E (insert i is.toFinset) (Function.update x i b)) (letters i)
    tick 1
    pure (Function.update x i b)

omit [(i : I) → DecidableEq (A i)] in
lemma csearch_val (w : ∀ i, A i → ℚ) (letters : ∀ i, Roster (A i))
    (E : Finset I → Word A → Counted ℚ) (is : List I) :
    (csearch w letters E is).val = search w letters (fun s x => (E s x).val) is := by
  induction is with
  | nil => rfl
  | cons i is ih => simp [csearch, search, cpick_val, ih]

omit [(i : I) → DecidableEq (A i)] in
lemma csearch_cost (w : ∀ i, A i → ℚ) (letters : ∀ i, Roster (A i))
    (E : Finset I → Word A → Counted ℚ) (is : List I) {c G al : ℕ}
    (hw : ∀ i a, Fits (w i a) G) (hc : ∀ s x, (E s x).cost ≤ c)
    (hs : ∀ s x, Fits (E s x).val G) (hl : ∀ i, (letters i).tail.length + 1 ≤ al) :
    (csearch w letters E is).cost ≤
      is.length * (al * (opB G + 1) + al * (2 * c + opB G) + 1) := by
  induction is with
  | nil => simp [csearch]
  | cons i is ih =>
    have h := cpick_cost (w i)
      (fun b => E (insert i is.toFinset) (Function.update (csearch w letters E is).val i b))
      (letters i) (hw i) (fun _ => hc _ _) (fun _ => hs _ _) (hl i)
    simp only [csearch, bind_cost, tick_cost, pure_cost, List.length_cons]
    rw [Nat.succ_mul]
    omega

end Search
end ThresholdCounting.Families
