module

public import FamiliesCost
public import Clock2Basic

@[expose] public section

/-! Shared setup for the two versions of Theorem 5. The only orders supplied are
those of the families, comparisons and input coordinates. In particular the
maximum is computed from the sizes of the stored answer lists, not from a
cardinality oracle. -/

namespace ThresholdCounting.FamilySetup
open Counted Finset ProductPanel

section Enumeration
variable {P : Type} [DecidableEq P]

/-- Extend each stored row both ways, paying for the read, two updates and two cells. -/
def extend (p : P) : List (P → Bool) → Counted (List (P → Bool))
  | [] => pure []
  | r :: rs => do
    let tail ← extend p rs
    tick 5
    pure (Function.update r p false :: Function.update r p true :: tail)

lemma extend_size (p : P) (rs : List (P → Bool)) :
    (extend p rs).val.length = rs.length * 2 ∧ (extend p rs).cost = 5 * rs.length := by
  induction rs with
  | nil => simp [extend]
  | cons r rs ih =>
    simp only [extend, bind_val, pure_val, bind_cost, tick_cost, pure_cost, List.length_cons]
    omega

lemma mem_extend (p : P) {rs : List (P → Bool)} {r : P → Bool} (hr : r ∈ rs) (b : Bool) :
    Function.update r p b ∈ (extend p rs).val := by
  induction rs with
  | nil => simp at hr
  | cons s rs ih =>
    simp only [extend, bind_val, pure_val, List.mem_cons]
    rcases List.mem_cons.mp hr with h | h
    · subst s; cases b <;> simp
    · exact Or.inr (Or.inr (ih h))

/-- The empty bit string has one representation, even when the family has no comparisons. -/
def rows : List P → Counted (List (P → Bool))
  | [] => do
    tick 1
    pure [fun _ => false]
  | p :: ps => do
    tick 1
    let rs ← rows ps
    extend p rs

lemma rows_size (ps : List P) : (rows ps).val.length = 2 ^ ps.length ∧
    (rows ps).cost ≤ 6 * 2 ^ ps.length := by
  induction ps with
  | nil => simp [rows]
  | cons p ps ih =>
    simp only [rows, bind_val, bind_cost, tick_cost, List.length_cons, pow_succ,
      (extend_size p (rows ps).val).1, (extend_size p (rows ps).val).2, ih.1]
    have : 1 ≤ 2 ^ ps.length := Nat.one_le_two_pow
    exact ⟨trivial, by omega⟩

lemma rows_cover (ps : List P) (x : P → Bool) :
    ∃ y ∈ (rows ps).val, ∀ p ∈ ps, y p = x p := by
  induction ps with
  | nil => exact ⟨fun _ => false, by simp [rows], by simp⟩
  | cons p ps ih =>
    obtain ⟨y, hy, he⟩ := ih
    simp only [rows, bind_val]
    refine ⟨_, mem_extend p hy (x p), fun j hj => ?_⟩
    by_cases h : j = p
    · subst j; simp
    · rw [Function.update_of_ne h]
      exact he _ ((List.mem_cons.mp hj).resolve_left h)

lemma rows_all (o : Order P) (x : P → Bool) : x ∈ (rows o.items).val := by
  obtain ⟨y, hy, he⟩ := rows_cover o.items x
  rwa [← show y = x from funext fun p => he p (o.all p)]

lemma rows_unique [Fintype P] (o : Order P) : (rows o.items).val.Nodup := by
  let rs := (rows o.items).val
  have full : rs.toFinset = univ := by
    ext x
    exact iff_of_true (List.mem_toFinset.mpr (rows_all o x)) (mem_univ x)
  have size : rs.toFinset.card = rs.length := by
    rw [full, card_univ, Fintype.card_fun, Fintype.card_bool, show rs.length = _ from
      (rows_size o.items).1, o.length]
  exact (Multiset.toFinset_card_eq_card_iff_nodup (m := (↑rs : Multiset (P → Bool)))).mp size

end Enumeration

/-- A common charge bound for the setup arithmetic, including the final ceiling. -/
abbrev work (X : ℕ) : ℕ := (8 * (16 * X) + 13) ^ 2

lemma op_work (X : ℕ) : opB (16 * X) ≤ work X :=
  Nat.pow_le_pow_left (by omega) 2

lemma charge {X a b : ℕ} {x y : ℚ} (hx : Fits x a) (hy : Fits y b)
    (ha : a ≤ 16 * X) (hb : b ≤ 16 * X) : opCost x y ≤ work X :=
  (opCost_le' hx hy ha hb).trans (op_work X)

/-- Count the cells by charged increments. -/
def countCells {P : Type} : List P → Counted ℕ
  | [] => pure 0
  | _ :: ps => do
    tick 1
    let n ← countCells ps
    naddc n 1

lemma countCells_val {P : Type} (ps : List P) : (countCells ps).val = ps.length := by
  induction ps with
  | nil => rfl
  | cons p ps ih => simp [countCells, ih]

lemma countCells_cost {P : Type} (ps : List P) {X : ℕ} (h : ps.length ≤ X) :
    (countCells ps).cost ≤ X * (1 + work X) := by
  suffices (countCells ps).cost ≤ ps.length * (1 + work X) from
    this.trans (Nat.mul_le_mul_right _ h)
  induction ps with
  | nil => simp [countCells]
  | cons p ps ih =>
    rw [List.length_cons] at h
    have h1 := ih (by omega)
    have h2 := charge (X := X) (Fits.natSelf ps.length) (Fits.natSelf 1) (by omega) (by omega)
    simp only [countCells, bind_cost, tick_cost, naddc_cost, countCells_val, List.length_cons,
      Nat.succ_mul]
    omega

/-- Repeated doubling until `pw ≥ n`; `fuel = n` suffices also at `n = 0`. -/
def logLoop (n : ℕ) : ℕ → ℕ → ℕ → Counted ℕ
  | 0, k, _ => pure k
  | f + 1, k, pw => do
    let done ← (⟨decide (n ≤ pw), opCost n pw⟩ : Counted Bool)
    if done then pure k else do
      let k' ← naddc k 1
      let pw' ← naddc pw pw
      logLoop n f k' pw'

lemma logLoop_val (n f k : ℕ) (lo : k ≤ Nat.clog 2 n) (hi : Nat.clog 2 n ≤ k + f) :
    (logLoop n f k (2 ^ k)).val = Nat.clog 2 n := by
  induction f generalizing k with
  | zero => simp only [logLoop, pure_val]; omega
  | succ f ih =>
    by_cases h : n ≤ 2 ^ k
    · have := (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr h
      simp only [logLoop, bind_val, h, decide_true, ite_true, pure_val]
      omega
    · have := (Nat.lt_clog_iff_pow_lt (by decide : 1 < 2)).mpr (Nat.lt_of_not_ge h)
      simp only [logLoop, bind_val, h, decide_false, Bool.false_eq_true, ite_false, naddc_val]
      rw [← mul_two, ← pow_succ]
      exact ih (k + 1) (by omega) (by omega)

lemma logLoop_cost (n f k pw : ℕ) {X : ℕ} (hn : n ≤ X) (hk : k + f ≤ X) (hp : pw ≤ 2 * X) :
    (logLoop n f k pw).cost ≤ f * (3 * work X) := by
  induction f generalizing k pw with
  | zero => simp [logLoop]
  | succ f ih =>
    have h1 := charge (X := X) (Fits.natSelf n) (Fits.natSelf pw) (by omega) (by omega)
    simp only [logLoop, bind_cost, Nat.succ_mul f]
    split
    · simp only [pure_cost]; omega
    · next h =>
      have hlt : pw < n := by simpa using h
      have h2 := charge (X := X) (Fits.natSelf k) (Fits.natSelf 1) (by omega) (by omega)
      have h3 := charge (X := X) (Fits.natSelf pw) (Fits.natSelf pw) (by omega) (by omega)
      have h4 := ih (k + 1) (pw + pw) (by omega) (by omega)
      simp only [bind_cost, naddc_cost, naddc_val]
      omega

lemma log_le (n : ℕ) : Nat.clog 2 n ≤ n :=
  (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr (le_two_pow_self n)

/-- Arithmetic after the three counts have been read. -/
structure Params where
  listLength : ℕ
  rate : ℚ
  tolerance : ℚ

def parameters (N H v : ℕ) (ε : ℚ) : Counted Params := do
  let lg ← logLoop H H 0 1
  let s ← cadd N lg
  let num ← cmul 8 s
  let sq ← cmul ε ε
  let q ← cdiv num sq
  let m ← cceil q
  let η ← cdiv ε 2
  let u ← cadd v 1
  let den ← cmul 16 u
  let τ ← cdiv ε den
  pure ⟨m, η, τ⟩

lemma log_val (H : ℕ) : (logLoop H H 0 1).val = Nat.clog 2 H :=
  logLoop_val H H 0 (Nat.zero_le _) (by simpa using log_le H)

lemma parameters_val (N H v : ℕ) (ε : ℚ) : (parameters N H v ε).val =
    ⟨Families.listLength N H ε, Families.rate ε, ε / (16 * ((v : ℚ) + 1))⟩ := by
  simp only [parameters, bind_val, log_val, cadd_val, cmul_val, cdiv_val, cceil_val, pure_val,
    Families.listLength, Families.rate, pow_two]

lemma parameters_cost (N H v : ℕ) (ε : ℚ) {X : ℕ} (hX : 2 ≤ X)
    (hN : N ≤ X) (hH : H ≤ X) (hv : v ≤ X) (he : scalarBits ε ≤ X) :
    (parameters N H v ε).cost ≤ X * (3 * work X) + 9 * work X := by
  have hl := (logLoop_cost H H 0 1 hH (by omega) (by omega)).trans
    (Nat.mul_le_mul_right _ hH)
  have hn := Fits.natLe hN
  have hg := Fits.natLe ((log_le H).trans hH)
  have hε := Fits.ofBits he
  have h8 : Fits 8 8 := by simpa using Fits.natSelf 8
  have h16 : Fits 16 16 := by simpa using Fits.natSelf 16
  have hs := hn.add hg
  have hnum := h8.mul hs
  have hsq := hε.mul hε
  have hu := (Fits.natLe hv).add Fits.one
  have h1 := charge (X := X) hn hg (by omega) (by omega)
  have h2 := charge (X := X) h8 hs (by omega) (by omega)
  have h3 := charge (X := X) hε hε (by omega) (by omega)
  have h4 := charge (X := X) hnum hsq (by omega) (by omega)
  have h5 := cceil_cost_le ((hnum.div hsq).mono (show _ ≤ 16 * X by omega))
  change _ ≤ work X at h5
  have h6 := charge (X := X) hε Fits.two (by omega) (by omega)
  have h7 := charge (X := X) (Fits.natLe hv) Fits.one (by omega) (by omega)
  have h8' := charge (X := X) h16 hu (by omega) (by omega)
  have h9 := charge (X := X) hε (h16.mul hu) (by omega) (by omega)
  simp only [parameters, bind_cost, log_val, cadd_cost, cmul_cost, cdiv_cost, pure_cost,
    cadd_val, cmul_val, cdiv_val]
  omega

section Setup
variable {F : Type} [DecidableEq F] {K : F → Type} [∀ i, Fintype (K i)]
  [∀ i, DecidableEq (K i)] (fo : Order F) (ko : ∀ i, Order (K i))

/-- The dictionary is initialized with empty lists; every key is filled. -/
def dictionary (H : ℕ) : Counted (∀ i, List (K i → Bool)) :=
  Families.cfillD (Q := fun i => List (K i → Bool)) (fun i => do
    tick 1
    tick H
    rows (ko i).items) (fun _ => []) fo.items

omit [(i : F) → Fintype (K i)] in
lemma dictionary_val (H : ℕ) (i : F) :
    (dictionary fo ko H).val i = (rows (ko i).items).val := by
  rw [dictionary, Families.cfillD_val]
  rfl

/-- Attach proofs to the stored lists without regenerating them. -/
def orders (H : ℕ) : Counted (∀ i, Order (K i → Bool)) :=
  let d := dictionary fo ko H
  ⟨fun i => ⟨d.val i, by rw [show d.val i = _ from dictionary_val fo ko H i]; exact rows_unique _,
    by rw [show d.val i = _ from dictionary_val fo ko H i]; exact rows_all _⟩, d.cost⟩

theorem orders_items (H : ℕ) (i : F) : ((orders fo ko H).val i).items = (rows (ko i).items).val :=
  dictionary_val fo ko H i

variable [Fintype F]

omit [DecidableEq F] [(i : F) → DecidableEq (K i)] in
lemma count_bound (i : F) : 2 ^ Fintype.card (K i) ≤ Families.patterns K :=
  le_sup (f := fun i => 2 ^ Fintype.card (K i)) (mem_univ i)

lemma orders_cost (H : ℕ) {X : ℕ} (hH : H ≤ X) (hF : Fintype.card F ≤ X)
    (hN : Families.patterns K ≤ X) :
    (orders fo ko H).cost ≤ X * (1 + X + 6 * X + 1) := by
  change (dictionary fo ko H).cost ≤ _
  unfold dictionary
  refine (Families.cfillD_cost _ _ _ (c := 1 + X + 6 * X) ?_).trans
    (Nat.mul_le_mul_right _ (fo.length.trans_le hF))
  intro i
  have h := (rows_size (ko i).items).2
  rw [Order.length] at h
  have := (count_bound (K := K) i).trans hN
  simp only [bind_cost, tick_cost]
  omega

variable (po : ∀ i, Order (K i → Bool))

/-- Read every stored list to obtain the largest answer alphabet. -/
def largest (H : ℕ) : Counted ℕ :=
  cmaxM (fun i => do
    tick 1
    tick H
    countCells (po i).items) fo.items

lemma largest_val (H : ℕ) : (largest fo po H).val = Families.patterns K := by
  simp only [largest, cmaxM_val, bind_val, countCells_val, Order.length, Fintype.card_fun,
    Fintype.card_bool, foldr_max_eq_sup, fo.complete, Families.patterns]

lemma largest_cost (H : ℕ) {X : ℕ} (hH : H ≤ X) (hF : Fintype.card F ≤ X)
    (hN : Families.patterns K ≤ X) :
    (largest fo po H).cost ≤ X * (1 + X + X * (1 + work X) + work X) := by
  unfold largest
  have hlen (i : F) : (po i).items.length ≤ X := by
    rw [Order.length, Fintype.card_fun, Fintype.card_bool]
    exact (count_bound (K := K) i).trans hN
  refine (cmaxM_cost _ _ (c := 1 + X + X * (1 + work X)) (G := 16 * X) ?_ ?_).trans
    (Nat.mul_le_mul (fo.length.trans_le hF) (Nat.add_le_add_left (op_work X) _))
  · intro i _
    have := countCells_cost _ (hlen i)
    simp only [bind_cost, tick_cost]
    omega
  · intro i _
    simp only [bind_val, countCells_val]
    exact (hlen i).trans (le_trans (by omega) (le_two_pow_self (16 * X)))

structure Data (K : F → Type) extends Params where
  po : ∀ i, Order (K i → Bool)
  patterns : ℕ
  familyCount : ℕ
  coordinateCount : ℕ

variable {I : Type} (io : Order I) (ε : ℚ)

/-- Common setup for the finite and mixed estimators. -/
def prepare : Counted (Data K) := do
  let H ← countCells fo.items
  let v ← countCells io.items
  let p ← orders fo ko H
  let N ← largest fo p H
  let a ← parameters N H v ε
  pure ⟨a, p, N, H, v⟩

variable [Fintype I] [DecidableEq I]

theorem prepare_val : (prepare fo ko io ε).val =
    ⟨⟨Families.listLength (Families.patterns K) (Fintype.card F) ε,
      Families.rate ε, Families.tolerance I ε⟩,
      (orders fo ko (Fintype.card F)).val, Families.patterns K, Fintype.card F, Fintype.card I⟩ := by
  simp only [prepare, bind_val, countCells_val, Order.length, largest_val, parameters_val,
    pure_val, Families.tolerance]

theorem prepare_patterns : (prepare fo ko io ε).val.patterns = Families.patterns K := by
  rw [prepare_val]

theorem prepare_listLength : (prepare fo ko io ε).val.listLength =
    Families.listLength (Families.patterns K) (Fintype.card F) ε := by rw [prepare_val]

theorem prepare_rate : (prepare fo ko io ε).val.rate = Families.rate ε := by rw [prepare_val]

theorem prepare_tolerance : (prepare fo ko io ε).val.tolerance = Families.tolerance I ε := by
  rw [prepare_val]

theorem prepare_pos {ε : ℚ} (he : 0 < ε) : 0 < (prepare fo ko io ε).val.tolerance := by
  rw [prepare_tolerance]
  exact Families.tolerance_pos he

set_option synthInstance.maxSize 100000 in
set_option synthInstance.maxHeartbeats 1000000 in
set_option maxHeartbeats 1000000 in
lemma polynomial (X : ℕ) (hX : 2 ≤ X) :
    X * (1 + work X) + (X * (1 + work X) + (X * (1 + X + 6 * X + 1) +
    (X * (1 + X + X * (1 + work X) + work X) + (X * (3 * work X) + 9 * work X + 0)))) ≤
    X ^ 32 := by
  have : Fact (2 ≤ X) := ⟨hX⟩
  have : Fact (1 ≤ 1) := ⟨le_rfl⟩
  have : Pw X 1 X 1 0 := ⟨by simp⟩
  have : Pw X 1 (work X) 18 0 := ⟨by
    rw [pow_zero, mul_one]
    unfold work
    exact Pw.bound1 X _ hX (by decide)⟩
  exact Pw.bound1 X _ hX (by decide)

/-- The setup is polynomial in the common input bound and the largest single
answer alphabet. Neither the comparison counts nor the number of families
are assumed positive. -/
theorem prepare_cost {ε : ℚ} {L : ℕ} (he : 0 < ε) (hF : Fintype.card F ≤ L)
    (hI : Fintype.card I ≤ L) (hε : scalarBits ε ≤ L) :
    (prepare fo ko io ε).cost ≤ (L + Families.patterns K + ⌈1 / ε⌉₊) ^ 32 := by
  let X := L + Families.patterns K + ⌈1 / ε⌉₊
  have hL : L ≤ X := by unfold X; omega
  have hN : Families.patterns K ≤ X := by unfold X; omega
  have hX : 2 ≤ X := by
    have : 0 < ⌈1 / ε⌉₊ := Nat.ceil_pos.mpr (by positivity)
    unfold scalarBits at hε
    unfold X
    omega
  have f := hF.trans hL
  have v := hI.trans hL
  have c1 := countCells_cost _ (fo.length.trans_le f)
  have c2 := countCells_cost _ (io.length.trans_le v)
  have c3 := orders_cost fo ko _ f f hN
  have c4 := largest_cost fo (orders fo ko (Fintype.card F)).val _ f f hN
  have c5 := parameters_cost _ _ _ ε hX hN f v (hε.trans hL)
  simp only [prepare, bind_cost, countCells_val, Order.length, largest_val, pure_cost]
  exact (Nat.add_le_add c1 (Nat.add_le_add c2 (Nat.add_le_add c3
    (Nat.add_le_add c4 (Nat.add_le_add c5 le_rfl))))).trans (polynomial X hX)

end Setup

#print axioms orders_items
#print axioms prepare_val
#print axioms prepare_pos
#print axioms prepare_cost

end ThresholdCounting.FamilySetup
