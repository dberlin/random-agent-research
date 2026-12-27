module

public import FamiliesRemarks

@[expose] public section

namespace ThresholdCounting.AnsweringTape
open Finset ProductPanel Families

abbrev Bits (n : ℕ) := Fin n → Bool
abbrev Witness (n C : ℕ) := Σ l : Fin (C * n + 1), Bits l.val
abbrev Index (n C : ℕ) := Bits n × Witness n C
abbrev Alphabet (v : ℕ) := fun _ : Fin v => Bool

variable {n C v d p : ℕ}

def ord (n : ℕ) : Order (Fin n) :=
  ⟨List.finRange n, List.nodup_finRange n, List.mem_finRange⟩

def bitsOrder : (n : ℕ) → Order (Bits n)
  | 0 => ⟨[fun _ => false], by simp, fun x => List.mem_singleton.mpr (funext fun i => i.elim0)⟩
  | n + 1 =>
    let l := bitsOrder n
    let f : Bool × Bits n → Bits (n+1) := fun x => Fin.cons x.1 x.2
    have inj : Function.Injective f := by
      intro x y e
      exact Prod.ext (by simpa [f] using congrFun e 0)
        (funext fun i => by simpa [f] using congrFun e i.succ)
    ⟨([false,true].product l.items).map f,
      ((show [false,true].Nodup by simp).product l.unique).map inj, fun x => by
        refine List.mem_map.mpr ⟨(x 0, Fin.tail x), List.mem_product.mpr
          ⟨by cases x 0 <;> simp, l.all _⟩, ?_⟩
        funext i
        exact Fin.cases (by simp [f]) (fun j => by simp [f, Fin.tail]) i⟩

def witnessOrder (n C : ℕ) : Order (Witness n C) where
  items := (ord (C*n+1)).items.sigma fun l => (bitsOrder l.val).items
  unique := (ord _).unique.sigma fun l => (bitsOrder l.val).unique
  all := fun x => List.mem_sigma.mpr ⟨(ord _).all x.1, (bitsOrder _).all x.2⟩

def indexOrder (n C : ℕ) : Order (Index n C) where
  items := (bitsOrder n).items.product (witnessOrder n C).items
  unique := (bitsOrder n).unique.product (witnessOrder n C).unique
  all := fun x => List.mem_product.mpr ⟨(bitsOrder n).all x.1, (witnessOrder n C).all x.2⟩

theorem log_count (n C : ℕ) : Nat.clog 2 (Fintype.card (Index n C)) ≤
    n + Nat.clog 2 (Fintype.card (Witness n C)) := by
  apply Nat.clog_le_of_le_pow
  rw [pow_add, Fintype.card_prod]
  exact Nat.mul_le_mul (by simp [Bits]) (Nat.le_pow_clog (by decide) _)

theorem index_bound (n C : ℕ) : Fintype.card (Index n C) ≤ 2 ^ ((1 + 2*C)*n) := by
  have h : Fintype.card (Witness n C) ≤ 2 ^ (C*n) * 2 ^ (C*n) := by
    rw [Fintype.card_sigma]
    calc
      _ ≤ ∑ _l : Fin (C*n+1), 2 ^ (C*n) := by
        refine sum_le_sum fun l _ => ?_
        simp only [Bits, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
        exact Nat.pow_le_pow_right (by decide) (Nat.le_of_lt_succ l.isLt)
      _ = (C*n+1) * 2 ^ (C*n) := by simp
      _ ≤ _ := Nat.mul_le_mul_right _ Nat.lt_two_pow_self
  rw [show (1 + 2*C)*n = n + (C*n+C*n) by ring, pow_add, pow_add, Fintype.card_prod]
  exact Nat.mul_le_mul (by simp [Bits]) h

def fair (v : ℕ) : ∀ i, Alphabet v i → ℚ := fun _ _ => 1/2

def letters (v : ℕ) : ∀ i, Roster (Alphabet v i) := fun _ =>
  ⟨false, [true], by simp, fun b => by cases b <;> simp⟩

lemma fair_total (v : ℕ) (i : Fin v) : ∑ b, fair v i b = 1 := by
  norm_num [fair, Alphabet]

def eps (p : ℕ) : ℚ := 1 / 2 ^ p
lemma eps_pos (p : ℕ) : 0 < eps p := by unfold eps; positivity
lemma eps_le (p : ℕ) : eps p ≤ 1 :=
  div_le_self (by norm_num) (one_le_pow₀ (by norm_num))

/-- At the parser boundary `none` denotes syntax errors (including invalid
coordinate references, missing rows or malformed rationals). A parsed record
has no scope restriction beyond the number of tape bits until checked. -/
structure Record (v d : ℕ) where
  count : ℕ
  terms : Fin count → ℕ
  table : ∀ k, Fin (terms k) → RationalTable (Alphabet v) d
  threshold : Fin count → ℚ

namespace Record

def payload (r : Record v d) : ℕ :=
  r.count + ((ord r.count).items.map fun i => 1 + scalarBits (r.threshold i) +
    ((ord (r.terms i)).items.map fun j =>
      1 + ((r.table i j).scope.card + (r.table i j).bits)).sum).sum

def common (v p : ℕ) : ℕ := (ord v).items.length +
  ((ord v).items.map fun i => ((letters v i).items.map fun b => 1 + scalarBits (fair v i b)).sum).sum
    + scalarBits (eps p) + 2

/-- Parenthesization matches the solver clock's `tableInputSize`. -/
def length (r : Record v d) (p : ℕ) : ℕ :=
  (ord v).items.length +
    ((ord v).items.map fun i => ((letters v i).items.map fun b => 1 + scalarBits (fair v i b)).sum).sum +
  (ord r.count).items.length +
    ((ord r.count).items.map fun i => 1 + scalarBits (r.threshold i) +
      ((ord (r.terms i)).items.map fun j =>
        1 + ((r.table i j).scope.card + (r.table i j).bits)).sum).sum +
  scalarBits (eps p) + 2

lemma length_eq (r : Record v d) (p : ℕ) : r.length p = common v p + r.payload := by
  unfold length common payload ord
  simp only [List.length_finRange]
  omega

def widths (r : Record v d) := inputBits
  (withThreshold (J := fun k => Fin (r.terms k)) (fun k j => (r.table k j).fraction) r.threshold)

def width (r : Record v d) := ∏ k, (r.widths k + 2)

def blank (v d : ℕ) : Record v d := ⟨0, fun _ => 0, fun k => k.elim0, fun _ => 0⟩

def lower (r : Record v v) (h : ∀ k j, (r.table k j).scope.card ≤ d) : Record v d where
  count := r.count
  terms := r.terms
  table := fun k j => ⟨(r.table k j).scope, h k j, (r.table k j).entry⟩
  threshold := r.threshold

end Record

/-- The polynomial envelope is for *all* parsed outputs, even those later
rejected. Print time includes parsing; no score is part of the interface. -/
structure Printer (n C v q : ℕ) where
  run : Index n C → Option (Record v v)
  size : ∀ i r, run i = some r → r.payload ≤ n ^ q
  time : Index n C → ℕ
  poly : ∀ i, time i ≤ n ^ q

structure Caps (v p : ℕ) where
  L : ℕ
  B : ℕ
  base : Record.common v p ≤ L
  one : 1 ≤ B

variable {q : ℕ} (P : Printer n C v q) (c : Caps v p) (d : ℕ)

def check (o : Option (Record v v)) : Option (Record v d) :=
  o.bind fun r =>
    if h : ∀ k j, (r.table k j).scope.card ≤ d then
      let a := r.lower h
      if a.length p ≤ c.L ∧ a.width ≤ c.B then some a else none
    else none

theorem checked_iff (o : Option (Record v v)) (a : Record v d) :
    check c d o = some a ↔ ∃ r, o = some r ∧
      ∃ h : ∀ k j, (r.table k j).scope.card ≤ d,
        a = r.lower h ∧ a.length p ≤ c.L ∧ a.width ≤ c.B := by
  cases o with
  | none => simp [check]
  | some r =>
    by_cases h : ∀ k j, (r.table k j).scope.card ≤ d
    · simp [check, h]
      grind
    · simp [check, h]

/-- Skipped slots have the unique empty pattern. Padding keeps the compound
index and makes the construction total even when every output is malformed. -/
def slot (i : Index n C) := (check c d (P.run i)).getD (Record.blank v d)

theorem rejected (i : Index n C) (h : check c d (P.run i) = none) :
    (slot P c d i).count = 0 := by rw [slot, h]; rfl

theorem slot_caps (i : Index n C) :
    (slot P c d i).length p ≤ c.L ∧ (slot P c d i).width ≤ c.B := by
  unfold slot
  cases e : check c d (P.run i) with
  | none =>
    change (Record.blank v d).length p ≤ c.L ∧ (Record.blank v d).width ≤ c.B
    constructor
    · simpa [Record.length_eq, Record.blank, Record.payload, ord] using c.base
    · exact le_trans (le_of_eq (prod_eq_one fun k _ => Fin.elim0 k)) c.one
  | some a =>
    obtain ⟨_, _, _, _, ha⟩ := (checked_iff c d _ _).mp e
    exact ha

abbrev K (i : Index n C) := Fin (slot P c d i).count
abbrev J (i : Index n C) (k : K P c d i) := Fin ((slot P c d i).terms k)
def ko (i : Index n C) : Order (K P c d i) := ord _
def js (i : Index n C) (k : K P c d i) : Order (J P c d i k) := ord _
def po (i : Index n C) : Order (K P c d i → Bool) := bitsOrder _
def tablesOf (i : Index n C) (k : K P c d i) : J P c d i k → RationalTable (Alphabet v) d :=
  (slot P c d i).table k
def thresholds (i : Index n C) : K P c d i → ℚ := (slot P c d i).threshold

def m := listLength (patterns (K P c d)) (Fintype.card (Index n C)) (eps p)

def tapes : Fin (m P c d) → Bits v :=
  tableList (fair v) (letters v) (ord v) (ko P c d) (js P c d)
    (tablesOf P c d) (thresholds P c d) (eps_pos p)

/-- The hypothesis is existential at each input. Only accepted slots of
that input may be used; neither the verifier nor `tapes` takes the witnesses. -/
def HasScore (x : Bits n) (test : Bits n → Bits v → Bool) : Prop :=
  ∃ (t : ℕ) (a : ℝ) (w : Fin t → ℝ) (u : Fin t → Witness n C)
    (ev : ∀ j, (K P c d (x, u j) → Bool) → Bool),
    (∀ j, (check c d (P.run (x, u j))).isSome = true) ∧
    let score := fun y : Bits v => a + ∑ j, w j *
      (if ev j (Families.answers (tablesOf P c d) (thresholds P c d) (x, u j) y) then 1 else 0)
    (∀ y, test x y ≠ true → score y ≤ 0) ∧
    (eps p : ℝ) * ∑ j, |w j| < ∑ y, (wordMass (fair v) y : ℝ) * score y

variable (test : Bits n → Bits v → Bool)

theorem hit (x : Bits n) (h : HasScore P c d x test) :
    ∃ j, test x (tapes P c d j) = true := by
  obtain ⟨t, a, w, u, ev, _, off, pos⟩ := h
  exact family_meets (fair v) (letters v) (ord v) (ko P c d) (js P c d)
    (tablesOf P c d) (thresholds P c d) (eps_pos p) (by intros; unfold fair; norm_num)
    (fair_total v) (eps_le p) {y | test x y = true} a w (fun j => (x,u j)) ev off pos

/-- The verification matrix is computed on all pairs of inputs and list
positions; repeated tapes are counted with multiplicity. -/
def verify (x : Bits n) (j : Fin (m P c d)) := test x (tapes P c d j)

def findTape (x : Bits n) : Option (Bits v) :=
  ((List.finRange (m P c d)).find? (verify P c d test x)).map (tapes P c d)

theorem findTape_spec (x : Bits n) (h : HasScore P c d x test) :
    ∃ y, findTape P c d test x = some y ∧ test x y = true := by
  unfold findTape
  cases e : (List.finRange (m P c d)).find? (verify P c d test x) with
  | none =>
    obtain ⟨j, hj⟩ := hit P c d test x h
    have hn := List.find?_eq_none.mp e j (List.mem_finRange j)
    simp [verify, hj] at hn
  | some j =>
    have hj := List.find?_some e
    exact ⟨_, rfl, hj⟩

theorem simultaneous (h : ∀ x, HasScore P c d x test) :
    (∀ x, ∃ j, verify P c d test x j = true) ∧
    ∃ j, 2 ^ n ≤ m P c d * (univ.filter fun x => verify P c d test x j = true).card := by
  have hits := fun x => hit P c d test x (h x)
  refine ⟨hits, ?_⟩
  let f := fun x j => if verify P c d test x j then 1 else 0
  have total : 2 ^ n ≤ ∑ x, ∑ j, f x j := by
    calc
      _ = ∑ _x : Bits n, 1 := by simp [Bits]
      _ ≤ _ := by
        refine sum_le_sum fun x _ => ?_
        obtain ⟨j, hj⟩ := hits x
        have e : f x j = 1 := by simp [f, verify, hj]
        exact e.ge.trans (single_le_sum (f := f x) (fun _ _ => Nat.zero_le _) (mem_univ j))
  rw [sum_comm] at total
  obtain ⟨j₀, _⟩ := hits (fun _ => false)
  obtain ⟨j, _, hj⟩ := exists_max_image univ (fun j => ∑ x, f x j) ⟨j₀, mem_univ _⟩
  refine ⟨j, total.trans ?_⟩
  calc
    _ ≤ ∑ _k : Fin (m P c d), ∑ x, f x j := sum_le_sum hj
    _ = _ := by simp [f, sum_boole]

#print axioms checked_iff
#print axioms findTape_spec
#print axioms simultaneous

end ThresholdCounting.AnsweringTape
