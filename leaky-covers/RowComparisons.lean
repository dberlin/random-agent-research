module

public import HistoryFilter

@[expose] public section
namespace LeakyCovers.RowComparisons
open FieldMenu

/-! Counts are field operations, not bit costs. A Horner step charges one
addition and one multiplication. The scan stores earlier outputs newest first;
it never evaluates another node after finding an equal pair. -/

variable {J : Type*} {q h : ℕ}

section Evaluation
variable [Field J]

/-- The second component counts multiply/add pairs, not fused operations. -/
def horner (x : J) : (d : ℕ) → Coeff J d → J × ℕ
  | 0, c => (c 0, 0)
  | d+1, c =>
    let t := horner x d (fun i => c i.succ)
    (c 0 + t.1 * x, t.2 + 1)

theorem horner_spec (x : J) (c : Coeff J h) : horner x h c = (value c x, h) := by
  induction h with
  | zero => simp [horner, value]
  | succ d ih =>
    rw [horner, ih]
    unfold value
    rw [Fin.sum_univ_succ (n := d+1)]
    simp [Finset.sum_mul, pow_succ, mul_assoc]

end Evaluation

section Comparisons
variable [DecidableEq J]

/-- Compare one new output to the preceding ones, stopping at the first match. -/
def fresh (x : J) : List J → Bool × ℕ
  | [] => (true, 0)
  | y :: ys => if x = y then (false, 1) else
      let t := fresh x ys
      (t.1, t.2 + 1)

theorem fresh_spec (x : J) (ys : List J) :
    ((fresh x ys).1 = true ↔ x ∉ ys) ∧ (fresh x ys).2 ≤ ys.length := by
  induction ys with
  | nil => simp [fresh]
  | cons y ys ih => by_cases e : x = y <;> simp [fresh, e, ih.1, ih.2]

end Comparisons

structure Result where
  ok : Bool
  evaluations : ℕ
  adds : ℕ
  muls : ℕ
  comparisons : ℕ

variable [Field J] [DecidableEq J] (nodes : Fin q ↪ J) (c : Coeff J h)

def scan : List (Fin q) → List J → Result
  | [], _ => ⟨true, 0, 0, 0, 0⟩
  | i :: is, seen =>
    let v := horner (nodes i) h c
    let p := fresh v.1 seen
    let t := if p.1 then scan is (v.1 :: seen) else ⟨false, 0, 0, 0, 0⟩
    ⟨t.ok, t.evaluations + 1, t.adds + v.2, t.muls + v.2, t.comparisons + p.2⟩

theorem scan_spec (is : List (Fin q)) (seen : List J) (hs : seen.Nodup) :
    let t := scan nodes c is seen
    (t.ok = true ↔ ((is.map (output nodes c)).reverse ++ seen).Nodup) ∧
    t.evaluations ≤ is.length ∧ t.adds = t.evaluations * h ∧ t.muls = t.evaluations * h ∧
    t.comparisons + seen.length.choose 2 ≤ (seen.length + is.length).choose 2 := by
  induction is generalizing seen with
  | nil => simp [scan, hs]
  | cons i is ih =>
    let x := output nodes c i
    obtain ⟨spec, bound⟩ := fresh_spec x seen
    have step : (seen.length + 1).choose 2 = seen.length + seen.length.choose 2 := by
      rw [Nat.choose_succ_succ, Nat.choose_one_right]
    simp only [scan, horner_spec, List.map_cons, List.reverse_cons, List.append_assoc,
      List.singleton_append, List.length_cons, ← Nat.add_assoc]
    rw [Nat.add_right_comm seen.length is.length 1]
    by_cases e : x ∈ seen
    · have fail : (fresh x seen).1 ≠ true := fun he => spec.mp he e
      have bad : ¬ ((is.map (output nodes c)).reverse ++ (x :: seen)).Nodup := by
        intro hn
        exact (List.nodup_cons.mp hn.of_append_right).1 e
      have mono := Nat.choose_le_choose 2 (Nat.le_add_right (seen.length + 1) is.length)
      simp only [x, output] at fail bad bound ⊢
      simp [fail, bad]
      omega
    · have pass := spec.mpr e
      obtain ⟨ok, ev, a, m, cmp⟩ := ih (x :: seen) (List.nodup_cons.mpr ⟨e, hs⟩)
      simp only [List.length_cons] at cmp
      simp only [x, output] at pass ok ev a m cmp bound ⊢
      simp only [pass, ite_true, ok, ev, a, m, Nat.succ_mul, Nat.succ_le_succ_iff,
        iff_self, true_and]
      omega

/-- Empty and singleton rows require no field work. -/
def checkRow : Result :=
  if q ≤ 1 then ⟨true, 0, 0, 0, 0⟩ else scan nodes c (List.finRange q) []

theorem checkRow_spec :
    let t := checkRow nodes c
    t.ok = HistoryFilter.row nodes c ∧ t.evaluations ≤ q ∧
    t.adds = t.evaluations * h ∧ t.muls = t.evaluations * h ∧
    t.comparisons ≤ q.choose 2 ∧ (q ≤ 1 → t.evaluations = 0) := by
  simp only [checkRow]
  rw [Bool.eq_iff_iff, HistoryFilter.row_spec]
  split
  · have inj : Function.Injective (output nodes c) := by
      intro i j _
      apply Fin.ext
      omega
    simp [inj]
  next hq =>
      simpa [List.nodup_map_iff_inj_on (List.nodup_finRange q), List.mem_finRange,
        Function.Injective, hq] using scan_spec nodes c (List.finRange q) [] (by simp)

open RawHistories
variable {L : ℕ}

/-- Cumulative work, including failed rows. -/
structure Work where
  rows : ℕ
  evaluations : ℕ
  adds : ℕ
  muls : ℕ
  comparisons : ℕ

def Work.charge (s : Work) (r : Result) : Work :=
  ⟨s.rows + 1, s.evaluations + r.evaluations, s.adds + r.adds,
    s.muls + r.muls, s.comparisons + r.comparisons⟩

def Work.Valid (s : Work) (q h : ℕ) : Prop :=
  s.evaluations ≤ s.rows * q ∧ s.adds = s.evaluations * h ∧ s.muls = s.evaluations * h ∧
  s.comparisons ≤ s.rows * q.choose 2 ∧ (q ≤ 1 → s.evaluations = 0)

theorem charge_valid (s : Work) (hs : s.Valid q h) :
    (s.charge (checkRow nodes c)).Valid q h := by
  obtain ⟨_, he, ha, hm, hc, hz⟩ := checkRow_spec nodes c
  obtain ⟨se, sa, sm, sc, sz⟩ := hs
  simp only [Work.Valid, Work.charge, Nat.add_mul, one_mul]
  exact ⟨Nat.add_le_add se he, congrArg₂ (· + ·) sa ha, congrArg₂ (· + ·) sm hm,
    Nat.add_le_add sc hc, fun hq => by rw [sz hq, hz hq, Nat.add_zero]⟩

def history (w : Raw J h L) : List (Fin L) → Work → Bool × Work
  | [], s => (true, s)
  | i :: is, s =>
    let r := checkRow nodes (w i)
    let u := s.charge r
    if r.ok then history w is u else (false, u)

theorem history_spec (w : Raw J h L) (is : List (Fin L)) (s : Work) (hs : s.Valid q h) :
    let t := history nodes w is s
    let a := HistoryFilter.test nodes w is
    t.1 = a.1 ∧ t.2.rows = s.rows + a.2 ∧ t.2.Valid q h := by
  induction is generalizing s with
  | nil => simp [history, HistoryFilter.test, hs]
  | cons i is ih =>
    have hv := charge_valid nodes (w i) s hs
    have he := (checkRow_spec nodes (w i)).1
    simp only [history, HistoryFilter.test, he]
    split
    · obtain ⟨ok, count, valid⟩ := ih _ hv
      exact ⟨ok, count.trans (by simp [Work.charge, Nat.add_assoc, Nat.add_comm]), valid⟩
    · exact ⟨rfl, rfl, hv⟩

/-- Traverse the original radix order; the counters are carried across rejections. -/
def collect : List (Raw J h L) → List (Raw J h L) → Work → List (Raw J h L) × Work
  | [], acc, s => (acc.reverse, s)
  | w :: ws, acc, s =>
    let t := history nodes w (List.finRange L) s
    collect ws (if t.1 then w :: acc else acc) t.2

theorem collect_spec (ws acc : List (Raw J h L)) (s : Work) (hs : s.Valid q h) (n : ℕ) :
    let t := collect nodes ws acc s
    let a := HistoryFilter.scan nodes ws ⟨acc, n, s.rows⟩
    t.1 = a.kept ∧ t.2.rows = a.rows ∧ t.2.Valid q h := by
  induction ws generalizing acc s n with
  | nil => exact ⟨rfl, rfl, hs⟩
  | cons w ws ih =>
    obtain ⟨ok, count, valid⟩ := history_spec nodes w (List.finRange L) s hs
    simp only [collect, HistoryFilter.scan, ok, ← count]
    exact ih _ _ valid (n + 1)

variable [Fintype J] (rank : J ≃ Fin (Fintype.card J))

def generate (h L : ℕ) :=
  collect nodes (HistoryFilter.candidates rank h L) [] ⟨0, 0, 0, 0, 0⟩

theorem generate_spec (h L : ℕ) :
    let t := generate nodes rank h L
    let a := HistoryFilter.generate nodes rank h L
    t.1 = a.kept ∧ t.2.rows = a.rows ∧
      t.2.rows ≤ Fintype.card J ^ ((h+1)*L) * L ∧ t.2.Valid q h := by
  obtain ⟨ok, count, valid⟩ := collect_spec nodes (HistoryFilter.candidates rank h L)
    [] ⟨0, 0, 0, 0, 0⟩ (by simp [Work.Valid]) 0
  exact ⟨ok, count, count.le.trans (HistoryFilter.generate_spec nodes rank h L).2.2, valid⟩

end LeakyCovers.RowComparisons
