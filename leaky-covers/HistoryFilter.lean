module

public import RawHistories
public import Mathlib.Data.List.FinRange
public import Mathlib.Data.List.MinMax

@[expose] public section
namespace LeakyCovers.HistoryFilter
open Finset IteratedErosion RawHistories

/-! Count a test of one history separately from an injectivity test on one
row. A failed row ends that history, not the enumeration. The subsequent
score pass works on the emitted list, never on a set of distinct cuts. -/

variable {J : Type*} {q h L : ℕ}

section Enumeration
variable [Fintype J] (rank : J ≃ Fin (Fintype.card J))

/-- Two nested radix counters: first decode the sequence of row numbers,
then decode each row into its `h+1` coefficient ranks. -/
def decode (h L : ℕ) : Fin ((Fintype.card J ^ (h+1)) ^ L) ≃ Raw J h L :=
  finFunctionFinEquiv.symm.trans <| Equiv.arrowCongr (Equiv.refl (Fin L)) <|
    finFunctionFinEquiv.symm.trans (Equiv.arrowCongr (Equiv.refl (Fin (h+1))) rank.symm)

def candidates (h L : ℕ) := List.ofFn (decode rank h L)

theorem candidates_spec (h L : ℕ) :
    (candidates rank h L).Nodup ∧ (∀ w, w ∈ candidates rank h L) ∧
    (candidates rank h L).length = Fintype.card J ^ ((h+1)*L) := by
  refine ⟨List.nodup_ofFn_ofInjective (decode rank h L).injective, fun w => ?_, ?_⟩
  · exact List.mem_ofFn.mpr ((decode rank h L).surjective w)
  · rw [candidates, List.length_ofFn, pow_mul]
end Enumeration

variable [Field J] [DecidableEq J] (nodes : Fin q ↪ J)

/-- Compare the number of distinct outputs to the number of nodes. -/
def row (c : FieldMenu.Coeff J h) : Bool :=
  decide ((univ.image (FieldMenu.output nodes c)).card = q)

theorem row_spec (c : FieldMenu.Coeff J h) :
    row nodes c = true ↔ Function.Injective (FieldMenu.output nodes c) := by
  simpa [row] using (card_image_iff (s := univ) (f := FieldMenu.output nodes c))

def test (w : Raw J h L) : List (Fin L) → Bool × ℕ
  | [] => (true, 0)
  | i :: is =>
    if row nodes (w i) then let t := test w is; (t.1, t.2 + 1)
    else (false, 1)

theorem test_spec (w : Raw J h L) (is : List (Fin L)) :
    ((test nodes w is).1 = true ↔ ∀ i ∈ is, Function.Injective (FieldMenu.output nodes (w i))) ∧
    (test nodes w is).2 ≤ is.length := by
  induction is with
  | nil => simp [test]
  | cons i is ih =>
    by_cases e : Function.Injective (FieldMenu.output nodes (w i)) <;>
      simp [test, row_spec, e, ih.1, ih.2]

structure Result (α : Type*) where
  kept : List α
  histories : ℕ
  rows : ℕ

/-- A forward pass, accumulating survivors in reverse order. Both branches
charge the history and all rows examined up to and including a collision. -/
def scan : List (Raw J h L) → Result (Raw J h L) → Result (Raw J h L)
  | [], s => { s with kept := s.kept.reverse }
  | w :: ws, s =>
    let t := test nodes w (List.finRange L)
    scan ws ⟨if t.1 then w :: s.kept else s.kept, s.histories + 1, s.rows + t.2⟩

theorem scan_spec (ws : List (Raw J h L)) (s : Result (Raw J h L)) :
    (scan nodes ws s).kept = s.kept.reverse ++
      ws.filter (fun w => (test nodes w (List.finRange L)).1) ∧
    (scan nodes ws s).histories = s.histories + ws.length ∧
    (scan nodes ws s).rows = s.rows +
      (ws.map fun w => (test nodes w (List.finRange L)).2).sum ∧
    (scan nodes ws s).rows ≤ s.rows + ws.length * L := by
  induction ws generalizing s with
  | nil => simp [scan]
  | cons w ws ih =>
    rw [scan]
    let t := test nodes w (List.finRange L)
    obtain ⟨hk, hc, he, hb⟩ := ih ⟨if t.1 then w :: s.kept else s.kept,
      s.histories + 1, s.rows + t.2⟩
    have ht : t.2 ≤ L := by simpa [t] using (test_spec nodes w (List.finRange L)).2
    refine ⟨hk.trans ?_, hc.trans ?_, he.trans ?_, hb.trans ?_⟩
    · rw [List.filter_cons]
      by_cases e : t.1 = true <;> simp [t] at e ⊢ <;> simp [e]
    · simp [Nat.add_assoc, Nat.add_comm]
    · simp [t, Nat.add_assoc]
    · simp only [List.length_cons, Nat.succ_mul]; omega

variable [Fintype J] (rank : J ≃ Fin (Fintype.card J))

def generate (h L : ℕ) := scan nodes (candidates rank h L) ⟨[], 0, 0⟩

theorem generate_spec (h L : ℕ) :
    (generate nodes rank h L).kept = (candidates rank h L).filter
      (fun w => (test nodes w (List.finRange L)).1) ∧
    (generate nodes rank h L).histories = Fintype.card J ^ ((h+1)*L) ∧
    (generate nodes rank h L).rows ≤ Fintype.card J ^ ((h+1)*L) * L := by
  obtain ⟨hk, hc, _, hb⟩ := scan_spec nodes (candidates rank h L) ⟨[], 0, 0⟩
  simpa [generate, (candidates_spec rank h L).2.2] using And.intro hk (And.intro hc hb)

theorem mem_kept (w : Raw J h L) : w ∈ (generate nodes rank h L).kept ↔ valid nodes w := by
  rw [(generate_spec nodes rank h L).1, List.mem_filter, (test_spec nodes w _).1]
  simp [valid, (candidates_spec rank h L).2.1, List.mem_finRange]

theorem nodup_kept (h L : ℕ) : (generate nodes rank h L).kept.Nodup := by
  rw [(generate_spec nodes rank h L).1]
  exact (candidates_spec rank h L).1.filter _

theorem kept_sum (h L : ℕ) {R : Type*} [AddCommMonoid R] (g : Raw J h L → R) :
    ((generate nodes rank h L).kept.map g).sum = ∑ w ∈ accepted nodes h L, g w := by
  rw [← List.sum_toFinset g (nodup_kept nodes rank h L)]
  exact sum_congr (by ext; simp [accepted, mem_kept]) fun _ _ => rfl

variable {U : Type*} [Fintype U] [LinearOrder U] (fit : Fintype.card J ≤ Fintype.card U)

/-- An arbitrary additive statistic counts repeated cuts once per occurrence. -/
theorem emitted_sum (h L : ℕ) {R : Type*} [AddCommMonoid R] (g : Finset U → R) :
    ((generate nodes rank h L).kept.map (fun w => g (rawCut nodes rank fit w))).sum =
      ∑ u : Trials nodes h L, g (trimmed nodes rank fit u) := by
  rw [kept_sum, sum_cuts]

theorem emitted_length (h L : ℕ) :
    (generate nodes rank h L).kept.length = Fintype.card (Trials nodes h L) := by
  classical
  have card := Fintype.card_congr (trialsEquiv nodes h L)
  rw [← card, Fintype.card_subtype]
  simpa [accepted] using kept_sum nodes rank h L (fun _ => (1 : ℕ))

theorem multiplicity (h L : ℕ) (E : Finset U) :
    (((generate nodes rank h L).kept.map (rawCut nodes rank fit)).count E) =
      (univ.filter fun u : Trials nodes h L => trimmed nodes rank fit u = E).card := by
  rw [card_filter, ← emitted_sum nodes rank fit h L (fun D => if D = E then 1 else 0)]
  induction (generate nodes rank h L).kept with
  | nil => simp
  | cons w ws ih => simp [ih, List.count_cons, Nat.add_comm]

variable {Z : Type*} [Fintype Z] (f : Z → (U → Bool) → Bool)

/-- Count both sweeps for every ordered pair in the emitted list, including
the diagonal. The outer index denotes the candidate being scored. -/
def sweepQueries (Z : Type*) [Fintype Z] (h L : ℕ) :=
  let ws := (generate nodes rank h L).kept
  (ws.map fun w => (ws.map fun v => Fintype.card
    (PairScore.Query Z (rawCut nodes rank fit v) (rawCut nodes rank fit w))).sum).sum

theorem sweepQueries_eq (Z : Type*) [Fintype Z] (h L : ℕ) :
    sweepQueries nodes rank fit Z h L = queries nodes rank fit Z h L := by
  unfold sweepQueries queries
  rw [sum_comm]
  dsimp only
  simp_rw [emitted_sum nodes rank fit h L
    (fun E => ((generate nodes rank h L).kept.map fun v =>
      Fintype.card (PairScore.Query Z (rawCut nodes rank fit v) E)).sum)]
  exact sum_congr rfl fun u _ => emitted_sum nodes rank fit h L
    (fun D => Fintype.card (PairScore.Query Z D (trimmed nodes rank fit u)))

def score (ws : List (Raw J h L)) (w : Raw J h L) :=
  let E := rawCut nodes rank fit w
  (ws.map fun v => PairScore.count f (rawCut nodes rank fit v) E).sum

theorem score_eq (w : Raw J h L) (hw : w ∈ (generate nodes rank h L).kept) :
    score nodes rank fit f (generate nodes rank h L).kept w =
      total nodes rank fit f (trialsEquiv nodes h L ⟨w, (mem_kept nodes rank w).mp hw⟩) := by
  unfold score
  rw [kept_sum]
  exact score_eq_total nodes rank fit f ⟨w, (mem_kept nodes rank w).mp hw⟩

/-- Store each score once before taking the first minimum in enumeration order. -/
def select (h L : ℕ) : Option (Raw J h L × ℕ) :=
  let ws := (generate nodes rank h L).kept
  (ws.map fun w => (w, score nodes rank fit f ws w)).argmin Prod.snd

theorem select_spec (hh : 1 ≤ h) (room : 2*q.choose 2 ≤ Fintype.card J)
    (space : q*L + Fintype.card J ≤ Fintype.card U) {z : ℕ} (hz : Fintype.card Z = 2^z) :
    ∃ w ∈ (generate nodes rank h L).kept, ∃ u : Trials nodes h L,
      select nodes rank fit f h L = some (w, total nodes rank fit f u) ∧
      rawCut nodes rank fit w = trimmed nodes rank fit u ∧
      (rawCut nodes rank fit w).card = q*L ∧
      (∀ v : Trials nodes h L, total nodes rank fit f u ≤ total nodes rank fit f v) ∧
      ∀ K H : ℕ, 1 ≤ K → 0 < H → H ≤ Fintype.card J →
      ∀ A : Z → ℝ, (∀ z, Covered (f z) K (A z)) →
        HiddenMedoid.disagreement (HiddenMedoid.liftTable f (rawCut nodes rank fit w))
          (Function.uncurry f) ≤
          4 * bill (Fintype.card J) K q H h L * FacetErosion.avg A := by
  let ws := (generate nodes rank h L).kept
  let tag := fun w => (w, score nodes rank fit f ws w)
  have ne : ws ≠ [] := by
    have := (trimmed_count nodes hh room L).1
    intro e
    have len : ws.length = Fintype.card (Trials nodes h L) := emitted_length nodes rank h L
    rw [e, List.length_nil] at len
    exact Fintype.card_pos.ne len
  cases e : (ws.map tag).argmin Prod.snd with
  | none => exact False.elim (ne (List.map_eq_nil_iff.mp (List.argmin_eq_none.mp e)))
  | some m =>
    obtain ⟨hm, best, _⟩ := List.argmin_eq_some_iff.mp e
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hm
    let a := (⟨w, (mem_kept nodes rank w).mp hw⟩ : {x : Raw J h L // valid nodes x})
    let u := trialsEquiv nodes h L a
    have hc : rawCut nodes rank fit w = trimmed nodes rank fit u := cut_eq_trimmed nodes rank fit a
    have hs : score nodes rank fit f ws w = total nodes rank fit f u :=
      score_eq nodes rank fit f w hw
    have win (v : Trials nodes h L) : total nodes rank fit f u ≤ total nodes rank fit f v := by
      let b := (trialsEquiv nodes h L).symm v
      have hb : b.val ∈ ws := (mem_kept nodes rank b.val).mpr b.property
      have le : score nodes rank fit f ws w ≤ score nodes rank fit f ws b.val :=
        best (tag b.val) (List.mem_map.mpr ⟨_, hb, rfl⟩)
      rw [hs, score_eq nodes rank fit f b.val hb] at le
      exact le
    refine ⟨w, hw, u, e.trans ?_, hc, ?_, win, ?_⟩
    · simp [tag, hs]
    · rw [hc]; exact trimmed_size nodes rank fit hh room space u
    · intro K H hk hp hm A col
      rw [hc]
      exact trimmed_error nodes rank fit hh room hp hm hk hz f A col u win

#check candidates_spec
#print axioms candidates_spec
#check test_spec
#print axioms test_spec
#check scan_spec
#print axioms scan_spec
#check generate_spec
#print axioms generate_spec
#check mem_kept
#print axioms mem_kept
#check nodup_kept
#print axioms nodup_kept
#check emitted_length
#print axioms emitted_length
#check multiplicity
#print axioms multiplicity
#check sweepQueries_eq
#print axioms sweepQueries_eq
#check score_eq
#print axioms score_eq
#check select_spec
#print axioms select_spec

end LeakyCovers.HistoryFilter
