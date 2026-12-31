module

public import Clock2Setup
public import GuardPanel
public import RecoverCostDet

@[expose] public section

/-! Charged truth tables on the coordinates of a sparse scope. -/

namespace ThresholdCounting.Gcost
open Counted ProductPanel ProjectionGuard.GuardPanel
noncomputable section

variable {D α : Type}

/-- Compare two materialized words. Per coordinate: form and visit the
coordinate list, read both words at their full lookup cost, compare bits. -/
def wordProbe (s : Finset D) (x : s → Bool) (p : (s → Bool) × α) :
    Counted (Option α) := do
  tick (s.card * (2 * s.card + 3))
  pure (if s.attach.toList.all (fun j => decide (p.1 j = x j)) then some p.2 else none)

private lemma wordProbe_hit (s : Finset D) (x : s → Bool) (p : (s → Bool) × α) (y : α) :
    (wordProbe s x p).val = some y ↔ p = (x, y) := by
  obtain ⟨z, v⟩ := p
  have he : (s.attach.toList.all fun j => decide (z j = x j)) = true ↔ z = x := by
    simp [List.all_eq_true, funext_iff]
  simp only [wordProbe, bind_val, pure_val, he]
  split <;> simp_all

/-- Linear search of an already constructed table; no constant-time index. -/
def cwordLookup (s : Finset D) (x : s → Bool) (t : List ((s → Bool) × α)) :
    Counted (Option α) :=
  Recover.cfindSome (wordProbe s x) t

lemma cwordLookup_cost (s : Finset D) (x : s → Bool) (t : List ((s → Bool) × α)) :
    (cwordLookup s x t).cost ≤ t.length * (s.card * (2 * s.card + 3) + 1) :=
  Recover.cfindSome_cost _ _ fun _ _ => by simp [wordProbe]

variable [Fintype D] [DecidableEq D]

def wordOrder (s : Finset D) : ProductPanel.Order (s → Bool) :=
  rowOrder (A := fun _ : D => Bool) (fun _ => letters) (panelOrder D) s

lemma wordOrder_length (s : Finset D) : (wordOrder s).items.length = 2 ^ s.card := by
  rw [Order.length, Fintype.card_fun, Fintype.card_bool, Fintype.card_coe]

/-- Pay for the input list cell and reading each restricted bit through
the ambient update chain. The callback charges its own work on the key. -/
def wordCell (s : Finset D) (f : (s → Bool) → Counted α) (x : s → Bool) :
    Counted ((s → Bool) × α) := do
  tick (s.card * (Fintype.card D + 1) + 1)
  let y ← f x
  pure (x, y)

/-- Generate coordinates once, enumerate and restrict with `crowList`, then
stream the rows into the output list. No search is used during construction. -/
def cwordTable (s : Finset D) (f : (s → Bool) → Counted α) :
    Counted (List ((s → Bool) × α)) := do
  tick (Fintype.card D)
  let xs ← crowList (A := fun _ : D => Bool) (Fintype.card D)
    (fun _ => letters) (panelOrder D) s
  cmapM (wordCell s f) xs

lemma cwordTable_val (s : Finset D) (f : (s → Bool) → Counted α) :
    (cwordTable s f).val = (wordOrder s).items.map fun x => (x, (f x).val) := by
  simp only [cwordTable, bind_val, crowList_val, cmapM_val, wordCell, pure_val, wordOrder]

lemma cwordTable_mem (s : Finset D) (f : (s → Bool) → Counted α) (x : s → Bool) (y : α) :
    (x, y) ∈ (cwordTable s f).val ↔ y = (f x).val := by
  rw [cwordTable_val, List.mem_map]
  constructor
  · rintro ⟨_, _, h⟩
    cases h
    rfl
  · rintro rfl
    exact ⟨x, (wordOrder s).all x, rfl⟩

lemma cwordTable_nodup (s : Finset D) (f : (s → Bool) → Counted α) :
    ((cwordTable s f).val.map Prod.fst).Nodup := by
  simpa [cwordTable_val, List.map_map, Function.comp_def] using (wordOrder s).unique

lemma cwordTable_length (s : Finset D) (f : (s → Bool) → Counted α) :
    (cwordTable s f).val.length = 2 ^ s.card := by
  rw [cwordTable_val, List.length_map, wordOrder_length]

private lemma wordTable_bound {n m r C : ℕ} (hm : m ≤ n) (hr : 0 < r) :
    n + (n * (m + 2) + (n + 1) * (r * (n + 6)) + r * (m + 2) +
      r * (m * (n + 1) + 1 + C + 1)) ≤ r * (3 * (n + 1) * (n + 3) + C + 1) := by
  calc
    _ ≤ r * (n + n * (m + 2)) + (n + 1) * (r * (n + 6)) + r * (m + 2) +
        r * (m * (n + 1) + 1 + C + 1) := by
      have := Nat.le_mul_of_pos_left (n + n * (m + 2)) hr
      omega
    _ ≤ r * (n + n * (n + 2)) + (n + 1) * (r * (n + 6)) + r * (n + 2) +
        r * (n * (n + 1) + 1 + C + 1) := by gcongr
    _ = _ := by ring

lemma cwordTable_cost (s : Finset D) (f : (s → Bool) → Counted α)
    {C : ℕ} (hc : ∀ x, (f x).cost ≤ C) :
    (cwordTable s f).cost ≤ 2 ^ s.card * (3 * (Fintype.card D + 1) * (Fintype.card D + 3) + C + 1) := by
  have hrows := crowList_cost (A := fun _ : D => Bool) (Fintype.card D)
    (fun _ => letters) (panelOrder D) s
  rw [(panelOrder D).length, ← wordOrder, wordOrder_length] at hrows
  have hmap := cmapM_cost (wordCell s f) (wordOrder s).items
    (c := s.card * (Fintype.card D + 1) + 1 + C) fun x _ => by
      simpa only [wordCell, bind_cost, tick_cost, pure_cost, Nat.add_zero] using
        Nat.add_le_add_left (hc x) (s.card * (Fintype.card D + 1) + 1)
  rw [wordOrder_length] at hmap
  simp only [cwordTable, bind_cost, tick_cost, crowList_val]
  exact (Nat.add_le_add le_rfl (Nat.add_le_add hrows hmap)).trans
    (wordTable_bound (Finset.card_le_univ s) (by positivity))

lemma cwordLookup_table (s : Finset D) (f : (s → Bool) → Counted α) (x : s → Bool) :
    (cwordLookup s x (cwordTable s f).val).val = some (f x).val := by
  rw [cwordLookup, Recover.cfindSome_val]
  cases h : (cwordTable s f).val.findSome? (fun p => (wordProbe s x p).val) with
  | none =>
    rw [List.findSome?_eq_none_iff] at h
    have hn := h (x, (f x).val) ((cwordTable_mem s f x _).mpr rfl)
    rw [(wordProbe_hit s x _ (f x).val).mpr rfl] at hn
    contradiction
  | some y =>
    obtain ⟨p, hp, hy⟩ := List.exists_of_findSome?_eq_some h
    rw [(wordProbe_hit s x p y).mp hy] at hp
    exact congrArg some ((cwordTable_mem s f x y).mp hp)

/-- The construction and one subsequent search are charged separately. -/
theorem cwordTable_spec (s : Finset D) (f : (s → Bool) → Counted α)
    {C : ℕ} (hc : ∀ x, (f x).cost ≤ C) :
    let t := cwordTable s f
    (∀ x y, (x, y) ∈ t.val ↔ y = (f x).val) ∧
    (t.val.map Prod.fst).Nodup ∧ t.val.length = 2 ^ s.card ∧
    t.cost ≤ 2 ^ s.card * (3 * (Fintype.card D + 1) * (Fintype.card D + 3) + C + 1) ∧
    ∀ x, (cwordLookup s x t.val).val = some (f x).val ∧
      (cwordLookup s x t.val).cost ≤ 2 ^ s.card * (s.card * (2 * s.card + 3) + 1) := by
  exact ⟨cwordTable_mem s f, cwordTable_nodup s f, cwordTable_length s f,
    cwordTable_cost s f hc, fun x => ⟨cwordLookup_table s f x,
      (cwordLookup_cost s x _).trans_eq (by rw [cwordTable_length])⟩⟩

#print axioms cwordTable_spec

end
end ThresholdCounting.Gcost
