import SpanModel

noncomputable section
namespace Discovery
open GrowingBudget Finset
open scoped Classical
variable {m n N T r w : ℕ}

/-- Count occurrences, including repeated tests, on the prescribed coordinates. -/
def charge (e : Fin n ↪ Fin m) (l : List (Test m)) : ℕ :=
  l.countP fun j => decide (∃ i, e i = j.1)

def ByCharge (P : Program m N) (e : Fin n ↪ Fin m) (T : ℕ) (x : Input m) : Prop :=
  ∃ l, P.Path P.source P.sink l ∧ Program.Hits x l ∧ charge e l ≤ T

@[simp] theorem charge_cons (e : Fin n ↪ Fin m) (j : Test m) (l : List (Test m)) :
    charge e (j :: l) = (if ∃ i, e i = j.1 then 1 else 0) + charge e l := by
  simp [charge, List.countP_cons, Nat.add_comm]

theorem support_le_charge (e : Fin n ↪ Fin m) (l : List (Test m)) :
    (support e l).card ≤ charge e l := by
  induction l with
  | nil => simp [charge, support]
  | cons j l ih =>
    rw [charge_cons]
    split
    next h =>
      obtain ⟨i, hi⟩ := h
      have hs : support e (j :: l) = insert i (support e l) := by
        ext k
        simp [support, ← hi, e.injective.eq_iff]
      rw [hs, Nat.add_comm]
      exact (card_insert_le _ _).trans (Nat.add_le_add_right ih 1)
    next h =>
      have hs : support e (j :: l) = support e l := by
        ext k
        simp [support, show e k ≠ j.1 from fun hk => h ⟨k, hk⟩]
      rwa [hs, zero_add]

/-- A test costs at most one, so we can split at a charge threshold even
when arbitrarily many zero-cost tests intervene. -/
private theorem split_charge (e : Fin n ↪ Fin m) (l : List (Test m)) {s : ℕ}
    (hl : charge e l ≤ w + s) :
    ∃ a b, l = a ++ b ∧ charge e a ≤ w ∧ charge e b ≤ s := by
  induction l generalizing w with
  | nil => exact ⟨[], [], rfl, Nat.zero_le _, Nat.zero_le _⟩
  | cons j l ih =>
    by_cases hw : w = 0
    · exact ⟨[], j :: l, rfl, Nat.zero_le _, by simpa [hw] using hl⟩
    let c := if ∃ i, e i = j.1 then 1 else 0
    have hc : c ≤ 1 := by unfold c; split <;> omega
    rw [charge_cons] at hl
    obtain ⟨a, b, rfl, ha, hb⟩ := ih (w := w - c) (by omega)
    exact ⟨j :: a, b, rfl, by rw [charge_cons]; omega, hb⟩

private theorem segments {P : Program m N} {e : Fin n ↪ Fin m} {x : Input m}
    {u : Fin N} {l : List (Test m)} (hr : 0 < r) (hp : P.Path u P.sink l)
    (hx : Program.Hits x l) (hl : charge e l ≤ r*w) :
    ∃ v : Fin (r+1) → Fin N, v 0 = u ∧ v (Fin.last r) = P.sink ∧ ∀ i : Fin r, ∃ s,
      P.Path (v i.castSucc) (v i.succ) s ∧ Program.Hits x s ∧ (support e s).card ≤ w := by
  induction r generalizing u l with
  | zero => omega
  | succ r ih =>
    by_cases hz : r = 0
    · subst r
      refine ⟨Fin.cons u (fun _ => P.sink), by simp, by simp, ?_⟩
      intro i
      have hi : i = 0 := by omega
      subst i
      exact ⟨l, by simpa using hp, hx, (support_le_charge e l).trans (by simpa using hl)⟩
    rw [Nat.succ_mul, Nat.add_comm] at hl
    obtain ⟨a, b, rfl, ha, hb⟩ := split_charge e l hl
    obtain ⟨z, h₁, h₂⟩ := hp.split a.length (by simp)
    rw [List.take_left] at h₁
    rw [List.drop_left] at h₂
    obtain ⟨v, hv, hv', seg⟩ := ih (by omega) h₂
      (fun j hj => hx j (List.mem_append_right _ hj)) hb
    refine ⟨Fin.cons u v, by simp, by simpa using hv', ?_⟩
    intro i
    cases i using Fin.cases with
    | zero => exact ⟨a, by simpa [hv] using h₁, fun j hj => hx j (List.mem_append_left _ hj),
        (support_le_charge e a).trans ha⟩
    | succ i => simpa only [← Fin.succ_castSucc, Fin.cons_succ] using seg i

/-- Ordinary edges increment just the charged count. A free move within a
vertex may discard unused budget; it projects to the empty path. -/
private def step (e : Fin n ↪ Fin m) (P : Program m N) (a : Fin N × Fin (T+1))
    (label : Option (Test m)) (b : Fin N × Fin (T+1)) : Prop :=
  match label with
  | none => (P.edge a.1 none b.1 ∧ a.2 = b.2) ∨ (a.1 = b.1 ∧ a.2 < b.2)
  | some j => P.edge a.1 (some j) b.1 ∧
      a.2.val + (if ∃ i, e i = j.1 then 1 else 0) = b.2.val

private theorem step_lt {e : Fin n ↪ Fin m} {P : Program m N} {a b : Fin N × Fin (T+1)}
    {label : Option (Test m)} (h : step e P a label b) :
    finProdFinEquiv a < finProdFinEquiv b := by
  rw [Fin.lt_def, finProdFinEquiv_apply_val, finProdFinEquiv_apply_val]
  have forward (hab : a.1 < b.1) : a.2.val + (T+1)*a.1.val < b.2.val + (T+1)*b.1.val := by
    have hm := Nat.mul_le_mul_left (T+1) (show a.1.val + 1 ≤ b.1.val from hab)
    rw [Nat.mul_succ] at hm
    omega
  cases label with
  | none =>
    rcases h with ⟨he, _⟩ | ⟨he, hc⟩
    · exact forward (P.dag _ _ _ he)
    · rw [he]; omega
  | some j => exact forward (P.dag _ _ _ h.1)

private def layered (e : Fin n ↪ Fin m) (P : Program m N) (T : ℕ) :
    Program m (N*(T+1)) where
  source := finProdFinEquiv (P.source, 0)
  sink := finProdFinEquiv (P.sink, Fin.last T)
  edge a label b := step e P (finProdFinEquiv.symm a) label (finProdFinEquiv.symm b)
  dag _ _ _ h := by simpa only [Equiv.apply_symm_apply] using step_lt h

private theorem project_path {P : Program m N} {e : Fin n ↪ Fin m}
    {a b : Fin (N*(T+1))} {l : List (Test m)} (hp : (layered e P T).Path a b l) :
    P.Path (finProdFinEquiv.symm a).1 (finProdFinEquiv.symm b).1 l ∧
      (finProdFinEquiv.symm a).2.val + charge e l ≤ (finProdFinEquiv.symm b).2.val := by
  induction hp with
  | nil => exact ⟨.nil _, by simp [charge]⟩
  | free he _ ih =>
    rcases he with ⟨he, hc⟩ | ⟨he, hc⟩
    · exact ⟨.free he ih.1, by rw [hc]; exact ih.2⟩
    · exact ⟨by rw [he]; exact ih.1, (Nat.add_le_add_right (Fin.le_def.mp hc.le) _).trans ih.2⟩
  | read he _ ih =>
    exact ⟨.read he.1 ih.1, by rw [charge_cons, ← Nat.add_assoc, he.2]; exact ih.2⟩

private theorem lift_path {P : Program m N} {e : Fin n ↪ Fin m} {a b : Fin N}
    {l : List (Test m)} (hp : P.Path a b l) (i : Fin (T+1)) (hi : i.val + charge e l ≤ T) :
    (layered e P T).Path (finProdFinEquiv (a, i)) (finProdFinEquiv (b, Fin.last T)) l := by
  induction hp generalizing i with
  | nil a =>
    by_cases h : i = Fin.last T
    · subst i; exact .nil _
    · refine .free (b := finProdFinEquiv (a, Fin.last T)) ?_ (.nil _)
      simp only [layered, Equiv.symm_apply_apply, step]
      exact Or.inr ⟨trivial, lt_of_le_of_ne (Fin.le_last i) h⟩
  | free he _ ih =>
    refine .free ?_ (ih i hi)
    simp only [layered, Equiv.symm_apply_apply, step]
    exact Or.inl ⟨he, trivial⟩
  | @read a b c l j he _ ih =>
    rw [charge_cons, ← Nat.add_assoc] at hi
    let k : Fin (T+1) := ⟨i.val + (if ∃ p, e p = j.1 then 1 else 0), by omega⟩
    refine .read ?_ (ih k hi)
    simp only [layered, Equiv.symm_apply_apply, step]
    exact ⟨he, rfl⟩

/-- The counter has exactly `T+1` values, independently of the number of
uncharged tests. Fixing cut vertices does not fix the lengths of segments. -/
theorem layer {m n N T r w : ℕ} (e : Fin n ↪ Fin m) (P : Program m N)
    (hr : 0 < r) (ht : T ≤ r*w) :
    ∃ Q : Program m (N*(T+1)), (∀ x, Q.Accept (N*(T+1)) x → ByCharge P e T x) ∧
      ∀ x, ByCharge P e T x → ∃ v : Fin (r+1) → Fin (N*(T+1)), Cut Q e w v x := by
  refine ⟨layered e P T, ?_, ?_⟩
  · rintro x ⟨l, hp, hx, _⟩
    have h := project_path hp
    simp only [layered, Equiv.symm_apply_apply, Fin.val_zero, zero_add, Fin.val_last] at h
    exact ⟨l, h.1, hx, h.2⟩
  · rintro x ⟨l, hp, hx, hl⟩
    have h := lift_path (e := e) (T := T) hp 0 (by simpa using hl)
    exact segments hr h hx (hl.trans ht)

#print axioms charge
#print axioms ByCharge
#print axioms support_le_charge
#print axioms layer
end Discovery
