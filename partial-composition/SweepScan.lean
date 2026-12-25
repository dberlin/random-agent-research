module
public import SweepRun

@[expose] public section
namespace PartialComposition.Secret.Linear.Sweep

open Finset

/-- `reads` is also the index of the next unread cell. Cache the incumbent's
    value so that a comparison needs only the new candidate's read. -/
def scanFrom {n : ℕ} (a : Vector ℕ n) :
    (left reads : ℕ) → reads + left = n → Fin n → ℕ → Fin n × ℕ
  | 0, reads, _, best, _ => (best, reads)
  | left+1, reads, h, best, value =>
    let i : Fin n := ⟨reads, by omega⟩
    let v := a[i.val]
    if v < value then scanFrom a left (reads+1) (by omega) i v
    else scanFrom a left (reads+1) (by omega) best value

variable {m : ℕ}

/-- Read cell zero once, then visit all remaining cells in increasing order. -/
def scan (a : Vector ℕ (2^m)) : Fin (2^m) × ℕ :=
  let first : Fin (2^m) := ⟨0, by positivity⟩
  scanFrom a (2^m-1) 1 (by have := first.isLt; omega) first a[first.val]

private theorem scanFrom_spec {n : ℕ} [NeZero n] (a : Vector ℕ n)
    (left reads : ℕ) (h : reads + left = n) (best : Fin n)
    (seen : best.val < reads)
    (least : ∀ j : Fin n, j.val < reads → key a best ≤ key a j) :
    scanFrom a left reads h best a[best.val] = (choose a, n) := by
  induction left generalizing reads best with
  | zero =>
    have eq : key a best = univ.inf' univ_nonempty (key a) := by
      apply le_antisymm
      · exact le_inf' univ_nonempty (key a) fun j _ => least j (by omega)
      · exact inf'_le (key a) (mem_univ best)
    rw [scanFrom]
    exact Prod.ext (congrArg (fun p => (ofLex p).2) eq) (by simp [← h])
  | succ left ih =>
    let i : Fin n := ⟨reads, by omega⟩
    rw [scanFrom]
    dsimp only
    split
    · rename_i lt
      have better : key a i ≤ key a best := Prod.Lex.le_iff.mpr (.inl lt)
      apply ih _ _ i (Nat.lt_succ_self reads)
      intro j hj
      by_cases old : j.val < reads
      · exact better.trans (least j old)
      · have : j = i := Fin.ext (show j.val = reads by omega)
        subst j
        exact le_rfl
    · rename_i ge
      apply ih _ _ best (by omega)
      intro j hj
      by_cases old : j.val < reads
      · exact least j old
      · have : j = i := Fin.ext (show j.val = reads by omega)
        subst j
        -- On equal values the incumbent has the smaller index.
        rcases (not_lt.mp ge).lt_or_eq with lt | eq
        · exact Prod.Lex.le_iff.mpr (.inl lt)
        · exact Prod.Lex.le_iff.mpr (.inr ⟨eq, Fin.le_iff_val_le_val.mpr seen.le⟩)

theorem scan_spec (a : Vector ℕ (2^m)) : scan a = (choose a, 2^m) := by
  unfold scan
  apply scanFrom_spec _ _ _ _ _ (by exact Nat.zero_lt_one)
  intro j hj
  have : j = (⟨0, by positivity⟩ : Fin (2^m)) := Fin.ext (show j.val = 0 by omega)
  subst j
  exact le_rfl

#check scan
#print axioms scan
#check scan_spec
#print axioms scan_spec
end PartialComposition.Secret.Linear.Sweep
