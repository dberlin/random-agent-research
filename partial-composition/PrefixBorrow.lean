module
public import IndexedBitTime
public import PrefixBucket

@[expose] public section
namespace PartialComposition.Secret.Linear.PrefixRank.Borrow
open Sweep.BitTime OrderedFiber Finset
variable {c j m N : ℕ}

/-- Complement the count, not the rank. The incoming one makes equality
    produce a carry, including for two empty words. -/
theorem subtract_spec (n r : Reg c) :
    let a := ripple true c n.val r.val true
    a.1 < 2^c ∧ a.2.2 = 6*c ∧
    a.1 + 2^c * a.2.1.toNat = 2^c + r.val - n.val ∧
    (a.2.1 = true ↔ n.val ≤ r.val) ∧
    (a.2.1 = true → a.1 = r.val - n.val) := by
  obtain ⟨lo, cost, eq⟩ := ripple_spec true c n.val r.val true n.isLt r.isLt
  simp only [↓reduceIte, Bool.toNat_true] at eq
  refine ⟨lo, cost, by omega, ?_⟩
  cases h : (ripple true c n.val r.val true).2.1 <;> simp [h] at eq ⊢ <;> omega

/-- Always execute one subtract and one rank mux. The carry itself is
    the output digit; no further comparison or subtraction is performed. -/
def branch (n r : Reg c) : Bool × Reg c × ℕ :=
  let a := ripple true c n.val r.val true
  let q := mux a.2.1 (Fin.ofNat (2^c) a.1) r
  (a.2.1, q.1, a.2.2 + q.2)

theorem branch_spec (n r : Reg c) :
    branch n r = if r.val < n.val then (false, r, 9*c)
      else (true, Fin.ofNat (2^c) (r.val - n.val), 9*c) := by
  obtain ⟨_, cost, _, carry, sub⟩ := subtract_spec n r
  simp only [branch, mux_spec, cost, show 6*c + 3*c = 9*c by omega]
  by_cases lt : r.val < n.val
  · simp [lt, Bool.eq_false_iff.mpr (mt carry.mp (not_le.mpr lt))]
  · have h := carry.mpr (le_of_not_gt lt)
    rw [ite_eq_right lt, ite_eq_left h, sub h, h]

/-- The domain is exactly the two consecutive blocks. In particular zero
    lower count forces the upper block, equality starts it at rank zero,
    and a zero upper count excludes every carry from the valid domain. -/
theorem branch_interval (n r : Reg c) (upper : ℕ) :
    let b := branch n r
    (r.val < n.val + upper ↔ b.2.1.val < (if b.1 then upper else n.val)) ∧
    (b.1 = false ↔ r.val < n.val) ∧
    r.val = (if b.1 then n.val else 0) + b.2.1.val := by
  have small : r.val - n.val < 2^c := (Nat.sub_le _ _).trans_lt r.isLt
  rw [branch_spec]
  split <;> simp [Nat.mod_eq_of_lt small] <;> omega

/-- PrefixRank's exact recursion and the next rank invariant in one step,
    with arbitrary labels and a count recurrence (not necessarily linear). -/
theorem select_step {A : Type} [DecidableEq A] {z : A} {step : ℕ → A → A}
    {C : ℕ → A → ℕ} (h : Counts z step C) (s : A) (n r : Reg c)
    (hn : n.val = C j s) (hr : r.val < C (j+1) s) :
    let b := branch n r
    let t := if b.1 then step j s else s
    b.2.1.val < C j t ∧
    PrefixRank.select step C (j+1) s r.val =
      2^j * b.1.toNat + PrefixRank.select step C j t b.2.1.val := by
  rw [h.2, ← hn] at hr
  have valid := (branch_interval n r (C j (step j s))).1.mp hr
  refine ⟨?_, ?_⟩
  · rw [hn] at valid
    cases e : (branch n r).1 <;> simp [e] at valid ⊢ <;> exact valid
  · have small : r.val - n.val < 2^c := (Nat.sub_le _ _).trans_lt r.isLt
    rw [PrefixRank.select, ← hn, branch_spec]
    by_cases lt : r.val < n.val <;> simp [lt, Nat.mod_eq_of_lt small]

/-- The table has a padded row address and count width `k+1`. -/
abbrev Bank (N : ℕ) := Vector (Sweep.BitTime.Row (labels N) (groups N+1)) (groups N+1)

def contents (v : Bank N) : cache N := v.map values

/-- Register representation of the mathematical cache. This is the input
    to the unranking phase, not a charge for computing the counts. -/
def stored (d : Vector (Label N) (groups N)) : Bank N :=
  (rows 0 (next d) (groups N)).map fun row => row.map (Fin.ofNat (2^(groups N+1)))

theorem stored_spec (d : Vector (Label N) (groups N)) :
    contents (stored d) = rows 0 (next d) (groups N) := by
  apply Vector.ext
  intro i hi
  apply Vector.ext
  intro s hs
  simp only [contents, stored, values, Vector.getElem_map, Fin.val_ofNat]
  exact Nat.mod_eq_of_lt (rows_bound 0 (next d) (n:=groups N) ⟨i,hi⟩ ⟨s,hs⟩)

/-- Mask each column bit by the carry, then XOR into the old label. -/
def update (b : Bool) (d s : Reg m) : Reg m × ℕ :=
  ((word m).symm fun i => (b && word m d i) ^^ word m s i, 2*m)

private theorem update_spec (b : Bool) (d : Vector (Label N) (groups N))
    (hj : j < groups N) (s : Label N) :
    update b d[j] s = (if b then next d j s else s, 2*labels N) := by
  refine Prod.ext ((word (labels N)).injective ?_) rfl
  simp only [update, Equiv.apply_symm_apply]
  cases b
  · simp
  · simp only [↓reduceIte, Bool.true_and]
    exact (word_add d[j] s (next d j s) (by simp [next, hj])).symm

/-- Concatenation, justified bit by bit below, uses no adder. -/
def appendHigh (b : Bool) (x : Reg j) : Reg (j+1) :=
  ⟨2^j * b.toNat + x.val, by rw [pow_succ]; cases b <;> simp <;> omega⟩

theorem appendHigh_bit (b : Bool) (x : Reg j) (i : Fin (j+1)) :
    word (j+1) (appendHigh b x) i = if h : i.val < j then word j x ⟨i.val,h⟩ else b := by
  rw [word_bit, appendHigh, Nat.testBit_two_pow_mul_add _ x.isLt]
  by_cases h : i.val < j
  · simp [h, word_bit]
  · have e : i.val - j = 0 := by omega
    cases b <;> simp [h, e]

/-- One count read (row and label address), one column read, rank
    datapath and masked label update. Both reads occur on either branch. -/
def digitCost (m c : ℕ) := (c+m+c) + (c+m) + 9*c + 2*m

def descend (d : Vector (Label N) (groups N)) (v : Bank N) :
    (j : ℕ) → j ≤ groups N → Label N → Reg (groups N+1) → Reg j × ℕ
  | 0, _, _, _ => (0, 0)
  | j+1, hj, s, r =>
    let c := groups N+1
    let m := labels N
    let b := branch v[j][s.val] r
    let t := update b.1 d[j] s
    let rest := descend d v j (by omega) t.1 b.2.1
    (appendHigh b.1 rest.1, rest.2 + ((c+m+c) + (c+m) + b.2.2 + t.2))

/-- Refinement works even for an arbitrary register bank: no promise of a
    well-formed cache, a nonempty fibre or a valid rank is needed here. -/
theorem descend_spec (d : Vector (Label N) (groups N)) (v : Bank N)
    (hj : j ≤ groups N) (s : Label N) (r : Reg (groups N+1)) :
    (descend d v j hj s r).1.val = PrefixRank.select (next d) (fetch (contents v)) j s r.val ∧
    (descend d v j hj s r).2 = j * digitCost (labels N) (groups N+1) := by
  induction j generalizing s r with
  | zero => simp [descend, PrefixRank.select]
  | succ j ih =>
    have lt : j < groups N := hj
    have read : fetch (contents v) j s = v[j][s.val].val := by
      simp only [fetch, dite_eq_left (by omega : j < groups N+1), contents, values,
        Vector.getElem_map]
    have small : r.val - v[j][s.val].val < 2^(groups N+1) := (Nat.sub_le _ _).trans_lt r.isLt
    rw [descend, PrefixRank.select, read, Nat.succ_mul]
    simp only [branch_spec, update_spec _ d lt, appendHigh, (ih lt.le _ _).1, (ih lt.le _ _).2]
    split <;> simp [Nat.mod_eq_of_lt small, digitCost]

/-- The result is the original ordered bucket element, not merely a word
    with the desired syndrome. No table lookup or wiring oracle is used. -/
theorem bucket_spec (v : Valid N) (s : Label N) (r : Reg (groups N+1))
    (hr : r.val < 2^(groups N-labels N)) :
    let out := descend (columns N) (stored (columns N)) (groups N) le_rfl s r
    out.1.val = bucket v s.val r.val ∧
    out.2 = groups N * digitCost (labels N) (groups N+1) := by
  obtain ⟨eq, cost⟩ := descend_spec (columns N) (stored (columns N)) le_rfl s r
  rw [stored_spec] at eq
  exact ⟨eq.trans (unrank_eq v s r.val hr), cost⟩

/-- Run the two banks of basis queries against a single cache. The write
    of each result transfers a padded column address and a `k`-bit cell. -/
def directory (d : Vector (Label N) (groups N)) (v : Bank N) : Table N × ℕ :=
  let k := groups N
  let a := Vector.ofFn fun i : Fin (labels N) =>
    descend d v k le_rfl (Fin.ofNat _ (2^i.val)) 0
  let b := Vector.ofFn fun i : Fin (groups N-labels N) =>
    descend d v k le_rfl 0 (Fin.ofNat _ (2^i.val))
  (⟨fun i => a[i.val].1, fun i => b[i.val].1⟩,
    (∑ i : Fin (labels N), (a[i.val].2 + (k+1+k))) +
    (∑ i : Fin (groups N-labels N), (b[i.val].2 + (k+1+k))))

theorem directory_spec (v : Valid N) :
    directory (columns N) (stored (columns N)) =
      (table v, groups N * (groups N * digitCost (labels N) (groups N+1) + (groups N+1+groups N))) := by
  refine Prod.ext ?_ ?_
  · dsimp only [directory, table]
    congr 1
    · funext i
      apply Fin.ext
      have lt : 2^i.val < 2^labels N := Nat.pow_lt_pow_right (by decide) i.isLt
      rw [Vector.getElem_ofFn]
      have eq := (bucket_spec v (Fin.ofNat _ (2^i.val)) 0 (by simp)).1
      simpa only [Fin.val_ofNat, Fin.val_zero, Nat.mod_eq_of_lt lt] using eq
    · funext i
      apply Fin.ext
      have lt : 2^i.val < 2^(groups N-labels N) := Nat.pow_lt_pow_right (by decide) i.isLt
      have fit : 2^i.val < 2^(groups N+1) := Nat.pow_lt_pow_right (by decide) (by omega)
      rw [Vector.getElem_ofFn]
      have eq := (bucket_spec v 0 (Fin.ofNat _ (2^i.val)) (by
        rw [Fin.val_ofNat, Nat.mod_eq_of_lt fit]; exact lt)).1
      simpa only [Fin.val_ofNat, Fin.val_zero, Nat.mod_eq_of_lt fit] using eq
  · simp only [directory, Vector.getElem_ofFn, (descend_spec _ _ _ _ _).2, sum_const,
      card_univ, Fintype.card_fin, smul_eq_mul, ← Nat.add_mul, Nat.add_sub_of_le v.le]

/-- Unranking phase only, excluding the construction of columns and cache. -/
theorem directory_bound (v : Valid N) :
    (directory (columns N) (stored (columns N))).2 ≤ 31 * (groups N)^3 := by
  rw [directory_spec v]
  let k := groups N
  change k * (k * digitCost (labels N) (k+1) + (k+1+k)) ≤ 31*k^3
  have mk : labels N ≤ k := v.le
  by_cases hk : k = 0
  · simp [hk]
  have u : digitCost (labels N) (k+1) ≤ 28*k := by unfold digitCost; omega
  have w : k+1+k ≤ k*(3*k) := (by omega : k+1+k ≤ 3*k).trans
    (Nat.le_mul_of_pos_left _ (by omega))
  exact (Nat.mul_le_mul_left k (Nat.add_le_add (Nat.mul_le_mul_left k u) w)).trans_eq (by ring)

#check subtract_spec
#print axioms subtract_spec
#check branch_spec
#print axioms branch_spec
#check branch_interval
#print axioms branch_interval
#check select_step
#print axioms select_step
#check stored_spec
#print axioms stored_spec
#check appendHigh_bit
#print axioms appendHigh_bit
#check descend_spec
#print axioms descend_spec
#check bucket_spec
#print axioms bucket_spec
#check directory_spec
#print axioms directory_spec
#check directory_bound
#print axioms directory_bound
end PartialComposition.Secret.Linear.PrefixRank.Borrow
