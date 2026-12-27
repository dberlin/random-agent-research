module

public import Thm7_OddSet

/-!
# Theorem 7: sharpness of the fractional symmetric-output condition

Paper: "Send the index of a covering set. Pass all `B b` address bits and just
those table bits to the penultimate layer by unary copies. Multiplicities
`1, 2, 4, …` at a symmetric output encode these `n' = B b + ⌊α M⌋` bits, with
`L = n' ln 2`. Its truth table answers exactly."

As covering family we use unions of at most `B` blocks of `⌊α M / B⌋`
consecutive labels; the message is the binary code of the set of blocks hit by
the addresses, so it has at most `2^m ≤ exp((2/α + 1) B ln 2)` values.

* `binCircuit vs f`: unary copies of the literals `vs` through two copy layers,
  output symmetric with `2^k` copies of the `k`-th copy; it outputs
  `f (∑_{k : vs_k true} 2^k)`.
* `theorem7FracSharp : Theorem7FracSharp`.
-/

set_option autoImplicit false

@[expose] public section

namespace SelectiveLookup

open Finset
open scoped Classical BigOperators

noncomputable section

namespace Thm7

variable {b B : ℕ}

/-! ## The binary-output circuit -/

/-- Layer 0: unary ANDs of the listed literals. -/
def binBottom (vs : List (Var b B)) (i : ℕ) : BottomGate b B :=
  if h : i < vs.length then ⟨true, [(vs.get ⟨i, h⟩, false)]⟩ else ⟨true, []⟩

/-- The output pins: `2^k` copies of gate `k` of layer 2. -/
def binPins : ℕ → List Pin
  | 0 => []
  | n + 1 => binPins n ++ List.replicate (2 ^ n) (Pin.wire 2 n false)

/-- The output gate. -/
def binOut (n : ℕ) (f : ℕ → Bool) : UpperGate := ⟨binPins n, Rule.symmetric f⟩

/-- The circuit. -/
def binCircuit (vs : List (Var b B)) (f : ℕ → Bool) : Circuit b B 4 where
  width := fun j => if j < 3 then vs.length else if j = 3 then 1 else 0
  bottom := binBottom vs
  upper := fun j i => if j = 3 then binOut vs.length f else copyGate (j - 1) i

variable (vs : List (Var b B)) (f : ℕ → Bool)

theorem bin_upper_copy {j : ℕ} (hj : j ≠ 3) (i : ℕ) :
    (binCircuit vs f).upper j i = copyGate (j - 1) i := by simp [binCircuit, hj]

theorem bin_upper_out (i : ℕ) : (binCircuit vs f).upper 3 i = binOut vs.length f := by
  simp [binCircuit]

theorem bin_width_lt {j : ℕ} (hj : j < 3) : (binCircuit vs f).width j = vs.length := by
  simp [binCircuit, hj]

theorem count_binPins (P : Pin → Bool) (n : ℕ) :
    ((binPins n).filter P).length = ∑ k ∈ range n, if P (Pin.wire 2 k false) then 2 ^ k else 0 := by
  induction n with
  | zero => simp [binPins]
  | succ n ih =>
    rw [binPins, List.filter_append, List.length_append, ih, sum_range_succ, List.filter_replicate]
    by_cases h : P (Pin.wire 2 n false) <;> simp [h]

theorem mem_binPins {n : ℕ} {p : Pin} (h : p ∈ binPins n) : ∃ k < n, p = Pin.wire 2 k false := by
  induction n with
  | zero => simp [binPins] at h
  | succ n ih =>
    rw [binPins, List.mem_append] at h
    rcases h with h | h
    · obtain ⟨k, hk, rfl⟩ := ih h
      exact ⟨k, by omega, rfl⟩
    · exact ⟨n, by omega, (List.eq_of_mem_replicate h)⟩

theorem binCircuit_wf : (binCircuit vs f).WF := by
  refine ⟨by norm_num, by simp [binCircuit], ?_⟩
  intro j hj1 hj4 i hi l i' neg hm
  have hj : j = 1 ∨ j = 2 ∨ j = 3 := by omega
  rcases hj with rfl | rfl | rfl
  · rw [bin_upper_copy vs f (by omega)] at hm
    simp only [copyGate, List.mem_singleton, Pin.wire.injEq] at hm
    obtain ⟨rfl, rfl, -⟩ := hm
    rw [bin_width_lt vs f (by omega)] at hi ⊢
    exact ⟨by omega, hi⟩
  · rw [bin_upper_copy vs f (by omega)] at hm
    simp only [copyGate, List.mem_singleton, Pin.wire.injEq] at hm
    obtain ⟨rfl, rfl, -⟩ := hm
    rw [bin_width_lt vs f (by omega)] at hi ⊢
    exact ⟨by omega, hi⟩
  · rw [bin_upper_out] at hm
    obtain ⟨k, hk, he⟩ := mem_binPins hm
    simp only [Pin.wire.injEq] at he
    obtain ⟨rfl, rfl, -⟩ := he
    rw [bin_width_lt vs f (by omega)]
    exact ⟨by omega, hk⟩

theorem binCircuit_groupOrderLe (q : ℕ) : (binCircuit vs f).GroupOrderLe q := by
  intro j _ _ i _
  by_cases h : j = 3
  · subst h
    rw [bin_upper_out]
    trivial
  · rw [bin_upper_copy vs f h]
    trivial

/-- The `k`-th listed literal. -/
def bitAt (x : LookupInput b B) (k : ℕ) : Bool :=
  if h : k < vs.length then (vs.get ⟨k, h⟩).val x else false

/-- The binary count of the true literals. -/
def cnt (x : LookupInput b B) : ℕ :=
  ∑ k ∈ (range vs.length).filter (fun k => bitAt vs x k = true), 2 ^ k

theorem bin_val0 (x : LookupInput b B) {k : ℕ} (hk : k < vs.length) :
    (binCircuit vs f).vals x 4 0 k = bitAt vs x k := by
  rw [CubeCount.vals_bottom _ x (by norm_num)]
  change (binBottom vs k).val x = _
  simp [binBottom, bitAt, hk, BottomGate.val]

theorem bin_val1 (x : LookupInput b B) {k : ℕ} (hk : k < vs.length) :
    (binCircuit vs f).vals x 4 1 k = bitAt vs x k := by
  rw [CubeCount.vals_of_le _ x (show 1 < 2 by omega) (show 2 ≤ 4 by omega)]
  change (binCircuit vs f).vals x (1 + 1) 1 k = _
  rw [CubeCount.vals_succ_self _ x (by omega), bin_upper_copy vs f (by omega), copy_val,
    ← CubeCount.vals_of_le _ x (show 0 < 1 by omega) (show 1 ≤ 4 by omega)]
  exact bin_val0 vs f x hk

theorem bin_val2 (x : LookupInput b B) {k : ℕ} (hk : k < vs.length) :
    (binCircuit vs f).vals x 4 2 k = bitAt vs x k := by
  rw [CubeCount.vals_of_le _ x (show 2 < 3 by omega) (show 3 ≤ 4 by omega)]
  change (binCircuit vs f).vals x (2 + 1) 2 k = _
  rw [CubeCount.vals_succ_self _ x (by omega), bin_upper_copy vs f (by omega), copy_val,
    ← CubeCount.vals_of_le _ x (show 1 < 2 by omega) (show 2 ≤ 4 by omega)]
  exact bin_val1 vs f x hk

theorem eval_binCircuit (x : LookupInput b B) : (binCircuit vs f).eval x = f (cnt vs x) := by
  change (binCircuit vs f).vals x (3 + 1) 3 0 = _
  rw [CubeCount.vals_succ_self _ x (by omega), bin_upper_out]
  change f (univ.filter fun j : Fin (binPins vs.length).length =>
    ((binPins vs.length).get j).val ((binCircuit vs f).vals x 3) = true).card = _
  congr 1
  rw [CubeCount.card_filter_get (binPins vs.length) (Pin.val ((binCircuit vs f).vals x 3)),
    count_binPins, cnt, sum_filter]
  refine sum_congr rfl fun k hk => ?_
  have hk' := mem_range.1 hk
  have h3 : (binCircuit vs f).vals x 3 2 k = bitAt vs x k := by
    rw [← CubeCount.vals_of_le _ x (show 2 < 3 by omega) (show 3 ≤ 4 by omega)]
    exact bin_val2 vs f x hk'
  simp only [Pin.val, Bool.bne_false, h3]

theorem outputFanIn_bin : (binCircuit vs f).outputFanIn = ∑ k ∈ range vs.length, 2 ^ k := by
  rw [CubeCount.outputFanIn_eq]
  change ((binPins vs.length).filter CubeCount.isWire).length = _
  rw [count_binPins]
  rfl

theorem geom_two (n : ℕ) : ∑ k ∈ range n, 2 ^ k + 1 = 2 ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ, pow_succ]; omega

theorem outputCost_bin : (binCircuit vs f).outputCost = vs.length * Real.log 2 := by
  change Real.log (1 + ((binCircuit vs f).outputFanIn : ℝ)) = _
  rw [outputFanIn_bin]
  have h : (1 : ℝ) + ((∑ k ∈ range vs.length, 2 ^ k : ℕ) : ℝ) = 2 ^ vs.length := by
    have h0 : 1 + ∑ k ∈ range vs.length, 2 ^ k = 2 ^ vs.length := by
      have := geom_two vs.length
      omega
    exact_mod_cast h0
  rw [h, Real.log_pow]

theorem copy_filter_bin {j : ℕ} (hj : j ≠ 3) (n : ℕ) (P : Pin → Bool)
    (c : Bool) (hP : ∀ i, P (Pin.wire (j - 1) i false) = c) :
    (∑ i ∈ range n, (((binCircuit vs f).upper j i).pins.filter P).length) =
      if c = true then n else 0 := by
  simp only [bin_upper_copy vs f hj, copyGate, List.filter_cons, List.filter_nil, hP]
  cases c <;> simp

theorem out_filter_bin (P : Pin → Bool) (hP : ∀ k, P (Pin.wire 2 k false) = false) :
    (((binCircuit vs f).upper 3 0).pins.filter P).length = 0 := by
  rw [bin_upper_out]
  change ((binPins vs.length).filter P).length = 0
  rw [count_binPins]
  simp [hP]

theorem outWires_bin_le (l : ℕ) (hl : l < 2) : (binCircuit vs f).outWires l ≤ vs.length := by
  unfold Circuit.outWires
  have hr : (range 4).filter (1 ≤ ·) = {1, 2, 3} := by decide
  rw [hr, sum_insert (by decide), sum_insert (by decide), sum_singleton,
    bin_width_lt vs f (show 1 < 3 by omega), bin_width_lt vs f (show 2 < 3 by omega),
    copy_filter_bin vs f (j := 1) (by omega) _ _ (1 - 1 == l) (fun _ => rfl),
    copy_filter_bin vs f (j := 2) (by omega) _ _ (2 - 1 == l) (fun _ => rfl)]
  have h3 : (binCircuit vs f).width 3 = 1 := by simp [binCircuit]
  rw [h3, sum_range_one, out_filter_bin vs f _ (fun _ => by simp; omega), add_zero]
  interval_cases l <;> simp

theorem wires_bin_le : (binCircuit vs f).wires ≤ 2 * vs.length := by
  unfold Circuit.wires
  rw [show 4 - 2 = 2 from rfl, sum_range_succ, sum_range_one]
  have h0 := outWires_bin_le vs f 0 (by omega)
  have h1 := outWires_bin_le vs f 1 (by omega)
  omega

/-- Equal counts mean equal listed literals. -/
theorem val_eq_of_cnt_eq {x x' : LookupInput b B} (h : cnt vs x = cnt vs x') {v : Var b B}
    (hv : v ∈ vs) : v.val x = v.val x' := by
  have hs := Finset.geomSum_injective (n := 2) le_rfl h
  obtain ⟨⟨k, hk⟩, rfl⟩ := List.mem_iff_get.1 hv
  have hmem := congrArg (fun s : Finset ℕ => k ∈ s) hs
  simp only [mem_filter, mem_range, hk, true_and, eq_iff_iff] at hmem
  have e1 : bitAt vs x k = (vs.get ⟨k, hk⟩).val x := by simp [bitAt, hk]
  have e2 : bitAt vs x' k = (vs.get ⟨k, hk⟩).val x' := by simp [bitAt, hk]
  rw [← e1, ← e2]
  exact Bool.eq_iff_iff.2 hmem

/-! ## Parity of the lookups -/

/-- The parity of the lookups. -/
def lookupParity (x : LookupInput b B) : Bool :=
  decide ((univ.filter fun i => x.1 (x.2 i) = true).card % 2 = 1)

theorem sign_lookupParity (x : LookupInput b B) :
    tableSign (lookupParity x) * ∏ i, tableSign (x.1 (x.2 i)) = 1 := by
  unfold lookupParity
  rw [tableSign_parity]
  have h : ∏ i, tableSign (x.1 (x.2 i)) = (-1) ^ (univ.filter fun i => x.1 (x.2 i) = true).card := by
    rw [← prod_filter_mul_prod_filter_not univ (fun i => x.1 (x.2 i) = true)]
    have h1 : ∏ i ∈ univ.filter (fun i => x.1 (x.2 i) = true), tableSign (x.1 (x.2 i)) =
        ∏ _i ∈ univ.filter (fun i => x.1 (x.2 i) = true), (-1 : ℝ) :=
      prod_congr rfl fun i hi => by simp [tableSign, (mem_filter.1 hi).2]
    have h2 : ∏ i ∈ univ.filter (fun i => ¬ x.1 (x.2 i) = true), tableSign (x.1 (x.2 i)) = 1 :=
      prod_eq_one fun i hi => by simp [tableSign, (mem_filter.1 hi).2]
    rw [h1, h2, prod_const, mul_one]
  rw [h, ← mul_pow]
  simp

/-! ## The blocks and the message -/

/-- The block of a label. -/
def blk (s : ℕ) (a : Word b) : ℕ := (wordEquiv b a : ℕ) / s

/-- The blocks hit by the addresses. -/
def blocks (s : ℕ) (X : Fin B → Word b) : Finset ℕ := univ.image fun i => blk s (X i)

/-- The message: the binary code of the set of blocks. -/
def msgFS (s : ℕ) (X : Fin B → Word b) : ℤ := ((∑ c ∈ blocks s X, 2 ^ c : ℕ) : ℤ)

/-- The blocks named by a message (at most `B` of them). -/
def tset (B : ℕ) (w : ℤ) : Finset ℕ :=
  if (w.toNat.bitIndices.toFinset).card ≤ B then w.toNat.bitIndices.toFinset else ∅

/-- The labels of the named blocks. -/
def sset (b B s : ℕ) (w : ℤ) : Finset (Word b) := univ.filter fun a => blk s a ∈ tset B w

/-- All address literals. -/
def addrVars (b B : ℕ) : List (Var b B) :=
  (List.finRange B).flatMap fun i => (List.finRange b).map fun j => Var.addr i j

/-- The literals read for the message `w`. -/
def vsOf (b B s : ℕ) (w : ℤ) : List (Var b B) :=
  addrVars b B ++ (sset b B s w).toList.map Var.table

/-- The output rule: decode the count and return the parity of the lookups. -/
def fOf (b B s : ℕ) (w : ℤ) (n : ℕ) : Bool :=
  if h : ∃ x : LookupInput b B, cnt (vsOf b B s w) x = n then lookupParity h.choose else false

theorem fOf_of_exists {s : ℕ} {w : ℤ} {n : ℕ}
    (h : ∃ x : LookupInput b B, cnt (vsOf b B s w) x = n) :
    fOf b B s w n = lookupParity h.choose := by
  simp [fOf, h]

/-- The circuit for the message `w`. -/
def fsCircuit (b B s : ℕ) (w : ℤ) : Circuit b B 4 := binCircuit (vsOf b B s w) (fOf b B s w)

theorem tset_msgFS (s : ℕ) (X : Fin B → Word b) : tset B (msgFS s X) = blocks s X := by
  have h1 : (msgFS s X).toNat = ∑ c ∈ blocks s X, 2 ^ c := by
    unfold msgFS
    exact Int.toNat_natCast _
  have h2 : ((∑ c ∈ blocks s X, 2 ^ c).bitIndices.toFinset) = blocks s X := by simp
  have h3 : (blocks s X).card ≤ B := card_image_le.trans (by simp)
  unfold tset
  rw [h1, h2]
  simp [h3]

theorem mem_sset_of_msg (s : ℕ) (X : Fin B → Word b) (i : Fin B) :
    X i ∈ sset b B s (msgFS s X) := by
  unfold sset
  rw [mem_filter, tset_msgFS]
  exact ⟨mem_univ _, mem_image_of_mem _ (mem_univ i)⟩

theorem addr_mem (s : ℕ) (w : ℤ) (i : Fin B) (j : Fin b) : Var.addr i j ∈ vsOf b B s w := by
  unfold vsOf addrVars
  refine List.mem_append_left _ (List.mem_flatMap.2 ⟨i, List.mem_finRange i, ?_⟩)
  exact List.mem_map.2 ⟨j, List.mem_finRange j, rfl⟩

theorem table_mem (s : ℕ) (w : ℤ) {a : Word b} (ha : a ∈ sset b B s w) :
    Var.table a ∈ vsOf b B s w := by
  unfold vsOf
  exact List.mem_append_right _ (List.mem_map.2 ⟨a, Finset.mem_toList.2 ha, rfl⟩)

theorem eval_fsCircuit (s : ℕ) (x : LookupInput b B) :
    (fsCircuit b B s (msgFS s x.2)).eval x = lookupParity x := by
  unfold fsCircuit
  rw [eval_binCircuit]
  have hex : ∃ x' : LookupInput b B, cnt (vsOf b B s (msgFS s x.2)) x' =
      cnt (vsOf b B s (msgFS s x.2)) x := ⟨x, rfl⟩
  rw [fOf_of_exists hex]
  set x' := hex.choose with hx'
  have hc : cnt (vsOf b B s (msgFS s x.2)) x' = cnt (vsOf b B s (msgFS s x.2)) x := hex.choose_spec
  have haddr : x'.2 = x.2 := by
    funext i j
    have := val_eq_of_cnt_eq _ hc (addr_mem s (msgFS s x.2) i j)
    simpa [Var.val] using this
  have htab : ∀ i, x'.1 (x.2 i) = x.1 (x.2 i) := by
    intro i
    have := val_eq_of_cnt_eq _ hc (table_mem s (msgFS s x.2) (mem_sset_of_msg s x.2 i))
    simpa [Var.val] using this
  unfold lookupParity
  rw [haddr]
  simp only [htab]

theorem selCorr_fs (s : ℕ) :
    selCorr (fun X => msgFS (b := b) (B := B) s X) (fun _ => (0 : ℤ)) (fun w => fsCircuit b B s w)
      = 1 := by
  unfold selCorr
  have h (x : LookupInput b B) :
      tableSign ((fsCircuit b B s (msgFS s x.2 + 0)).eval x) * ∏ i, tableSign (x.1 (x.2 i)) = 1 := by
    rw [add_zero, eval_fsCircuit]
    exact sign_lookupParity x
  simp only [h, Fintype.expect_const, abs_one]

/-! ## Sizes -/

theorem card_block_le (s : ℕ) (hs : 0 < s) (c : ℕ) :
    (univ.filter fun a : Word b => blk s a = c).card ≤ s := by
  have h : (univ.filter fun a : Word b => blk s a = c).card ≤ (Ico (c * s) (c * s + s)).card := by
    refine card_le_card_of_injOn (fun a => (wordEquiv b a : ℕ)) ?_ ?_
    · intro a ha
      have ha' : (wordEquiv b a : ℕ) / s = c := (mem_filter.1 ha).2
      simp only [coe_Ico, Set.mem_Ico]
      constructor
      · rw [← ha']
        exact Nat.div_mul_le_self _ _
      · rw [← ha']
        exact Nat.lt_div_mul_add hs
    · intro a _ a' _ h
      exact (wordEquiv b).injective (Fin.ext h)
  simpa using h

theorem card_sset_le (s : ℕ) (hs : 0 < s) (w : ℤ) : (sset b B s w).card ≤ B * s := by
  have hsub : sset b B s w ⊆ (tset B w).biUnion fun c => univ.filter fun a : Word b => blk s a = c := by
    intro a ha
    exact mem_biUnion.2 ⟨blk s a, (mem_filter.1 ha).2, mem_filter.2 ⟨mem_univ _, rfl⟩⟩
  have htc : (tset B w).card ≤ B := by
    unfold tset
    split_ifs with h
    · exact h
    · simp
  calc (sset b B s w).card ≤ _ := card_le_card hsub
    _ ≤ ∑ c ∈ tset B w, (univ.filter fun a : Word b => blk s a = c).card := card_biUnion_le
    _ ≤ ∑ _c ∈ tset B w, s := sum_le_sum fun c _ => card_block_le s hs c
    _ = (tset B w).card * s := by rw [sum_const, smul_eq_mul]
    _ ≤ B * s := Nat.mul_le_mul_right _ htc

theorem length_vsOf (s : ℕ) (w : ℤ) : (vsOf b B s w).length = B * b + (sset b B s w).card := by
  unfold vsOf addrVars
  rw [List.length_append, List.length_map, Finset.length_toList, List.length_flatMap]
  simp only [List.length_map, List.length_finRange, List.map_const', List.sum_replicate,
    smul_eq_mul]

theorem msgFS_lt (s : ℕ) (X : Fin B → Word b) :
    msgFS s X < (2 : ℤ) ^ ((2 ^ b - 1) / s + 1) := by
  have hsub : blocks s X ⊆ range ((2 ^ b - 1) / s + 1) := by
    intro c hc
    obtain ⟨i, -, rfl⟩ := mem_image.1 hc
    refine mem_range.2 (Nat.lt_succ_of_le (Nat.div_le_div_right ?_))
    have := (wordEquiv b (X i)).isLt
    omega
  have h1 : ∑ c ∈ blocks s X, 2 ^ c ≤ ∑ c ∈ range ((2 ^ b - 1) / s + 1), 2 ^ c :=
    sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => Nat.zero_le _
  have h2 := geom_two ((2 ^ b - 1) / s + 1)
  have h3 : ∑ c ∈ blocks s X, 2 ^ c < 2 ^ ((2 ^ b - 1) / s + 1) := by omega
  unfold msgFS
  exact_mod_cast h3

end Thm7

open Thm7

/-- **Fractional sharpness** (paper, after "Entropy and sharpness"). -/
theorem theorem7FracSharp : Theorem7FracSharp := by
  intro η α c₀ hη hη1 hα hc₀
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨(2 / α + 1) * Real.log 2, by positivity, ⌈2 / α⌉₊ + 1, ?_⟩
  intro b hb B hB1 hB2
  have hb1 : 1 ≤ b := by omega
  have hb0 : (0 : ℝ) < b := by exact_mod_cast hb1
  have hM : (0 : ℝ) < 2 ^ b := by positivity
  have hαb : 2 ≤ α * b := by
    have h1 : 2 / α ≤ (⌈2 / α⌉₊ : ℝ) := Nat.le_ceil _
    have h2 : ((⌈2 / α⌉₊ : ℕ) : ℝ) + 1 ≤ b := by exact_mod_cast hb
    have h3 : 2 / α ≤ b := by linarith
    rwa [div_le_iff₀ hα, mul_comm] at h3
  have hBpos : (0 : ℝ) < B := lt_of_lt_of_le (by positivity) hB1
  have hB1' : 1 ≤ B := by exact_mod_cast (show 0 < B by exact_mod_cast hBpos)
  -- `B b ≤ (1 - η - α) M`
  have hBb : (B : ℝ) * b ≤ (1 - η - α) * 2 ^ b := by
    have h := hB2
    rw [← le_sub_iff_add_le, div_le_iff₀ hM] at h
    linarith
  set x : ℝ := α * 2 ^ b / B with hx
  have hx2 : 2 ≤ x := by
    rw [hx, le_div_iff₀ hBpos]
    have : (B : ℝ) * b ≤ 2 ^ b := by nlinarith
    nlinarith
  set s : ℕ := ⌊x⌋₊ with hsdef
  have hsx : (s : ℝ) ≤ x := Nat.floor_le (by linarith)
  have hxs : x / 2 ≤ s := by
    have := Nat.lt_floor_add_one x
    linarith
  have hs : 0 < s := by
    have : (0 : ℝ) < s := by linarith
    exact_mod_cast this
  set m : ℕ := (2 ^ b - 1) / s + 1 with hm
  refine ⟨2 ^ m, ?_, fun X => msgFS s X, fun w => fsCircuit b B s w, ?_, ?_, selCorr_fs s⟩
  · -- the number of messages
    have hm1 : ((2 ^ b - 1) / s : ℕ) ≤ (2 : ℝ) ^ b / s := by
      rw [le_div_iff₀ (by exact_mod_cast hs)]
      have h := Nat.div_mul_le_self (2 ^ b - 1) s
      have h' : ((2 ^ b - 1) / s * s : ℕ) ≤ 2 ^ b := h.trans (Nat.sub_le _ _)
      exact_mod_cast h'
    have hm2 : (2 : ℝ) ^ b / s ≤ 2 * B / α := by
      rw [div_le_div_iff₀ (by exact_mod_cast hs) hα]
      have : (2 : ℝ) ^ b * α = x * B := by rw [hx]; field_simp
      nlinarith
    have hmB : (m : ℝ) ≤ (2 / α + 1) * B := by
      rw [hm]
      push_cast
      have h1 : (1 : ℝ) ≤ B := by exact_mod_cast hB1'
      have : 2 * (B : ℝ) / α = 2 / α * B := by ring
      nlinarith
    calc ((2 ^ m : ℕ) : ℝ) = Real.exp (m * Real.log 2) := by
          rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]
          push_cast
          ring
      _ ≤ Real.exp ((2 / α + 1) * Real.log 2 * B) := by
          refine Real.exp_le_exp.2 ?_
          nlinarith
  · intro X
    refine ⟨by unfold msgFS; positivity, ?_⟩
    have := msgFS_lt s X
    push_cast
    exact this
  · intro w
    have hlen : ((vsOf b B s w).length : ℝ) ≤ (1 - η) * 2 ^ b := by
      rw [length_vsOf]
      have h1 : (sset b B s w).card ≤ B * s := card_sset_le s hs w
      have h2 : ((B * s : ℕ) : ℝ) ≤ α * 2 ^ b := by
        push_cast
        calc (B : ℝ) * s ≤ B * x := mul_le_mul_of_nonneg_left hsx hBpos.le
          _ = α * 2 ^ b := by rw [hx]; field_simp
      have h1' : ((sset b B s w).card : ℝ) ≤ ((B * s : ℕ) : ℝ) := by exact_mod_cast h1
      push_cast
      linarith
    refine ⟨binCircuit_wf _ _, fun q _ => binCircuit_groupOrderLe _ _ q, ?_, ?_⟩
    · have h := wires_bin_le (vsOf b B s w) (fOf b B s w)
      have h' : ((fsCircuit b B s w).wires : ℝ) ≤ 2 * (vsOf b B s w).length := by
        exact_mod_cast h
      have : (1 - η) * (2 : ℝ) ^ b ≤ 2 ^ b := by nlinarith
      linarith
    · unfold fsCircuit
      rw [outputCost_bin]
      exact mul_le_mul_of_nonneg_right hlen hlog2.le

end

end SelectiveLookup
