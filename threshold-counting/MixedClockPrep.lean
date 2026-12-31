module

public import MixedMain
public import Clock2Roster
public import ClockCompile
public import FamiliesClock

@[expose] public section

/-!
# Instrumented input normalization of Theorem 6

The twin `cprep` of the normalization of `MixedNormal`: per comparison the table denominators and
caps (`ctableSetup` of Theorem 1, rows enumerated from the coordinate order), the clearing
multiple `den i`, the constant (cleared threshold, cleared empty-mask coefficients, strict
correction); the list of distinct nonempty masks (filter and instrumented `dedup`, every mask
comparison charged one step per coordinate); the merged integer coefficients; the score bound
and the width (binary logarithm by halving); and the exemption test at grid depth `q`. Every
value is proved equal to the corresponding pure quantity (`*_val`).

Mask tests (`cnonempty`, `cmaskEq`, `cisEmpty`) are charged `v + 1`, one step per coordinate of a
bit-vector mask; a lookup in a list is charged its length; every arithmetic operation is charged
`opCost` on its actual operands.
-/


namespace ThresholdCounting.Mixed
open Counted Finset ParityScope ProductPanel

/-! ### Small instrumented operations -/

def iaddc (x y : ℤ) : Counted ℤ := ⟨x + y, opCost x y⟩
def isubc (x y : ℤ) : Counted ℤ := ⟨x - y, opCost x y⟩
def inegc (x : ℤ) : Counted ℤ := ⟨-x, opCost x 0⟩
def nabsc (x : ℤ) : Counted ℕ := ⟨x.natAbs, opCost x 0⟩
def nminc (x y : ℕ) : Counted ℕ := ⟨min x y, opCost x y⟩

@[simp] lemma iaddc_val (x y : ℤ) : (iaddc x y).val = x + y := rfl
@[simp] lemma isubc_val (x y : ℤ) : (isubc x y).val = x - y := rfl
@[simp] lemma inegc_val (x : ℤ) : (inegc x).val = -x := rfl
@[simp] lemma nabsc_val (x : ℤ) : (nabsc x).val = x.natAbs := rfl
@[simp] lemma nminc_val (x y : ℕ) : (nminc x y).val = min x y := rfl
@[simp] lemma iaddc_cost (x y : ℤ) : (iaddc x y).cost = opCost x y := rfl
@[simp] lemma isubc_cost (x y : ℤ) : (isubc x y).cost = opCost x y := rfl
@[simp] lemma inegc_cost (x : ℤ) : (inegc x).cost = opCost x 0 := rfl
@[simp] lemma nabsc_cost (x : ℤ) : (nabsc x).cost = opCost x 0 := rfl
@[simp] lemma nminc_cost (x y : ℕ) : (nminc x y).cost = opCost x y := rfl

section lists
variable {α : Type}

/-- Sum of counted integers (right fold), each addition charged. -/
def cisum (f : α → Counted ℤ) : List α → Counted ℤ
  | [] => pure 0
  | x :: xs => do
    let v ← f x
    let r ← cisum f xs
    iaddc v r

@[simp] lemma cisum_val (f : α → Counted ℤ) (l : List α) :
    (cisum f l).val = (l.map fun x => (f x).val).sum := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp [cisum, ih]

lemma isum_natAbs_le (l : List α) (g : α → ℤ) {A : ℕ} (h : ∀ x ∈ l, (g x).natAbs ≤ A) :
    (l.map g).sum.natAbs ≤ l.length * A := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    have h1 := h x (by simp)
    have h2 := ih fun y hy => h y (List.mem_cons_of_mem _ hy)
    refine (Int.natAbs_add_le _ _).trans ?_
    rw [Nat.succ_mul]; omega

lemma cisum_cost (f : α → Counted ℤ) (l : List α) {c A G : ℕ} (h : ∀ x ∈ l, (f x).cost ≤ c)
    (hb : ∀ x ∈ l, (f x).val.natAbs ≤ A) (hA : (l.length + 1) * A ≤ 2^G) :
    (cisum f l).cost ≤ l.length * (c + opB G) := by
  induction l with
  | nil => simp [cisum]
  | cons x xs ih =>
    have h1 := h x (by simp)
    have hx := hb x (by simp)
    have hA' : (xs.length + 1) * A ≤ 2^G := le_trans (Nat.mul_le_mul_right _ (by simp)) hA
    have h2 := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
      (fun y hy => hb y (List.mem_cons_of_mem _ hy)) hA'
    have hs : ((cisum f xs).val).natAbs ≤ 2^G := by
      rw [cisum_val]
      refine (isum_natAbs_le xs _ fun y hy => hb y (List.mem_cons_of_mem _ hy)).trans ?_
      exact le_trans (Nat.mul_le_mul_right _ (Nat.le_succ _)) hA'
    have hxA : A ≤ 2^G := le_trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)) hA
    have h3 : opCost ((f x).val : ℚ) ((cisum f xs).val : ℚ) ≤ opB G :=
      opCost_fits (Fits.int (hx.trans hxA)) (Fits.int hs)
    simp only [cisum, bind_cost, iaddc_cost, List.length_cons]
    rw [Nat.succ_mul]; omega

/-- Instrumented `List.filter`. -/
def cfilterM (pr : α → Counted Bool) : List α → Counted (List α)
  | [] => pure []
  | x :: xs => do
    let b ← pr x
    let r ← cfilterM pr xs
    tick 2
    pure (if b then x :: r else r)

@[simp] lemma cfilterM_val (pr : α → Counted Bool) (l : List α) :
    (cfilterM pr l).val = l.filter fun x => (pr x).val := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [cfilterM, bind_val, pure_val, ih]
    by_cases h : (pr x).val <;> simp [h]

lemma cfilterM_cost (pr : α → Counted Bool) (l : List α) {c : ℕ} (h : ∀ x ∈ l, (pr x).cost ≤ c) :
    (cfilterM pr l).cost ≤ l.length * (c + 2) := by
  induction l with
  | nil => simp [cfilterM]
  | cons x xs ih =>
    have h1 := h x (by simp)
    have h2 := ih fun y hy => h y (List.mem_cons_of_mem _ hy)
    simp only [cfilterM, bind_cost, tick_cost, pure_cost, List.length_cons]
    rw [Nat.succ_mul]; omega

lemma sum_map_ite (l : List α) (pr : α → Prop) [DecidablePred pr] (g : α → ℤ) :
    (l.map fun x => if pr x then g x else 0).sum = ((l.filter fun x => decide (pr x)).map g).sum := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    by_cases h : pr x <;> simp [h, ih]

end lists

/-- `2^k` by repeated doubling. -/
def cpow2 : ℕ → Counted ℕ
  | 0 => pure 1
  | k+1 => do
    let r ← cpow2 k
    nmulc 2 r

@[simp] lemma cpow2_val (k : ℕ) : (cpow2 k).val = 2^k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [cpow2, ih, pow_succ, mul_comm]

lemma opB_mono {a b : ℕ} (h : a ≤ b) : opB a ≤ opB b := by
  unfold opB; exact Nat.pow_le_pow_left (by omega) 2

lemma cpow2_cost (k : ℕ) : (cpow2 k).cost ≤ k * opB k := by
  induction k with
  | zero => simp [cpow2]
  | succ k ih =>
    have h2 : (2:ℕ) ≤ 2^(k+1) := by
      have := Nat.one_le_two_pow (n := k); rw [pow_succ]; omega
    have h3 : opCost ((2:ℕ) : ℚ) ((cpow2 k).val : ℚ) ≤ opB (k+1) := by
      rw [cpow2_val]; exact opCost_nat h2 (pow_le_pow_of (Nat.le_succ k))
    have h4 := opB_mono (Nat.le_succ k)
    have h5 : k * opB k ≤ k * opB (k+1) := Nat.mul_le_mul_left _ h4
    simp only [cpow2, bind_cost, nmulc_cost]
    rw [Nat.succ_mul]
    have : opCost ((2:ℕ) : ℚ) ((cpow2 k).val : ℚ) = opCost (2:ℕ) (cpow2 k).val := rfl
    omega

/-- `scale q D = q.num * (D / q.den)`: one division and one multiplication. -/
def cscale (q : ℚ) (D : ℕ) : Counted ℤ := do
  let t ← ndivc D q.den
  imulc q.num t

@[simp] lemma cscale_val (q : ℚ) (D : ℕ) : (cscale q D).val = scale q D := rfl

/-! ### Mask tests, one step per coordinate -/

section masks
variable {I : Type} [DecidableEq I]

def cisEmpty (n : ℕ) (a : Finset I) : Counted Bool := do
  tick (n + 1)
  pure (decide (a = ∅))

def cnonempty (n : ℕ) (a : Finset I) : Counted Bool := do
  tick (n + 1)
  pure (decide (a ≠ ∅))

def cmaskEq (n : ℕ) (a b : Finset I) : Counted Bool := do
  tick (n + 1)
  pure (decide (a = b))

@[simp] lemma cisEmpty_val (n : ℕ) (a : Finset I) : (cisEmpty n a).val = decide (a = ∅) := rfl
@[simp] lemma cnonempty_val (n : ℕ) (a : Finset I) : (cnonempty n a).val = decide (a ≠ ∅) := rfl
@[simp] lemma cmaskEq_val (n : ℕ) (a b : Finset I) : (cmaskEq n a b).val = decide (a = b) := rfl
@[simp] lemma cisEmpty_cost (n : ℕ) (a : Finset I) : (cisEmpty n a).cost = n + 1 := by
  simp [cisEmpty]
@[simp] lemma cnonempty_cost (n : ℕ) (a : Finset I) : (cnonempty n a).cost = n + 1 := by
  simp [cnonempty]
@[simp] lemma cmaskEq_cost (n : ℕ) (a b : Finset I) : (cmaskEq n a b).cost = n + 1 := by
  simp [cmaskEq]

end masks

/-! ### The normalization twin -/

def mbools : Roster Bool := ⟨false, [true], by simp, fun b => by cases b <;> simp⟩

namespace MixedInput
variable {I K : Type} [Fintype I] [DecidableEq I] [Fintype K] [DecidableEq K]
  {J : K → Type} [∀ i, Fintype (J i)] {d : ℕ} (P : MixedInput I K J d)
variable (io : Order I) (ko : Order K) (js : ∀ i, Order (J i))

def tablePairs (i : K) : List (ℕ × ℕ) :=
  (js i).items.map fun j => ((P.tab i j).den, (P.tab i j).fraction.cap)

/-- The clearing multiple `den i`: table denominators (with caps) by `ctableSetup`, then the
products. -/
def cden (i : K) : Counted (ℕ × List (ℕ × ℕ)) := do
  let ps ← cmapM (fun j => ctableSetup io.items.length (fun _ => mbools) io (P.tab i j)) (js i).items
  let D1 ← cprodM (fun p => pure p.1) ps
  let D2 ← nmulc D1 (P.thr i).den
  let D3 ← cprodM (fun t => pure t.2.den) (P.par i)
  let D ← nmulc D2 D3
  pure (D, ps)

omit [Fintype I] [Fintype K] [DecidableEq K] in
lemma cden_val (i : K) : (P.cden io js i).val = (P.den i, P.tablePairs js i) := by
  have hP : (((js i).items.map fun j => ((P.tab i j).den, (P.tab i j).fraction.cap)).map
      fun p => p.1).prod = ∏ j, (P.tab i j).den := by
    simp only [List.map_map, Function.comp_def]; exact Order.prod_eq _ _
  simp only [cden, bind_val, cmapM_val, ctableSetup_val, cprodM_val, pure_val, nmulc_val, hP]
  rfl

/-- The constant of comparison `i`. -/
def cconstFrom (den : K → ℕ) (i : K) : Counted ℤ := do
  let s0 ← cscale (P.thr i) (den i)
  let s1 ← cisum (fun t => do
    let e ← cisEmpty io.items.length t.1
    if e then cscale t.2 (den i) else pure 0) (P.par i)
  let a ← inegc s0
  let b ← iaddc a s1
  isubc b (if P.strict i then 1 else 0)

def cconst (i : K) : Counted ℤ :=
  P.cconstFrom io P.den i

omit [Fintype I] [Fintype K] [DecidableEq K] in
lemma cconst_val (i : K) : (P.cconst io i).val = P.constant i := by
  simp only [cconst, cconstFrom, bind_val, cisum_val, inegc_val, iaddc_val, isubc_val, cscale_val]
  rw [List.map_congr_left (g := fun t => if t.1 = ∅ then scale t.2 (P.den i) else 0)
    (fun t _ => by by_cases h : t.1 = ∅ <;> simp [h]), sum_map_ite]
  rfl

/-- Charge each comparison visit, projection (read and write), and
source visit during concatenation. `cflatMapM` pays the output write. -/
def projectedMasks (i : K) : Counted (List (Finset I)) :=
  ⟨(P.par i).map Prod.fst, 1 + 3 * (P.par i).length⟩

/-- The distinct nonempty masks. -/
def cmasks : Counted (List (Finset I)) := do
  let all ← cflatMapM P.projectedMasks ko.items
  let ne ← cfilterM (cnonempty io.items.length) all
  cdedup (cmaskEq io.items.length) ne

omit [Fintype I] [Fintype K] [DecidableEq K] [(i : K) → Fintype (J i)] in
lemma cmasks_val : (P.cmasks io ko).val = P.maskList ko := by
  simp only [cmasks, bind_val, cflatMapM_val, projectedMasks, cfilterM_val, cnonempty_val]
  rw [cdedup_val _ (fun _ _ => rfl)]
  rfl

/-- The merged coefficient of mask `a` in comparison `i` (the mask is looked up in the list). -/
def ccoefFrom (len : ℕ) (den : K → ℕ) (keys : P.Mk ko → Finset I) (i : K) (a : P.Mk ko) : Counted ℤ := do
  tick len
  cisum (fun t => do
    let e ← cmaskEq io.items.length t.1 (keys a)
    if e then cscale t.2 (den i) else pure 0) (P.par i)

def ccoef (i : K) (a : P.Mk ko) : Counted ℤ :=
  P.ccoefFrom io ko (P.maskList ko).length P.den (P.mask ko) i a

omit [Fintype I] [Fintype K] [DecidableEq K] in
lemma ccoef_val (i : K) (a : P.Mk ko) : (P.ccoef io ko i a).val = P.coef ko i a := by
  simp only [ccoef, ccoefFrom, bind_val, tick, cisum_val]
  rw [List.map_congr_left (g := fun t => if t.1 = P.mask ko a then scale t.2 (P.den i) else 0)
    (fun t _ => by by_cases h : t.1 = P.mask ko a <;> simp [h]), sum_map_ite]
  rfl

private lemma sumN_map {α β : Type} (g : β → Counted ℕ) (f : α → β) (xs : List α) :
    csumN g (xs.map f) = csumN (fun x => g (f x)) xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.map_cons, csumN, ih]

/-- The score bound and the width of comparison `i`. -/
def cwidthFrom (ps : K → List (ℕ × ℕ)) (mo : Order (P.Mk ko)) (den : K → ℕ) (ct : K → ℤ) (cf : K → P.Mk ko → ℤ) (i : K) : Counted ℕ := do
  let s ← csumN (fun z => do
    let q ← ndivc (den i) z.1
    nmulc z.2 q) (ps i)
  let c0 ← nabsc (ct i)
  let cs ← csumN (fun a => nabsc (cf i a)) mo.items
  let t1 ← naddc c0 s
  let bd ← naddc t1 cs
  clog2 bd bd

def cwidth (i : K) : Counted ℕ :=
  P.cwidthFrom ko (P.tablePairs js) (maskOrder (P.maskList ko).length) P.den P.constant (P.coef ko) i

omit [Fintype I] [Fintype K] [DecidableEq K] in
lemma cwidth_val (i : K) : (P.cwidth ko js i).val = P.width ko i := by
  have h1 : ((js i).items.map fun j => (P.tab i j).fraction.cap * (P.den i / (P.tab i j).den)).sum =
      ∑ j, (P.tab i j).fraction.cap * (P.den i / (P.tab i j).den) := Order.sum_eq' _ _
  have h2 : ((maskOrder (P.maskList ko).length).items.map fun a => (P.coef ko i a).natAbs).sum =
      ∑ a : P.Mk ko, (P.coef ko i a).natAbs := Order.sum_eq' _ _
  simp only [cwidth, cwidthFrom, tablePairs, sumN_map, bind_val, csumN_val, ndivc_val, nmulc_val, nabsc_val, naddc_val, h1, h2]
  rw [clog2_val _ _ le_rfl]
  rfl

/-- Exemption is decided at grid depth `min q (width + 1)`. -/
lemma exempt_den_iff (c : ℤ) (w q : ℕ) :
    ((2 : ℚ) ^ (min q (w + 1)) * (2 * (c : ℚ) / (2 * half w))).den = 1 ↔
      ((2 : ℚ) ^ q * (2 * (c : ℚ) / (2 * half w))).den = 1 := by
  rcases le_total q (w + 1) with h | h
  · rw [min_eq_left h]
  · rw [min_eq_right h]
    have e1 : (2 : ℚ) ^ (w + 1) * (2 * (c : ℚ) / (2 * half w)) = ((c : ℤ) : ℚ) := by
      unfold half; push_cast; field_simp; ring
    have e2 : (2 : ℚ) ^ q * (2 * (c : ℚ) / (2 * half w)) = ((c * 2 ^ (q - (w + 1)) : ℤ) : ℚ) := by
      have hq : q = (q - (w + 1)) + (w + 1) := by omega
      conv_lhs => rw [hq, pow_add, mul_assoc, e1]
      push_cast; ring
    rw [e1, e2]
    exact iff_of_true (Rat.den_intCast _) (Rat.den_intCast _)

/-- One exemption test: is `2^q · 2 c_ia / 2^{b_i}` an integer? -/
def cexTestFrom (b : K → ℕ) (cf : K → P.Mk ko → ℤ) (q : ℕ) (a : P.Mk ko) (i : K) : Counted Bool := do
  let h ← cpow2 (b i + 1)
  let m ← nminc q (b i + 1)
  let t ← cpow2 m
  let a2 ← cmul 2 (cf i a)
  let d2 ← cmul 2 h
  let u ← cdiv a2 d2
  let z ← cmul t u
  tick (scalarBits z)
  pure (decide (z.den = 1))

def cexTest (q : ℕ) (a : P.Mk ko) (i : K) : Counted Bool :=
  P.cexTestFrom ko (P.width ko) (P.coef ko) q a i

omit [Fintype I] [Fintype K] [DecidableEq K] in
lemma cexTest_val (q : ℕ) (a : P.Mk ko) (i : K) :
    (P.cexTest ko q a i).val =
      decide (((2 : ℚ) ^ q * (2 * (P.coef ko i a : ℚ) / (2 * half (P.width ko i)))).den = 1) := by
  have e : ((2 : ℕ) ^ (P.width ko i + 1) : ℚ) = half (P.width ko i) := by
    unfold half; push_cast; ring
  simp only [cexTest, cexTestFrom, bind_val, cpow2_val, nminc_val, cmul_val, cdiv_val, tick, pure_val]
  rw [Bool.eq_iff_iff]
  simp only [decide_eq_true_eq]
  rw [← exempt_den_iff (P.coef ko i a) (P.width ko i) q]
  push_cast
  rw [show ((2 : ℚ) ^ (P.width ko i + 1)) = (half (P.width ko i) : ℚ) by
    unfold half; push_cast; ring]
  exact decide_eq_true_iff

/-- Exemption of mask `a`: all comparisons tested. -/
def cexemptFrom (b : K → ℕ) (cf : K → P.Mk ko → ℤ) (q : ℕ) (a : P.Mk ko) : Counted Bool := do
  let bs ← cmapM (P.cexTestFrom ko b cf q a) ko.items
  tick bs.length
  pure (bs.all id)

def cexempt (q : ℕ) (a : P.Mk ko) : Counted Bool :=
  P.cexemptFrom ko (P.width ko) (P.coef ko) q a

omit [Fintype I] [DecidableEq K] in
lemma cexempt_val (q : ℕ) (a : P.Mk ko) : (P.cexempt ko q a).val = decide (a ∈ P.exempt ko q) := by
  simp only [cexempt, cexemptFrom, show P.cexTestFrom ko (P.width ko) (P.coef ko) = P.cexTest ko from rfl, bind_val, cmapM_val, tick, pure_val, cexTest_val, exempt, mem_filter,
    mem_univ, true_and]
  rw [Bool.eq_iff_iff]
  simp only [List.all_map, List.all_eq_true, Function.comp, id, decide_eq_true_eq]
  exact ⟨fun h i => h i (ko.all i), fun h i _ => h i⟩


/-! ### Sizes and value bounds -/

/-- Encoding charge of a parity list: per term a bit-vector mask and its coefficient. -/
def parBits (n : ℕ) (l : List (Finset I × ℚ)) : ℕ := (l.map fun t => n + 1 + scalarBits t.2).sum

/-- Encoding charge of comparison `i`: threshold, tables (twice their literal size, plus one per
table) and parity terms. -/
def compBits (i : K) : ℕ :=
  scalarBits (P.thr i) + (∑ j, (1 + 2 * (P.tab i j).bits)) + parBits (Fintype.card I) (P.par i)

/-- Size of the normalization input, including the grid depth `q` in binary. -/
def normSize (q : ℕ) : ℕ :=
  Fintype.card I + 2 + Fintype.card K + scalarBits (q : ℚ) + ∑ i, P.compBits i

omit [Fintype I] [DecidableEq I] in
lemma length_le_parBits (n : ℕ) (l : List (Finset I × ℚ)) : l.length ≤ parBits n l := by
  induction l with
  | nil => simp [parBits]
  | cons t l ih => simp only [parBits, List.map_cons, List.sum_cons, List.length_cons] at ih ⊢; omega

omit [Fintype I] [DecidableEq I] in
lemma sb_le_parBits (n : ℕ) (l : List (Finset I × ℚ)) {t : Finset I × ℚ} (ht : t ∈ l) :
    scalarBits t.2 ≤ parBits n l := by
  induction l with
  | nil => simp at ht
  | cons s l ih =>
    simp only [parBits, List.map_cons, List.sum_cons] at ih ⊢
    rcases List.mem_cons.mp ht with rfl | h
    · omega
    · have := ih h; omega

lemma list_prod_le_pow {α : Type} (l : List α) (f g : α → ℕ) (h : ∀ x ∈ l, f x ≤ 2 ^ g x) :
    (l.map f).prod ≤ 2 ^ (l.map g).sum := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.prod_cons, List.sum_cons, pow_add]
    exact Nat.mul_le_mul (h x (by simp)) (ih fun y hy => h y (List.mem_cons_of_mem _ hy))

lemma den_le_of_bits (r : ℚ) : r.den ≤ 2 ^ scalarBits r :=
  le_trans (Nat.le_mul_of_pos_right _ (by omega)) (scalarBits_bound r)

lemma num_le_of_bits (r : ℚ) : r.num.natAbs ≤ 2 ^ scalarBits r :=
  le_trans (Nat.le_succ _) (le_trans (Nat.le_mul_of_pos_left _ r.den_pos) (scalarBits_bound r))

section bounds
variable {q L : ℕ} (hL : P.normSize q ≤ L)
include hL

omit [DecidableEq K] in
lemma nL_card_I : Fintype.card I ≤ L := by unfold normSize at hL; omega
omit [DecidableEq K] in
lemma nL_card_K : Fintype.card K ≤ L := by unfold normSize at hL; omega
omit [DecidableEq K] in
lemma nL_two : 2 ≤ L := by unfold normSize at hL; omega
omit [DecidableEq K] in
lemma nL_comp (i : K) : P.compBits i ≤ L := by
  have := single_le_sum (f := P.compBits) (fun _ _ => Nat.zero_le _) (mem_univ i)
  unfold normSize at hL; omega
omit [DecidableEq K] in
lemma nL_q : q ≤ 2 ^ L := by
  have h1 := num_le_of_bits (q : ℚ)
  have h2 : scalarBits (q : ℚ) ≤ L := by unfold normSize at hL; omega
  simp only [Rat.num_natCast, Int.natAbs_natCast] at h1
  exact h1.trans (pow_le_pow_of h2)
omit [DecidableEq K] in
lemma nL_thr (i : K) : scalarBits (P.thr i) ≤ L := by
  have := P.nL_comp hL i; unfold compBits at this; omega
omit [DecidableEq K] in
lemma nL_sumJ (i : K) : (∑ j, (1 + 2 * (P.tab i j).bits)) ≤ L := by
  have := P.nL_comp hL i; unfold compBits at this; omega
omit [DecidableEq K] in
lemma nL_J (i : K) : Fintype.card (J i) ≤ L := by
  refine le_trans ?_ (P.nL_sumJ hL i)
  rw [← Finset.card_univ, card_eq_sum_ones]; exact sum_le_sum fun _ _ => by omega
omit [DecidableEq K] in
lemma nL_tab (i : K) (j : J i) : 2 * (P.tab i j).bits ≤ L := by
  have := single_le_sum (f := fun j => 1 + 2 * (P.tab i j).bits) (fun _ _ => Nat.zero_le _) (mem_univ j)
  have := P.nL_sumJ hL i; omega
omit [DecidableEq K] in
lemma nL_parBits (i : K) : parBits (Fintype.card I) (P.par i) ≤ L := by
  have := P.nL_comp hL i; unfold compBits at this; omega
omit [DecidableEq K] in
lemma nL_par (i : K) : (P.par i).length ≤ L :=
  (length_le_parBits _ _).trans (P.nL_parBits hL i)
omit [DecidableEq K] in
lemma nL_parsb (i : K) {t : Finset I × ℚ} (ht : t ∈ P.par i) : scalarBits t.2 ≤ L :=
  (sb_le_parBits _ _ ht).trans (P.nL_parBits hL i)
omit [DecidableEq K] in
lemma nL_allpar : (∑ i, (P.par i).length) ≤ L := by
  have : (∑ i, (P.par i).length) ≤ ∑ i, P.compBits i := sum_le_sum fun i _ => by
    have := length_le_parBits (Fintype.card I) (P.par i); unfold compBits; omega
  unfold normSize at hL; omega
omit [DecidableEq K] in
lemma nL_masks : (P.maskList ko).length ≤ L := by
  refine le_trans ?_ (P.nL_allpar hL)
  unfold maskList
  refine ((List.dedup_sublist _).length_le.trans (List.length_filter_le _ _)).trans (le_of_eq ?_)
  rw [List.length_flatMap]
  simp only [List.length_map]
  exact Order.sum_eq' ko _
omit [DecidableEq K] in
lemma nL_den (i : K) : P.den i ≤ 2 ^ L := by
  have h1 : (∏ j, (P.tab i j).den) ≤ 2 ^ (∑ j, 2 * (P.tab i j).bits) := by
    rw [← prod_pow_eq_pow_sum]
    exact Finset.prod_le_prod fun j _ => table_den_le _ le_rfl
  have h2 := den_le_of_bits (P.thr i)
  have h3 : ((P.par i).map fun t => t.2.den).prod ≤ 2 ^ parBits (Fintype.card I) (P.par i) := by
    have := list_prod_le_pow (P.par i) (fun t => t.2.den)
      (fun t => Fintype.card I + 1 + scalarBits t.2) fun t _ =>
      (den_le_of_bits t.2).trans (pow_le_pow_of (Nat.le_add_left _ _))
    exact this
  have h4 : (∑ j, 2 * (P.tab i j).bits) ≤ ∑ j, (1 + 2 * (P.tab i j).bits) :=
    sum_le_sum fun _ _ => by omega
  have hc := P.nL_comp hL i
  unfold compBits at hc
  have hs : (∑ j, 2 * (P.tab i j).bits) + scalarBits (P.thr i) +
      parBits (Fintype.card I) (P.par i) ≤ L := by omega
  unfold den
  calc _ ≤ 2 ^ (∑ j, 2 * (P.tab i j).bits) * 2 ^ scalarBits (P.thr i) *
        2 ^ parBits (Fintype.card I) (P.par i) := Nat.mul_le_mul (Nat.mul_le_mul h1 h2) h3
    _ = 2 ^ ((∑ j, 2 * (P.tab i j).bits) + scalarBits (P.thr i) +
        parBits (Fintype.card I) (P.par i)) := by rw [pow_add, pow_add]
    _ ≤ 2 ^ L := pow_le_pow_of hs

omit hL in
lemma scale_le {c : ℚ} {D L : ℕ} (hc : scalarBits c ≤ L) (hD : D ≤ 2 ^ L) :
    (scale c D).natAbs ≤ 2 ^ (2 * L) := by
  unfold scale
  rw [Int.natAbs_mul, Int.natAbs_natCast, two_mul, pow_add]
  exact Nat.mul_le_mul ((num_le_of_bits c).trans (pow_le_pow_of hc)) ((Nat.div_le_self _ _).trans hD)

omit hL in
lemma succ_le_two_pow (L : ℕ) (h : 2 ≤ L) : L + 2 ≤ 2 ^ L := by
  induction L with
  | zero => omega
  | succ m ih =>
    rcases Nat.lt_or_ge m 2 with h' | h'
    · interval_cases m <;> simp_all
    · have := ih h'; rw [pow_succ]; omega

omit [DecidableEq K] in
lemma nL_const (i : K) : (P.constant i).natAbs ≤ 2 ^ (3 * L) := by
  have hd := P.nL_den hL i
  have h0 := scale_le (P.nL_thr hL i) hd
  have h1 : ((((P.par i).filter fun t => t.1 = ∅).map fun t => scale t.2 (P.den i)).sum).natAbs ≤
      L * 2 ^ (2 * L) := by
    refine (isum_natAbs_le _ _ fun t ht => scale_le (P.nL_parsb hL i (List.mem_filter.mp ht).1) hd).trans ?_
    exact Nat.mul_le_mul_right _ ((List.length_filter_le _ _).trans (P.nL_par hL i))
  have h2 : (if P.strict i then (1 : ℤ) else 0).natAbs ≤ 2 ^ (2 * L) := by
    split <;> simp [Nat.one_le_two_pow]
  have h3 := succ_le_two_pow L (P.nL_two hL)
  have h4 : (L + 2) * 2 ^ (2 * L) ≤ 2 ^ L * 2 ^ (2 * L) := Nat.mul_le_mul_right _ h3
  rw [show 3 * L = L + 2 * L by ring, pow_add]
  unfold constant
  refine (Int.natAbs_sub_le _ _).trans ?_
  have := Int.natAbs_add_le (-scale (P.thr i) (P.den i))
    ((((P.par i).filter fun t => t.1 = ∅).map fun t => scale t.2 (P.den i)).sum)
  rw [Int.natAbs_neg] at this
  have e : (L + 2) * 2 ^ (2 * L) = 2 ^ (2 * L) + L * 2 ^ (2 * L) + 2 ^ (2 * L) := by ring
  omega

omit [DecidableEq K] in
lemma nL_coef (i : K) (a : P.Mk ko) : (P.coef ko i a).natAbs ≤ 2 ^ (3 * L) := by
  have hd := P.nL_den hL i
  unfold coef
  refine (isum_natAbs_le _ _ fun t ht => scale_le (P.nL_parsb hL i (List.mem_filter.mp ht).1) hd).trans ?_
  rw [show 3 * L = L + 2 * L by ring, pow_add]
  exact Nat.mul_le_mul_right _ (((List.length_filter_le _ _).trans (P.nL_par hL i)).trans
    (le_trans (by omega) (succ_le_two_pow L (P.nL_two hL))))

omit [DecidableEq K] in
lemma nL_bound (i : K) : P.bound ko i ≤ 2 ^ (5 * L) := by
  have hd := P.nL_den hL i
  have h0 := P.nL_const hL i
  have h1 : (∑ j, (P.tab i j).fraction.cap * (P.den i / (P.tab i j).den)) ≤ L * 2 ^ (3 * L) := by
    refine (sum_le_card_nsmul _ _ (2 ^ (3 * L)) fun j _ => ?_).trans ?_
    · have := table_cap_le (P.tab i j) (P.nL_tab hL i j)
      have h2 : P.den i / (P.tab i j).den ≤ 2 ^ (2 * L) :=
        (Nat.div_le_self _ _).trans (hd.trans (pow_le_pow_of (by omega)))
      calc _ ≤ 2 ^ L * 2 ^ (2 * L) := Nat.mul_le_mul this h2
        _ = 2 ^ (3 * L) := by rw [← pow_add]; ring_nf
    · rw [smul_eq_mul, card_univ]; exact Nat.mul_le_mul_right _ (P.nL_J hL i)
  have h2 : (∑ a : P.Mk ko, (P.coef ko i a).natAbs) ≤ L * 2 ^ (3 * L) := by
    refine (sum_le_card_nsmul _ _ (2 ^ (3 * L)) fun a _ => P.nL_coef ko hL i a).trans ?_
    rw [smul_eq_mul, card_univ, Fintype.card_fin]; exact Nat.mul_le_mul_right _ (P.nL_masks ko hL)
  have h3 := succ_le_two_pow L (P.nL_two hL)
  have h5 : 2 * 2 ^ L ≤ 2 ^ L * 2 ^ L := Nat.mul_le_mul_right _ (by omega)
  have h6 : 2 * L + 1 ≤ 2 ^ (2 * L) := by rw [two_mul, pow_add]; omega
  have h4 : (2 * L + 1) * 2 ^ (3 * L) ≤ 2 ^ (2 * L) * 2 ^ (3 * L) := Nat.mul_le_mul_right _ h6
  rw [show 5 * L = 2 * L + 3 * L by ring, pow_add]
  unfold bound
  have e : (2 * L + 1) * 2 ^ (3 * L) = 2 ^ (3 * L) + L * 2 ^ (3 * L) + L * 2 ^ (3 * L) := by ring
  omega

omit [DecidableEq K] in
lemma nL_width (i : K) : P.width ko i ≤ 5 * L := by
  unfold width extraBits
  exact (Nat.log_mono_right (P.nL_bound ko hL i)).trans_eq (Nat.log_pow (by decide) _)

end bounds

/-- Tables passed to the mixed solver. The index type fixes only the number
of distinct masks. All masks, coefficients and decisions are stored values. -/
structure Prepared (I K M : Type) where
  order : Order M
  den : K → ℕ
  ct : K → ℤ
  mask : M → Finset I
  coef : K → M → ℤ
  bits : K → ℕ
  free : M → Bool

def reference (q : ℕ) : Prepared I K (P.Mk ko) :=
  ⟨maskOrder (P.maskList ko).length, P.den, P.constant, P.mask ko, P.coef ko, P.width ko, fun a => decide (a ∈ P.exempt ko q)⟩

def keysOf (l : List (Finset I)) (a : P.Mk ko) : Finset I := l[a.val]?.getD ∅

omit [Fintype I] [Fintype K] [DecidableEq K] [(i : K) → Fintype (J i)] in
lemma keysOf_val : P.keysOf ko (P.maskList ko) = P.mask ko := by
  funext a
  unfold keysOf
  rw [List.getElem?_eq_getElem a.isLt]
  rfl

/-- Relabel the computed enumeration; only the result type uses the specification. -/
def measuredOrder (m : ℕ) {n : ℕ} (h : m = n) : Order (Fin n) :=
  h ▸ maskOrder m

private lemma measuredOrder_eq (m : ℕ) {n : ℕ} (h : m = n) :
    measuredOrder m h = maskOrder n := by
  subst n
  rfl

/-- Traverse the returned mask list to count it and materialize its index order once. -/
def indexedMasks : Counted (List (Finset I) × Order (P.Mk ko)) :=
  let ms := P.cmasks io ko
  let n := ms.val.length
  ⟨(ms.val, measuredOrder n (congrArg List.length (P.cmasks_val io ko))), ms.cost + (n + n)⟩

omit [Fintype I] [Fintype K] [DecidableEq K] [(i : K) → Fintype (J i)] in
lemma indexedMasks_val : (P.indexedMasks io ko).val =
    (P.maskList ko, maskOrder (P.maskList ko).length) := by
  simp only [indexedMasks, measuredOrder_eq, cmasks_val]

/-- Build indexed tables, consuming the earlier results at each step. -/
def cprep (q : ℕ) : Counted (Prepared I K (P.Mk ko)) := do
  let scales ← Families.cfillD (Q := fun _ => ℕ × List (ℕ × ℕ)) (P.cden io js) (fun _ => (1, [])) ko.items
  let den := fun i => (scales i).1
  let ct ← Families.cfillD (Q := fun _ => ℤ) (P.cconstFrom io den) (fun _ => 0) ko.items
  let masks ← P.indexedMasks io ko
  let keys := P.keysOf ko masks.1
  let mo := masks.2
  let cf ← Families.cfillD (Q := fun _ => P.Mk ko → ℤ) (fun i =>
    Families.cfillD (Q := fun _ => ℤ) (P.ccoefFrom io ko masks.1.length den keys i) (fun _ => 0) mo.items)
      (fun _ _ => 0) ko.items
  let b ← Families.cfillD (Q := fun _ => ℕ) (P.cwidthFrom ko (fun i => (scales i).2) mo den ct cf) (fun _ => 0) ko.items
  let ex ← Families.cfillD (Q := fun _ => Bool) (P.cexemptFrom ko b cf q) (fun _ => false) mo.items
  pure ⟨mo,den,ct,keys,cf,b,ex⟩

omit [Fintype I] in
lemma cprep_val (q : ℕ) : (P.cprep io ko js q).val = P.reference ko q := by
  simp only [cprep, bind_val, pure_val, Families.cfillD_val, cden_val, indexedMasks_val, keysOf_val,
    show P.cconstFrom io P.den = P.cconst io from rfl, cconst_val, show P.ccoefFrom io ko (P.maskList ko).length P.den (P.mask ko) = P.ccoef io ko from rfl, ccoef_val, show P.cwidthFrom ko (P.tablePairs js) (maskOrder (P.maskList ko).length) P.den P.constant (P.coef ko) = P.cwidth ko js from rfl, cwidth_val, show P.cexemptFrom ko (P.width ko) (P.coef ko) = P.cexempt ko from rfl, cexempt_val]
  rfl

/-! ### Cost of the normalization twin -/

lemma cscale_cost {c : ℚ} {D L : ℕ} (hc : scalarBits c ≤ L) (hD : D ≤ 2 ^ L) :
    (cscale c D).cost ≤ 2 * opB L := by
  have h1 : opCost (D : ℚ) (c.den : ℚ) ≤ opB L :=
    opCost_nat hD ((den_le_of_bits c).trans (pow_le_pow_of hc))
  have h2 : opCost ((c.num : ℤ) : ℚ) (((D / c.den : ℕ) : ℤ) : ℚ) ≤ opB L :=
    opCost_fits (Fits.int ((num_le_of_bits c).trans (pow_le_pow_of hc)))
      (Fits.int (by rw [Int.natAbs_natCast]; exact (Nat.div_le_self _ _).trans hD))
  simp only [cscale, bind_cost, ndivc_cost, imulc_cost, ndivc_val]
  have e1 : opCost (D : ℚ) (c.den : ℚ) = opCost D c.den := rfl
  have e2 : opCost ((c.num : ℤ) : ℚ) (((D / c.den : ℕ) : ℤ) : ℚ) = opCost c.num ((D / c.den : ℕ) : ℤ) := rfl
  omega

lemma mbools_length : mbools.items.length ≤ 2 := by decide

section costs
variable {q L : ℕ} (hL : P.normSize q ≤ L)
include hL

omit [DecidableEq K] in
lemma nL_tabden (i : K) : (∏ j, (P.tab i j).den) ≤ 2 ^ L := by
  have h1 : (∏ j, (P.tab i j).den) ≤ 2 ^ (∑ j, 2 * (P.tab i j).bits) := by
    rw [← prod_pow_eq_pow_sum]
    exact Finset.prod_le_prod fun j _ => table_den_le _ le_rfl
  have h4 : (∑ j, 2 * (P.tab i j).bits) ≤ ∑ j, (1 + 2 * (P.tab i j).bits) :=
    sum_le_sum fun _ _ => by omega
  exact h1.trans (pow_le_pow_of (h4.trans (P.nL_sumJ hL i)))

omit [DecidableEq K] in
lemma nL_parden (i : K) : ((P.par i).map fun t => t.2.den).prod ≤ 2 ^ L := by
  have := list_prod_le_pow (P.par i) (fun t => t.2.den)
    (fun t => Fintype.card I + 1 + scalarBits t.2) fun t _ =>
    (den_le_of_bits t.2).trans (pow_le_pow_of (Nat.le_add_left _ _))
  exact this.trans (pow_le_pow_of (P.nL_parBits hL i))

omit [DecidableEq K] in
lemma nL_G : 1 ≤ L := by have := P.nL_two hL; omega

omit [DecidableEq K] in
lemma cden_cost (i : K) : (P.cden io js i).cost ≤
    L * (tabB io.items.length 2 L + 1) + (2 * L + 2) * opB (16 * L) := by
  have hJ : (js i).items.length ≤ L := (js i).unique.length_le_card.trans (P.nL_J hL i)
  have hpl := P.nL_par hL i
  have hG : opB L ≤ opB (16 * L) := opB_mono (by omega)
  have hLG : 2 ^ L ≤ 2 ^ (16 * L) := pow_le_pow_of (by omega)
  have c1 := cmapM_cost (fun j => ctableSetup io.items.length (fun _ => mbools) io (P.tab i j))
    (js i).items (c := tabB io.items.length 2 L) fun j _ =>
      ctableSetup_cost _ io (P.tab i j) (fun _ => mbools_length) (P.nL_tab hL i j)
  have hps : (cmapM (fun j => ctableSetup io.items.length (fun _ => mbools) io (P.tab i j))
      (js i).items).val = (js i).items.map fun j => ((P.tab i j).den, (P.tab i j).fraction.cap) := by
    simp [ctableSetup_val]
  have hT := P.nL_tabden hL i
  have hTl : (((js i).items.map fun j => ((P.tab i j).den, (P.tab i j).fraction.cap)).map
      fun p => (pure p.1 : Counted ℕ).val).prod = ∏ j, (P.tab i j).den := by
    simp only [List.map_map, Function.comp_def, pure_val]; exact Order.prod_eq _ _
  have c2 := cprodM_cost (fun p => (pure p.1 : Counted ℕ))
    ((js i).items.map fun j => ((P.tab i j).den, (P.tab i j).fraction.cap)) (c := 0) (G := L)
    (fun _ _ => by simp) (fun x hx => by
      obtain ⟨j, _, rfl⟩ := List.mem_map.mp hx; exact (P.tab i j).den_pos)
    (fun x hx => by
      obtain ⟨j, _, rfl⟩ := List.mem_map.mp hx
      exact le_trans (Finset.single_le_prod (f := fun j => (P.tab i j).den)
        (fun k _ => (P.tab i k).den_pos) (mem_univ j)) hT)
    (by rw [hTl]; exact hT)
  have hPd := P.nL_parden hL i
  have c3 := cprodM_cost (fun t : Finset I × ℚ => (pure t.2.den : Counted ℕ)) (P.par i) (c := 0)
    (G := L) (fun _ _ => by simp) (fun t _ => t.2.den_pos)
    (fun t ht => le_trans (List.single_le_prod (fun x hx => by
      obtain ⟨t', _, rfl⟩ := List.mem_map.mp hx; exact t'.2.den_pos) _
      (List.mem_map.mpr ⟨t, ht, rfl⟩)) hPd) (by simpa using hPd)
  have hthr := (den_le_of_bits (P.thr i)).trans (pow_le_pow_of (P.nL_thr hL i))
  have c4 : opCost ((∏ j, (P.tab i j).den : ℕ) : ℚ) ((P.thr i).den : ℚ) ≤ opB (16 * L) :=
    opCost_nat (hT.trans hLG) (hthr.trans hLG)
  have hD2 : (∏ j, (P.tab i j).den) * (P.thr i).den ≤ 2 ^ (16 * L) := by
    calc _ ≤ 2 ^ L * 2 ^ L := Nat.mul_le_mul hT hthr
      _ = 2 ^ (2 * L) := by rw [← pow_add]; ring_nf
      _ ≤ _ := pow_le_pow_of (by omega)
  have c5 : opCost (((∏ j, (P.tab i j).den) * (P.thr i).den : ℕ) : ℚ)
      ((((P.par i).map fun t => t.2.den).prod : ℕ) : ℚ) ≤ opB (16 * L) :=
    opCost_nat hD2 (hPd.trans hLG)
  simp only [cden, bind_cost, nmulc_cost, hps, cprodM_val, nmulc_val, pure_cost, add_zero]
  rw [hTl]
  simp only [pure_val] at c3 ⊢
  rw [List.length_map] at c2
  have m1 : (js i).items.length * (tabB io.items.length 2 L + 1) ≤ L * (tabB io.items.length 2 L + 1) :=
    Nat.mul_le_mul_right _ hJ
  have m2 : (js i).items.length * (0 + opB L) ≤ L * opB (16 * L) := by
    rw [zero_add]; exact Nat.mul_le_mul hJ hG
  have m3 : (P.par i).length * (0 + opB L) ≤ L * opB (16 * L) := by
    rw [zero_add]; exact Nat.mul_le_mul hpl hG
  have e6 : (2 * L + 2) * opB (16 * L) = L * opB (16 * L) + L * opB (16 * L) + opB (16 * L) +
    opB (16 * L) := by ring
  omega

omit hL in
lemma pow_mono_le {a b : ℕ} (h : a ≤ b) : (2:ℕ) ^ a ≤ 2 ^ b := pow_le_pow_of h

omit [DecidableEq K] in
/-- Shared bound for a conditional scaled summand. -/
lemma cond_scale_spec (i : K) (b : Bool) {t : Finset I × ℚ} (ht : t ∈ P.par i) :
    ((if b then cscale t.2 (P.den i) else pure 0 : Counted ℤ)).cost ≤ 2 * opB L ∧
    ((if b then cscale t.2 (P.den i) else pure 0 : Counted ℤ)).val.natAbs ≤ 2 ^ (2 * L) := by
  cases b
  · simp
  · exact ⟨cscale_cost (P.nL_parsb hL i ht) (P.nL_den hL i),
      by simpa using scale_le (P.nL_parsb hL i ht) (P.nL_den hL i)⟩

omit [DecidableEq K] in
lemma lenA_le (len : ℕ) (hl : len ≤ L) : (len + 1) * 2 ^ (2 * L) ≤ 2 ^ (16 * L) := by
  have h3 := succ_le_two_pow L (P.nL_two hL)
  calc _ ≤ 2 ^ L * 2 ^ (2 * L) := Nat.mul_le_mul_right _ (by omega)
    _ = 2 ^ (3 * L) := by rw [← pow_add]; ring_nf
    _ ≤ _ := pow_le_pow_of (by omega)

omit [DecidableEq K] in
lemma cconst_cost (i : K) : (P.cconst io i).cost ≤
    L * ((io.items.length + 1) + 2 * opB L + opB (16 * L)) + 6 * opB (16 * L) := by
  have hpl := P.nL_par hL i
  have hG : opB L ≤ opB (16 * L) := opB_mono (by omega)
  have hd := P.nL_den hL i
  let g : Finset I × ℚ → Counted ℤ := fun t => do
    let e ← cisEmpty io.items.length t.1
    if e then cscale t.2 (P.den i) else pure 0
  have hgc : ∀ t ∈ P.par i, (g t).cost ≤ (io.items.length + 1) + 2 * opB L := fun t ht => by
    have c := cscale_cost (P.nL_parsb hL i ht) (P.nL_den hL i)
    by_cases h : t.1 = ∅ <;> simp [g, h]; omega
  have hgv : ∀ t ∈ P.par i, (g t).val.natAbs ≤ 2 ^ (2 * L) := fun t ht => by
    have v := scale_le (P.nL_parsb hL i ht) (P.nL_den hL i)
    by_cases h : t.1 = ∅ <;> simp [g, h, v]
  have c1 := cisum_cost g (P.par i) hgc hgv (P.lenA_le hL _ hpl)
  have hs1 : ((P.par i).map fun t => (g t).val).sum.natAbs ≤ 2 ^ (16 * L) :=
    (isum_natAbs_le _ _ hgv).trans (le_trans (Nat.mul_le_mul_right _ (Nat.le_succ _))
      (P.lenA_le hL _ hpl))
  have h0 := scale_le (P.nL_thr hL i) hd
  have h0' : (scale (P.thr i) (P.den i)).natAbs ≤ 2 ^ (16 * L) := h0.trans (pow_le_pow_of (by omega))
  have c0 := cscale_cost (P.nL_thr hL i) hd
  have c2 : opCost ((scale (P.thr i) (P.den i) : ℤ) : ℚ) 0 ≤ opB (16 * L) :=
    opCost_fits (Fits.int h0') Fits.zero
  have c3 : opCost ((-scale (P.thr i) (P.den i) : ℤ) : ℚ)
      ((((P.par i).map fun t => (g t).val).sum : ℤ) : ℚ) ≤ opB (16 * L) :=
    opCost_fits (Fits.int (by rw [Int.natAbs_neg]; exact h0')) (Fits.int hs1)
  have h4 : (-scale (P.thr i) (P.den i) + ((P.par i).map fun t => (g t).val).sum).natAbs ≤
      2 ^ (17 * L) := by
    refine (Int.natAbs_add_le _ _).trans ?_
    rw [Int.natAbs_neg, show 17 * L = 16 * L + L by ring, pow_add]
    have : 2 ^ (16 * L) * 2 ≤ 2 ^ (16 * L) * 2 ^ L :=
      Nat.mul_le_mul_left _ (le_trans (by omega) (succ_le_two_pow L (P.nL_two hL)))
    omega
  have c4 : opCost (((-scale (P.thr i) (P.den i) + ((P.par i).map fun t => (g t).val).sum : ℤ)) : ℚ)
      (((if P.strict i then 1 else 0 : ℤ)) : ℚ) ≤ opB (17 * L) :=
    opCost_fits (Fits.int h4) (Fits.int (by split <;> simp [Nat.one_le_two_pow]))
  have hG17 : opB (17 * L) ≤ 2 * opB (16 * L) := by
    unfold opB; nlinarith
  simp only [cconst, cconstFrom, bind_cost, inegc_cost, iaddc_cost, isubc_cost, cisum_val, inegc_val,
    iaddc_val, cscale_val]
  change (cscale (P.thr i) (P.den i)).cost + ((cisum g (P.par i)).cost + _) ≤ _
  have m1 : (P.par i).length * ((io.items.length + 1) + 2 * opB L + opB (16 * L)) ≤
      L * ((io.items.length + 1) + 2 * opB L + opB (16 * L)) := Nat.mul_le_mul_right _ hpl
  have e : 2 * opB L = opB L + opB L := by ring
  calc _ ≤ 2 * opB L + ((P.par i).length * ((io.items.length + 1) + 2 * opB L + opB (16 * L)) +
        (opB (16 * L) + (opB (16 * L) + opB (17 * L)))) :=
      Nat.add_le_add c0 (Nat.add_le_add c1 (Nat.add_le_add c2 (Nat.add_le_add c3 c4)))
    _ ≤ _ := by omega

omit [DecidableEq K] in
lemma cmasks_cost : (P.cmasks io ko).cost ≤
    L * (1 + 4 * L) + L * (io.items.length + 1 + 2) + L * (L * (io.items.length + 1 + 1) + 2) := by
  have hk : ko.items.length ≤ L := ko.unique.length_le_card.trans (P.nL_card_K hL)
  have c1 := cflatMapM_cost P.projectedMasks ko.items (c := 1 + 4 * L) fun i _ => by
    simp only [projectedMasks, List.length_map]
    have := P.nL_par hL i
    omega
  have hall : (ko.items.flatMap fun i => (P.par i).map Prod.fst).length ≤ L := by
    rw [List.length_flatMap]
    simp only [List.length_map]
    rw [Order.sum_eq' ko (fun i => (P.par i).length)]
    exact P.nL_allpar hL
  have c2 := cfilterM_cost (cnonempty io.items.length)
    (ko.items.flatMap fun i => (P.par i).map Prod.fst) (c := io.items.length + 1)
    fun a _ => le_of_eq (cnonempty_cost _ _)
  have hne : ((ko.items.flatMap fun i => (P.par i).map Prod.fst).filter
      fun a => (cnonempty io.items.length a).val).length ≤ L :=
    (List.length_filter_le _ _).trans hall
  have c3 := cdedup_cost (cmaskEq io.items.length) (fun _ _ => rfl)
    ((ko.items.flatMap fun i => (P.par i).map Prod.fst).filter
      fun a => (cnonempty io.items.length a).val) (c := io.items.length + 1)
    fun a _ b _ => le_of_eq (cmaskEq_cost _ _ _)
  simp only [cmasks, bind_cost, cflatMapM_val, projectedMasks, cfilterM_val]
  have m1 : ko.items.length * (1 + 4 * L) ≤ L * (1 + 4 * L) := Nat.mul_le_mul_right _ hk
  have m2 : (ko.items.flatMap fun i => (P.par i).map Prod.fst).length * (io.items.length + 1 + 2) ≤
      L * (io.items.length + 1 + 2) := Nat.mul_le_mul_right _ hall
  have m3 : ((ko.items.flatMap fun i => (P.par i).map Prod.fst).filter
      fun a => (cnonempty io.items.length a).val).length *
      (((ko.items.flatMap fun i => (P.par i).map Prod.fst).filter
      fun a => (cnonempty io.items.length a).val).length * (io.items.length + 1 + 1) + 2) ≤
      L * (L * (io.items.length + 1 + 1) + 2) :=
    Nat.mul_le_mul hne (Nat.add_le_add_right (Nat.mul_le_mul_right _ hne) 2)
  omega

omit [DecidableEq K] in
lemma ccoef_cost (i : K) (a : P.Mk ko) : (P.ccoef io ko i a).cost ≤
    L + L * ((io.items.length + 1) + 2 * opB L + opB (16 * L)) := by
  have hpl := P.nL_par hL i
  let g : Finset I × ℚ → Counted ℤ := fun t => do
    let e ← cmaskEq io.items.length t.1 (P.mask ko a)
    if e then cscale t.2 (P.den i) else pure 0
  have hgc : ∀ t ∈ P.par i, (g t).cost ≤ (io.items.length + 1) + 2 * opB L := fun t ht => by
    have c := cscale_cost (P.nL_parsb hL i ht) (P.nL_den hL i)
    by_cases h : t.1 = P.mask ko a <;> simp [g, h]; omega
  have hgv : ∀ t ∈ P.par i, (g t).val.natAbs ≤ 2 ^ (2 * L) := fun t ht => by
    have v := scale_le (P.nL_parsb hL i ht) (P.nL_den hL i)
    by_cases h : t.1 = P.mask ko a <;> simp [g, h, v]
  have c1 := cisum_cost g (P.par i) hgc hgv (P.lenA_le hL _ hpl)
  have hm := P.nL_masks ko hL
  simp only [ccoef, ccoefFrom, bind_cost, tick_cost]
  change _ + (cisum g (P.par i)).cost ≤ _
  have m1 : (P.par i).length * ((io.items.length + 1) + 2 * opB L + opB (16 * L)) ≤
      L * ((io.items.length + 1) + 2 * opB L + opB (16 * L)) := Nat.mul_le_mul_right _ hpl
  omega

omit [DecidableEq K] in
lemma nL_bound_parts (i : K) :
    (P.constant i).natAbs + (∑ j, (P.tab i j).fraction.cap * (P.den i / (P.tab i j).den)) +
      (∑ a : P.Mk ko, (P.coef ko i a).natAbs) ≤ 2 ^ (5 * L) := P.nL_bound ko hL i

omit [DecidableEq K] in
lemma cwidth_cost (i : K) : (P.cwidth ko js i).cost ≤
    L * (3 * opB (16 * L)) + opB (16 * L) + L * (2 * opB (16 * L)) + 2 * opB (16 * L) +
      (5 * L + 1) * (3 * opB (16 * L)) := by
  have hJ : (js i).items.length ≤ L := (js i).unique.length_le_card.trans (P.nL_J hL i)
  have hm := P.nL_masks ko hL
  have hd := P.nL_den hL i
  have hb := P.nL_bound_parts ko hL i
  have hLG : 2 ^ L ≤ 2 ^ (16 * L) := pow_le_pow_of (by omega)
  have h5G : 2 ^ (5 * L) ≤ 2 ^ (16 * L) := pow_le_pow_of (by omega)
  have hS : ((js i).items.map fun j => (P.tab i j).fraction.cap * (P.den i / (P.tab i j).den)).sum =
      ∑ j, (P.tab i j).fraction.cap * (P.den i / (P.tab i j).den) := Order.sum_eq' _ _
  have hC : ((maskOrder (P.maskList ko).length).items.map fun a => (P.coef ko i a).natAbs).sum =
      ∑ a : P.Mk ko, (P.coef ko i a).natAbs := Order.sum_eq' _ _
  have c1 := csumN_cost (fun j => do
      let q ← ndivc (P.den i) (P.tab i j).den
      nmulc (P.tab i j).fraction.cap q) (js i).items (c := 2 * opB (16 * L)) (G := 16 * L)
    (fun j _ => by
      have e1 : opCost ((P.den i : ℕ) : ℚ) (((P.tab i j).den : ℕ) : ℚ) ≤ opB (16 * L) :=
        opCost_nat (hd.trans hLG) (((table_den_le _ (P.nL_tab hL i j))).trans hLG)
      have e2 : opCost (((P.tab i j).fraction.cap : ℕ) : ℚ) ((P.den i / (P.tab i j).den : ℕ) : ℚ) ≤
          opB (16 * L) :=
        opCost_nat ((table_cap_le _ (P.nL_tab hL i j)).trans hLG)
          ((Nat.div_le_self _ _).trans (hd.trans hLG))
      simp only [bind_cost, ndivc_cost, nmulc_cost, ndivc_val]; omega)
    (by simp only [bind_val, ndivc_val, nmulc_val]; rw [hS]; omega)
  have c2 := csumN_cost (fun a => nabsc (P.coef ko i a)) (maskOrder (P.maskList ko).length).items
    (c := opB (16 * L)) (G := 16 * L)
    (fun a _ => opCost_fits (Fits.int ((P.nL_coef ko hL i a).trans (pow_le_pow_of (by omega))))
      Fits.zero)
    (by simp only [nabsc_val]; rw [hC]; omega)
  have c3 : opCost ((P.constant i : ℤ) : ℚ) 0 ≤ opB (16 * L) :=
    opCost_fits (Fits.int ((P.nL_const hL i).trans (pow_le_pow_of (by omega)))) Fits.zero
  have hml : (maskOrder (P.maskList ko).length).items.length ≤ L := by
    simp only [maskOrder, List.length_finRange]; exact hm
  simp only [cwidth, cwidthFrom, tablePairs, sumN_map, bind_cost, nabsc_cost, naddc_cost, csumN_val, bind_val, ndivc_val,
    nmulc_val, nabsc_val, naddc_val]
  rw [hS, hC]
  set bd := (P.constant i).natAbs + (∑ j, (P.tab i j).fraction.cap * (P.den i / (P.tab i j).den)) +
      (∑ a : P.Mk ko, (P.coef ko i a).natAbs) with hbd
  have c4 : opCost (((P.constant i).natAbs : ℕ) : ℚ)
      ((∑ j, (P.tab i j).fraction.cap * (P.den i / (P.tab i j).den) : ℕ) : ℚ) ≤ opB (16 * L) :=
    opCost_nat (by omega) (by omega)
  have c5 : opCost (((P.constant i).natAbs + ∑ j, (P.tab i j).fraction.cap *
      (P.den i / (P.tab i j).den) : ℕ) : ℚ) ((∑ a : P.Mk ko, (P.coef ko i a).natAbs : ℕ) : ℚ) ≤
      opB (16 * L) := opCost_nat (by omega) (by omega)
  have c6 := clog2_cost bd bd (G := 16 * L) (by omega)
  have hlog : Nat.log 2 bd ≤ 5 * L :=
    (Nat.log_mono_right hb).trans_eq (Nat.log_pow (by decide) _)
  have c6' : (clog2 bd bd).cost ≤ (5 * L + 1) * (3 * opB (16 * L)) :=
    c6.trans (Nat.mul_le_mul_right _ (by omega))
  have m1 : (js i).items.length * (2 * opB (16 * L) + opB (16 * L)) ≤ L * (3 * opB (16 * L)) :=
    Nat.mul_le_mul hJ (by omega)
  have m2 : (maskOrder (P.maskList ko).length).items.length * (opB (16 * L) + opB (16 * L)) ≤
      L * (2 * opB (16 * L)) := Nat.mul_le_mul hml (by omega)
  omega

omit [DecidableEq K] in
lemma cexTest_cost (a : P.Mk ko) (i : K) : (P.cexTest ko q a i).cost ≤
    2 * ((5 * L + 1) * opB (16 * L)) + 5 * opB (16 * L) + (26 * L + 10) := by
  have hw := P.nL_width ko hL i
  have hG1 := P.nL_G hL
  set w := P.width ko i with hwdef
  have hm : min q (w + 1) ≤ w + 1 := min_le_right _ _
  have p1 := cpow2_cost (w + 1)
  have p2 := cpow2_cost (min q (w + 1))
  have p1' : (w + 1) * opB (w + 1) ≤ (5 * L + 1) * opB (16 * L) :=
    Nat.mul_le_mul (by omega) (opB_mono (by omega))
  have p2' : min q (w + 1) * opB (min q (w + 1)) ≤ (5 * L + 1) * opB (16 * L) :=
    Nat.mul_le_mul (by omega) (opB_mono (by omega))
  have hq := P.nL_q hL
  have c1 : opCost ((q : ℕ) : ℚ) ((w + 1 : ℕ) : ℚ) ≤ opB (16 * L) :=
    opCost_nat (hq.trans (pow_le_pow_of (by omega)))
      ((le_two_pow_self _).trans (pow_le_pow_of (by omega)))
  have fc : Fits (P.coef ko i a : ℚ) (3 * L) := Fits.int (P.nL_coef ko hL i a)
  have fh : Fits ((2 ^ (w + 1) : ℕ) : ℚ) (w + 1) := Fits.nat le_rfl
  have ft : Fits ((2 ^ min q (w + 1) : ℕ) : ℚ) (w + 1) := Fits.nat (pow_le_pow_of hm)
  have fa := Fits.two.mul fc
  have fd := Fits.two.mul fh
  have fu := fa.div fd
  have fz := ft.mul fu
  have c2 := opCost_le' Fits.two fc (G := 16 * L) (by omega) (by omega)
  have c3 := opCost_le' Fits.two fh (G := 16 * L) (by omega) (by omega)
  have c4 := opCost_le' fa fd (G := 16 * L) (by omega) (by omega)
  have c5 := opCost_le' ft fu (G := 16 * L) (by omega) (by omega)
  have c6 := fz.bits
  simp only [cexTest, cexTestFrom, bind_cost, tick_cost, pure_cost, nminc_cost, cmul_cost, cdiv_cost,
    cpow2_val, nminc_val, cmul_val, cdiv_val]
  rw [← hwdef]
  have eB : opB (16 * L) = (4 * (16 * L) + 5) ^ 2 := rfl
  omega

omit [DecidableEq K] in
lemma cexempt_cost (a : P.Mk ko) : (P.cexempt ko q a).cost ≤
    L * (2 * ((5 * L + 1) * opB (16 * L)) + 5 * opB (16 * L) + (26 * L + 10) + 1) + L := by
  have hk : ko.items.length ≤ L := ko.unique.length_le_card.trans (P.nL_card_K hL)
  have c1 := cmapM_cost (P.cexTest ko q a) ko.items fun i _ => P.cexTest_cost ko hL a i
  simp only [cexempt, cexemptFrom, show P.cexTestFrom ko (P.width ko) (P.coef ko) = P.cexTest ko from rfl, bind_cost, tick_cost, pure_cost, cmapM_val, List.length_map]
  have := Nat.mul_le_mul_right (2 * ((5 * L + 1) * opB (16 * L)) + 5 * opB (16 * L) +
    (26 * L + 10) + 1) hk
  omega

/-- Bound for the whole normalization twin. -/
abbrev prepB (n L : ℕ) : ℕ :=
  L * ((L * (tabB n 2 L + 1) + (2 * L + 2) * opB (16 * L)) + 1) +
  L * ((L * ((n + 1) + 2 * opB L + opB (16 * L)) + 6 * opB (16 * L)) + 1) +
  (L * (1 + 4 * L) + L * (n + 1 + 2) + L * (L * (n + 1 + 1) + 2) + (L + L)) +
  L * (L * ((L + L * ((n + 1) + 2 * opB L + opB (16 * L))) + 1) + 1) +
  L * ((L * (3 * opB (16 * L)) + opB (16 * L) + L * (2 * opB (16 * L)) + 2 * opB (16 * L) +
      (5 * L + 1) * (3 * opB (16 * L))) + 1) +
  L * ((L * (2 * ((5 * L + 1) * opB (16 * L)) + 5 * opB (16 * L) + (26 * L + 10) + 1) + L) + 1)

theorem cprep_cost : (P.cprep io ko js q).cost ≤ prepB io.items.length L := by
  have hk : ko.items.length ≤ L := ko.unique.length_le_card.trans (P.nL_card_K hL)
  have hml : (maskOrder (P.maskList ko).length).items.length ≤ L := by
    simp only [maskOrder, List.length_finRange]; exact P.nL_masks ko hL
  let mo := maskOrder (P.maskList ko).length
  have c1 := Families.cfillD_cost (Q := fun _ => ℕ × List (ℕ × ℕ)) (P.cden io js) (fun _ => (1, [])) ko.items
    (P.cden_cost io js hL)
  have c2 := Families.cfillD_cost (Q := fun _ => ℤ) (P.cconst io) (fun _ => 0) ko.items
    (P.cconst_cost io hL)
  have c3 : (P.indexedMasks io ko).cost ≤ L * (1 + 4 * L) + L * (io.items.length + 1 + 2) +
      L * (L * (io.items.length + 1 + 1) + 2) + (L + L) := by
    simp only [indexedMasks, cmasks_val]
    have hlen := P.nL_masks ko hL
    exact Nat.add_le_add (P.cmasks_cost io ko hL) (Nat.add_le_add hlen hlen)
  have c4 := Families.cfillD_cost (Q := fun _ => P.Mk ko → ℤ) (fun i =>
    Families.cfillD (Q := fun _ => ℤ) (P.ccoef io ko i) (fun _ => 0) mo.items)
    (fun _ _ => 0) ko.items fun i => (Families.cfillD_cost _ _ _ (P.ccoef_cost io ko hL i)).trans
      (Nat.mul_le_mul_right _ hml)
  have c5 := Families.cfillD_cost (Q := fun _ => ℕ) (P.cwidth ko js) (fun _ => 0) ko.items
    (P.cwidth_cost ko js hL)
  have c6 := Families.cfillD_cost (Q := fun _ => Bool) (P.cexempt ko q) (fun _ => false) mo.items
    (P.cexempt_cost ko hL)
  simp only [cprep, bind_cost, pure_cost, Families.cfillD_val, cden_val, indexedMasks_val, keysOf_val,
    show P.cconstFrom io P.den = P.cconst io from rfl, cconst_val, show P.ccoefFrom io ko (P.maskList ko).length P.den (P.mask ko) = P.ccoef io ko from rfl, ccoef_val, show P.cwidthFrom ko (P.tablePairs js) (maskOrder (P.maskList ko).length) P.den P.constant (P.coef ko) = P.cwidth ko js from rfl, cwidth_val, show P.cexemptFrom ko (P.width ko) (P.coef ko) = P.cexempt ko from rfl]
  dsimp only [mo] at c4 c6
  refine le_trans ?_ (le_of_eq (by unfold prepB; rfl))
  have m1 := Nat.mul_le_mul_right ((L * (tabB io.items.length 2 L + 1) + (2 * L + 2) * opB (16 * L)) + 1) hk
  have m2 := Nat.mul_le_mul_right ((L * ((io.items.length + 1) + 2 * opB L + opB (16 * L)) +
    6 * opB (16 * L)) + 1) hk
  have m4 := Nat.mul_le_mul_right (L * ((L + L * ((io.items.length + 1) + 2 * opB L +
    opB (16 * L))) + 1) + 1) hk
  have m5 := Nat.mul_le_mul_right ((L * (3 * opB (16 * L)) + opB (16 * L) + L * (2 * opB (16 * L)) +
    2 * opB (16 * L) + (5 * L + 1) * (3 * opB (16 * L))) + 1) hk
  have m6 := Nat.mul_le_mul_right ((L * (2 * ((5 * L + 1) * opB (16 * L)) + 5 * opB (16 * L) +
    (26 * L + 10) + 1) + L) + 1) hml
  omega

end costs

end MixedInput
end ThresholdCounting.Mixed
