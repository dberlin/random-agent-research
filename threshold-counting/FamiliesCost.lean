module

public import FamiliesClock
public import ClockSupport

@[expose] public section

/-! Theorem 5, running time. `clist` is the instrumented twin of `list` in
the cost model of `ClockModel.lean`. The estimator of conditional laws and
the evaluation of the answers on a word are instrumented parameters
(`cest`, `cout`) with charge bounds `c` and `q`; everything else is charged
operation by operation. `clist_val` identifies the output with `list`, and
`clist_cost` bounds the charge by `calls * c + arithmetic`, where
`calls = H (1 + 2 m v a)` is the number of estimator calls and `arithmetic`
is an explicit polynomial in the stated sizes. -/


namespace ThresholdCounting.Families
open Counted Finset ProductPanel

lemma order_sum {P : Type} [Fintype P] [DecidableEq P] (o : Order P) (g : P → ℚ) :
    (o.items.map g).sum = ∑ p, g p := by
  rw [← List.sum_toFinset _ o.unique, o.complete]

lemma order_prod {P : Type} [Fintype P] [DecidableEq P] (o : Order P) (g : P → ℚ) :
    (o.items.map g).prod = ∏ p, g p := by
  rw [← List.prod_toFinset _ o.unique, o.complete]

section Rows
variable {Ω : Type}

/-- `w a / (1 + η μ a)`. -/
def cinterRow (η : ℚ) (μ W : Ω → ℚ) (a : Ω) : Counted ℚ := do
  let p ← cmul η (μ a)
  let q ← cadd 1 p
  cdiv (W a) q

/-- `Z u a / (1 + u a)`. -/
def cshareRow (Z : ℚ) (u : Ω → ℚ) (a : Ω) : Counted ℚ := do
  let n ← cmul Z (u a)
  let q ← cadd 1 (u a)
  cdiv n q

/-- `u a (1 + η 1{y = a})`, with a branch step; `readCharge` pays the full key comparison. -/
def cadvRow [DecidableEq Ω] (η : ℚ) (u : Ω → ℚ) (y a : Ω) : Counted ℚ := do
  tick 1
  let e ← cmul η (if y = a then 1 else 0)
  let t ← cadd 1 e
  cmul (u a) t

variable {η : ℚ} {μ W u : Ω → ℚ} {sη e g G : ℕ}

lemma cinterRow_fits (hη : Fits η sη) (hμ : ∀ a, Fits (μ a) e) (hW : ∀ a, Fits (W a) g)
    (a : Ω) : Fits (cinterRow η μ W a).val (g + sη + e + 1) :=
  ((hW a).div (Fits.one.add (hη.mul (hμ a)))).mono (by omega)

lemma cinterRow_cost (hη : Fits η sη) (hμ : ∀ a, Fits (μ a) e) (hW : ∀ a, Fits (W a) g)
    (hG : g + sη + e + 1 ≤ G) (a : Ω) : (cinterRow η μ W a).cost ≤ 3 * opB G := by
  have h1 := opCost_fit hη (hμ a) (by omega : sη ≤ G) (by omega : e ≤ G)
  have h2 := opCost_fit Fits.one (hη.mul (hμ a)) (Nat.zero_le G) (by omega : sη + e ≤ G)
  have h3 := opCost_fit (hW a) (Fits.one.add (hη.mul (hμ a))) (by omega : g ≤ G)
    (by omega : 0 + (sη + e) + 1 ≤ G)
  simp only [cinterRow, bind_cost, cmul_cost, cadd_cost, cdiv_cost, cmul_val, cadd_val]
  omega

lemma cshareRow_fits {Z : ℚ} {z : ℕ} (hZ : Fits Z z) (hu : ∀ a, Fits (u a) g) (a : Ω) :
    Fits (cshareRow Z u a).val (z + 2 * g + 1) :=
  ((hZ.mul (hu a)).div (Fits.one.add (hu a))).mono (by omega)

lemma cshareRow_cost {Z : ℚ} {z : ℕ} (hZ : Fits Z z) (hu : ∀ a, Fits (u a) g)
    (hG : z + 2 * g + 1 ≤ G) (a : Ω) : (cshareRow Z u a).cost ≤ 3 * opB G := by
  have h1 := opCost_fit hZ (hu a) (by omega : z ≤ G) (by omega : g ≤ G)
  have h2 := opCost_fit Fits.one (hu a) (Nat.zero_le G) (by omega : g ≤ G)
  have h3 := opCost_fit (hZ.mul (hu a)) (Fits.one.add (hu a)) (by omega : z + g ≤ G)
    (by omega : 0 + g + 1 ≤ G)
  simp only [cshareRow, bind_cost, cmul_cost, cadd_cost, cdiv_cost, cmul_val, cadd_val]
  omega

lemma indicator_fits [DecidableEq Ω] (y a : Ω) : Fits (if y = a then (1 : ℚ) else 0) 0 := by
  split
  · exact Fits.one
  · exact Fits.zero

lemma cadvRow_fits [DecidableEq Ω] (hη : Fits η sη) (hu : ∀ a, Fits (u a) g) (y a : Ω) :
    Fits (cadvRow η u y a).val (g + sη + 1) :=
  ((hu a).mul (Fits.one.add (hη.mul (indicator_fits y a)))).mono (by omega)

lemma cadvRow_cost [DecidableEq Ω] (hη : Fits η sη) (hu : ∀ a, Fits (u a) g)
    (hG : g + sη + 1 ≤ G) (y a : Ω) : (cadvRow η u y a).cost ≤ 3 * opB G + 1 := by
  have h1 := opCost_fit hη (indicator_fits y a) (by omega : sη ≤ G) (Nat.zero_le G)
  have h2 := opCost_fit Fits.one (hη.mul (indicator_fits y a)) (Nat.zero_le G)
    (by omega : sη + 0 ≤ G)
  have h3 := opCost_fit (hu a) (Fits.one.add (hη.mul (indicator_fits y a))) (by omega : g ≤ G)
    (by omega : 0 + (sη + 0) + 1 ≤ G)
  simp only [cadvRow, bind_cost, tick_cost, cmul_cost, cadd_cost, cmul_val, cadd_val]
  omega

end Rows

variable {I : Type} {A : I → Type} [DecidableEq I] [∀ i, DecidableEq (A i)]
    {F : Type} [Fintype F] [DecidableEq F] {Ω : F → Type} [∀ i, Fintype (Ω i)]
    [∀ i, DecidableEq (Ω i)]

section Program
variable (fo : Order F) (po : ∀ i, Order (Ω i))

/-- Twin of `inter`. -/
def cinter (η : ℚ) (μ W : Weights Ω) : Counted (Weights Ω) :=
  cfillD (Q := fun i => Ω i → ℚ)
    (fun i => cfillD (Q := fun _ => ℚ) (cinterRow η (μ i) (W i)) (fun _ => 0) (po i).items)
    (fun _ _ => 0) fo.items

/-- All shares, from one product per family. -/
def cshares (u : Weights Ω) : Counted (Weights Ω) :=
  cfillD (Q := fun i => Ω i → ℚ)
    (fun i => do
      let Z ← ctotal (u i) (po i).items
      cfillD (Q := fun _ => ℚ) (cshareRow Z (u i)) (fun _ => 0) (po i).items)
    (fun _ _ => 0) fo.items

/-- Twin of `score`: one estimator call per family, then the dot product. -/
def cscore (cest : Finset I → Word A → ∀ i, Counted (Ω i → ℚ)) (sh : Weights Ω)
    (s : Finset I) (x : Word A) : Counted ℚ :=
  csum (fun i => do
    let ν ← cest s x i
    csum (fun a => cmul (sh i a) (ν a)) (po i).items) fo.items

/-- Evaluate the answers on the word and update the weights. -/
def cadvance (cout : ∀ i, Word A → Counted (Ω i)) (η : ℚ) (u : Weights Ω) (x : Word A) :
    Counted (Weights Ω) :=
  cfillD (Q := fun i => Ω i → ℚ)
    (fun i => do
      let y ← cout i x
      cfillD (Q := fun _ => ℚ) (cadvRow η (u i) y) (fun _ => 0) (po i).items)
    (fun _ _ => 0) fo.items

/-- The initial weights. -/
def cones : Counted (Weights Ω) :=
  cfillD (Q := fun i => Ω i → ℚ)
    (fun i => cfillD (Q := fun _ => ℚ) (fun _ => pure 1) (fun _ => 0) (po i).items)
    (fun _ _ => 0) fo.items

variable (w : ∀ i, A i → ℚ) (letters : ∀ i, Roster (A i)) (io : Order I)
    (cest : Finset I → Word A → ∀ i, Counted (Ω i → ℚ)) (cout : ∀ i, Word A → Counted (Ω i))
    (η : ℚ)

/-- One round: the word and the new weights. -/
def cround (μ W : Weights Ω) : Counted (Word A × Weights Ω) := do
  let u ← cinter fo po η μ W
  let sh ← cshares fo po u
  let x ← csearch w letters (cscore fo po cest sh) io.items
  let W' ← cadvance fo po cout η u x
  pure (x, W')

/-- `t` rounds: the words, latest first, and the weights. -/
def crun (μ : Weights Ω) : ℕ → Counted (List (Word A) × Weights Ω)
  | 0 => do
    let W ← cones fo po
    pure ([], W)
  | t + 1 => do
    let r ← crun μ t
    let s ← cround fo po w letters io cest cout η μ r.2
    tick 1
    pure (s.1 :: r.1, s.2)

/-- The estimated unconditional laws: one estimator call per family. -/
def croot : Counted (Weights Ω) :=
  cfillD (Q := fun i => Ω i → ℚ) (fun i => cest ∅ (fun i => (letters i).head) i)
    (fun _ _ => 0) fo.items

/-- One complete pass through a family row, including the outer and
inner successive-update lookups. A key is a listed symbol or a Boolean
pattern. For k bits the n = 2^k patterns satisfy k ≤ n, so the inner
lookup pays n full comparisons of two indexed patterns, not one bit test. -/
abbrev rowReads (H n : ℕ) := (n + 1) * (H + 1 + (n + 1) * (n * (2*n + 3) + 1))

/-- Pay for the initial bank, then for the two inputs of `inter`, the
product, both share inputs and the update with its equality test. Each
candidate contributes at most two scores, each reading two pattern tables.
The coordinate term covers the law, roster and prefix lookups. -/
abbrev listReads (rows v candidates m : ℕ) :=
  rows + m * ((8 + 4*candidates) * rows + (v + candidates) * (4*v + candidates + 4))

def readCharge (m : ℕ) :=
  listReads (fo.items.map fun i => rowReads fo.items.length (po i).items.length).sum
    io.items.length (io.items.map fun i => (letters i).tail.length + 1).sum m

omit [Fintype F] [DecidableEq F] [(i : F) → Fintype (Ω i)] [∀ i, DecidableEq (Ω i)]
    [DecidableEq I] [(i : I) → DecidableEq (A i)] in
lemma readCharge_le {N al : ℕ} (hN : ∀ i, (po i).items.length ≤ N)
    (hl : ∀ i, (letters i).tail.length + 1 ≤ al) (m : ℕ) :
    readCharge fo po letters io m ≤ listReads (fo.items.length * rowReads fo.items.length N)
      io.items.length (io.items.length * al) m := by
  have hrow : (fo.items.map fun i => rowReads fo.items.length (po i).items.length).sum ≤
      fo.items.length * rowReads fo.items.length N := by
    refine List.sum_map_le_mul _ _ fun i _ => ?_
    have := hN i
    unfold rowReads
    gcongr
  have hletters := List.sum_map_le_mul io.items (fun i => (letters i).tail.length + 1)
    (fun i _ => hl i)
  unfold readCharge listReads
  gcongr

/-- Twin of `list`: the `m` words, latest first. -/
def clist (m : ℕ) : Counted (List (Word A)) := do
  tick (readCharge fo po letters io m)
  let μ ← croot fo letters cest
  let r ← crun fo po w letters io cest cout η μ m
  pure r.1

end Program

section Values
variable (fo : Order F) (po : ∀ i, Order (Ω i))

omit [Fintype F] [(i : F) → Fintype (Ω i)] in
lemma cinter_val (η : ℚ) (μ W : Weights Ω) : (cinter fo po η μ W).val = inter η μ W := by
  rw [cinter, cfillD_val]
  funext i
  rw [cfillD_val]
  rfl

omit [Fintype F] in
lemma cshares_val (u : Weights Ω) : (cshares fo po u).val = fun i a => share (u i) a := by
  rw [cshares, cfillD_val]
  funext i
  simp only [bind_val]
  rw [cfillD_val]
  funext a
  simp only [cshareRow, bind_val, cmul_val, cadd_val, cdiv_val, ctotal_val, order_prod, share,
    total]

omit [DecidableEq I] [(i : I) → DecidableEq (A i)] in
lemma cscore_val (cest : Finset I → Word A → ∀ i, Counted (Ω i → ℚ)) (sh : Weights Ω)
    (s : Finset I) (x : Word A) :
    (cscore fo po cest sh s x).val = ∑ i, ∑ a, sh i a * (cest s x i).val a := by
  rw [cscore, csum_val, order_sum]
  refine sum_congr rfl fun i _ => ?_
  simp only [bind_val]
  rw [csum_val, order_sum]
  rfl

omit [DecidableEq I] [(i : I) → DecidableEq (A i)] [Fintype F] [(i : F) → Fintype (Ω i)] in
lemma cadvance_val (cout : ∀ i, Word A → Counted (Ω i)) (η : ℚ) (u : Weights Ω) (x : Word A) :
    (cadvance fo po cout η u x).val = fun i => reweigh η (u i) (cout i x).val := by
  rw [cadvance, cfillD_val]
  funext i
  simp only [bind_val]
  rw [cfillD_val]
  rfl

omit [Fintype F] [(i : F) → Fintype (Ω i)] in
lemma cones_val : (cones fo po).val = fun (i : F) (_ : Ω i) => (1 : ℚ) := by
  rw [cones, cfillD_val]
  funext i
  rw [cfillD_val]
  rfl

variable (w : ∀ i, A i → ℚ) (letters : ∀ i, Roster (A i)) (io : Order I)
    {cest : Finset I → Word A → ∀ i, Counted (Ω i → ℚ)} {cout : ∀ i, Word A → Counted (Ω i)}
    {est : Estimator I A Ω} {out : ∀ i, Word A → Ω i}
    (hest : ∀ s x i, (cest s x i).val = est s x i) (hout : ∀ i x, (cout i x).val = out i x)
    (η : ℚ)

omit [DecidableEq I] [(i : I) → DecidableEq (A i)] [Fintype F] [(i : F) → Fintype (Ω i)] [(i : F) → DecidableEq (Ω i)] in
include hest in
lemma croot_val : (croot fo letters cest).val = rootLaw letters est := by
  rw [croot, cfillD_val]
  funext i
  exact hest _ _ i

omit [(i : I) → DecidableEq (A i)] in
include hest hout in
lemma cround_val (W : Weights Ω) :
    (cround fo po w letters io cest cout η (rootLaw letters est) W).val =
      (chooseWord w letters io est η W,
        advance η (rootLaw letters est) W fun i => out i (chooseWord w letters io est η W)) := by
  have sc : (fun s x => (cscore fo po cest
      (cshares fo po (cinter fo po η (rootLaw letters est) W).val).val s x).val) =
      score est (inter η (rootLaw letters est) W) := by
    funext s x
    rw [cscore_val, cshares_val, cinter_val]
    simp only [hest]
    rfl
  have word : (csearch w letters (cscore fo po cest
      (cshares fo po (cinter fo po η (rootLaw letters est) W).val).val) io.items).val =
      chooseWord w letters io est η W := by
    rw [csearch_val, sc]
    rfl
  simp only [cround, bind_val, pure_val]
  rw [word, cadvance_val, cinter_val]
  simp only [hout]
  rfl

omit [(i : I) → DecidableEq (A i)] in
include hest hout in
lemma crun_val (t : ℕ) :
    (crun fo po w letters io cest cout η (rootLaw letters est) t).val =
      (((List.range t).map (word w letters io out est η)).reverse,
        state w letters io out est η t) := by
  induction t with
  | zero =>
    simp only [crun, bind_val, pure_val, cones_val]
    rfl
  | succ t ih =>
    simp only [crun, bind_val, pure_val, ih, cround_val fo po w letters io hest hout]
    rw [List.range_succ, List.map_append, List.reverse_append]
    rfl

omit [(i : I) → DecidableEq (A i)] in
include hest hout in
/-- The instrumented program computes the list of Theorem 5. -/
theorem clist_val (m : ℕ) :
    (clist fo po w letters io cest cout η m).val =
      ((List.range m).map (word w letters io out est η)).reverse := by
  simp only [clist, bind_val, pure_val, croot_val fo letters hest,
    crun_val fo po w letters io hest hout]

end Values

/-! ### Sizes and charges -/

/-- Bits of an intermediate weight, from the bits `g` of a stored weight. -/
abbrev gU (g sη e : ℕ) : ℕ := g + sη + e + 1

/-- Bits of a share. -/
abbrev gS (g sη e N : ℕ) : ℕ := (gU g sη e + 1) * N + 2 * gU g sη e + 1

/-- Bits of one family's contribution to a score. -/
abbrev gI (g sη e N : ℕ) : ℕ := (gS g sη e N + e + 1) * N

/-- Bits bounding every operand of a round: `g` for the stored weights, `sη`
for `η`, `e` for the estimator outputs, `sw` for the input probabilities, at
most `N` patterns per family and `H` families. -/
abbrev gG (g sη e N H sw : ℕ) : ℕ :=
  gS g sη e N + gI g sη e N + (gI g sη e N + 1) * H + sw

/-- Charge of one round apart from its `2 v a H` estimator calls, each charged
`c`; `Q` is the charge of one arithmetic operation and `q` that of evaluating
one family's answers on a word. -/
abbrev roundB (H N v al c q Q : ℕ) : ℕ :=
  H * (N * (3 * Q + 1) + 1) + H * (N * (2 * Q) + N * (3 * Q + 1) + 1) +
    v * (al * (Q + 1) + al * (2 * (H * (c + N * (Q + Q) + Q)) + Q + 1) + 1) +
    H * (q + N * (3 * Q + 1 + 1) + 1)

section Costs
variable (fo : Order F) (po : ∀ i, Order (Ω i))
    {η : ℚ} {μ W u sh : Weights Ω} {sη e g G N c q al sw : ℕ}

lemma total_fits {Ω : Type} [Fintype Ω] [DecidableEq Ω] (o : Order Ω) {u : Ω → ℚ} {s N : ℕ}
    (hu : ∀ a, Fits (u a) s) (hN : o.items.length ≤ N) : Fits (total u) ((s + 1) * N) := by
  have h := ctotal_fits u o.items hu
  rw [ctotal_val, order_prod] at h
  exact h.mono (Nat.mul_le_mul_left _ hN)

omit [Fintype F] [(i : F) → Fintype (Ω i)] in
lemma cinter_fits (hη : Fits η sη) (hμ : ∀ i a, Fits (μ i a) e) (hW : ∀ i a, Fits (W i a) g)
    (i : F) (a : Ω i) : Fits ((cinter fo po η μ W).val i a) (gU g sη e) := by
  rw [cinter_val]
  exact cinterRow_fits hη (hμ i) (hW i) a

omit [Fintype F] [(i : F) → Fintype (Ω i)] in
lemma cinter_cost (hη : Fits η sη) (hμ : ∀ i a, Fits (μ i a) e) (hW : ∀ i a, Fits (W i a) g)
    (hN : ∀ i, (po i).items.length ≤ N) (hG : gU g sη e ≤ G) :
    (cinter fo po η μ W).cost ≤ fo.items.length * (N * (3 * opB G + 1) + 1) :=
  cfillD_cost _ _ _ fun i =>
    (cfillD_cost _ _ _ fun a => cinterRow_cost hη (hμ i) (hW i) hG a).trans
      (Nat.mul_le_mul_right _ (hN i))

omit [Fintype F] in
lemma cshares_fits (hu : ∀ i a, Fits (u i a) g) (hN : ∀ i, (po i).items.length ≤ N)
    (i : F) (a : Ω i) : Fits ((cshares fo po u).val i a) ((g + 1) * N + 2 * g + 1) := by
  rw [cshares_val]
  exact (((total_fits (po i) (hu i) (hN i)).mul (hu i a)).div (Fits.one.add (hu i a))).mono
    (by omega)

omit [Fintype F] [(i : F) → Fintype (Ω i)] in
lemma cshares_cost (hu : ∀ i a, Fits (u i a) g) (hN : ∀ i, (po i).items.length ≤ N)
    (hG : (g + 1) * N + 2 * g + 1 ≤ G) :
    (cshares fo po u).cost ≤
      fo.items.length * (N * (2 * opB G) + N * (3 * opB G + 1) + 1) := by
  refine cfillD_cost _ _ _ fun i => ?_
  have len : (g + 1) * (po i).items.length ≤ (g + 1) * N := Nat.mul_le_mul_left _ (hN i)
  have h1 := (ctotal_cost (u i) (po i).items (hu i) (by omega : _ ≤ G)).trans
    (Nat.mul_le_mul_right _ (hN i))
  have h2 := (cfillD_cost (Q := fun _ => ℚ)
    (cshareRow (ctotal (u i) (po i).items).val (u i)) (fun _ => 0) (po i).items
    fun a => cshareRow_cost (ctotal_fits (u i) (po i).items (hu i)) (hu i)
      (by omega : _ ≤ G) a).trans (Nat.mul_le_mul_right _ (hN i))
  simp only [bind_cost]
  omega

variable {cest : Finset I → Word A → ∀ i, Counted (Ω i → ℚ)}
    {cout : ∀ i, Word A → Counted (Ω i)}

omit [DecidableEq I] [(i : I) → DecidableEq (A i)] [Fintype F] [DecidableEq F] [(i : F) → Fintype (Ω i)] [(i : F) → DecidableEq (Ω i)] in
lemma cscore_fits (hsh : ∀ i a, Fits (sh i a) g)
    (hν : ∀ s x i a, Fits ((cest s x i).val a) e) (hN : ∀ i, (po i).items.length ≤ N)
    (s : Finset I) (x : Word A) :
    Fits (cscore fo po cest sh s x).val (((g + e + 1) * N + 1) * fo.items.length) :=
  csum_fits _ _ fun i _ =>
    csum_fits' _ _ (hN i) fun a _ => (hsh i a).mul (hν s x i a)

omit [DecidableEq I] [(i : I) → DecidableEq (A i)] [Fintype F] [DecidableEq F] [(i : F) → Fintype (Ω i)] [(i : F) → DecidableEq (Ω i)] in
lemma cscore_cost (hsh : ∀ i a, Fits (sh i a) g)
    (hν : ∀ s x i a, Fits ((cest s x i).val a) e) (hc : ∀ s x i, (cest s x i).cost ≤ c)
    (hN : ∀ i, (po i).items.length ≤ N) (hg : g ≤ G) (he : e ≤ G)
    (hG : (g + e + 1) * N + ((g + e + 1) * N + 1) * fo.items.length ≤ G)
    (s : Finset I) (x : Word A) :
    (cscore fo po cest sh s x).cost ≤
      fo.items.length * (c + N * (opB G + opB G) + opB G) := by
  refine csum_costG _ _ (c := c + N * (opB G + opB G)) (s := (g + e + 1) * N)
    (fun i _ => ?_) (fun i _ => csum_fits' _ _ (hN i) fun a _ => (hsh i a).mul (hν s x i a))
    (by omega)
  have len : (g + e + 1) * (po i).items.length ≤ (g + e + 1) * N :=
    Nat.mul_le_mul_left _ (hN i)
  have h := (csum_costG (fun a => cmul (sh i a) ((cest s x i).val a)) (po i).items
    (c := opB G) (s := g + e) (G := G)
    (fun a _ => opCost_fit (hsh i a) (hν s x i a) hg he)
    (fun a _ => (hsh i a).mul (hν s x i a)) (by omega)).trans (Nat.mul_le_mul_right _ (hN i))
  have hc' := hc s x i
  simp only [bind_cost]
  omega

omit [DecidableEq I] [(i : I) → DecidableEq (A i)] [Fintype F] [(i : F) → Fintype (Ω i)] in
lemma cadvance_fits (hη : Fits η sη) (hu : ∀ i a, Fits (u i a) g) (x : Word A) (i : F)
    (a : Ω i) : Fits ((cadvance fo po cout η u x).val i a) (g + sη + 1) := by
  rw [cadvance_val]
  exact cadvRow_fits hη (hu i) _ a

omit [DecidableEq I] [(i : I) → DecidableEq (A i)] [Fintype F] [(i : F) → Fintype (Ω i)] in
lemma cadvance_cost (hη : Fits η sη) (hu : ∀ i a, Fits (u i a) g)
    (hq : ∀ i x, (cout i x).cost ≤ q) (hN : ∀ i, (po i).items.length ≤ N)
    (hG : g + sη + 1 ≤ G) (x : Word A) :
    (cadvance fo po cout η u x).cost ≤
      fo.items.length * (q + N * (3 * opB G + 1 + 1) + 1) := by
  refine cfillD_cost _ _ _ fun i => ?_
  have h := (cfillD_cost (Q := fun _ => ℚ) (cadvRow η (u i) (cout i x).val) (fun _ => 0)
    (po i).items fun a => cadvRow_cost hη (hu i) hG _ a).trans (Nat.mul_le_mul_right _ (hN i))
  have hq' := hq i x
  simp only [bind_cost]
  omega

omit [Fintype F] [(i : F) → Fintype (Ω i)] in
lemma cones_cost (hN : ∀ i, (po i).items.length ≤ N) :
    (cones fo po).cost ≤ fo.items.length * (N * (0 + 1) + 1) :=
  cfillD_cost _ _ _ fun i =>
    (cfillD_cost (Q := fun _ => ℚ) _ _ _ fun _ => le_rfl).trans (Nat.mul_le_mul_right _ (hN i))

variable (w : ∀ i, A i → ℚ) (letters : ∀ i, Roster (A i)) (io : Order I)

omit [(i : I) → DecidableEq (A i)] [Fintype F] in
/-- One round: the new weights have `2 sη + e + 2` more bits, and the charge
is at most `roundB`. -/
theorem cround_cost (hη : Fits η sη) (hμ : ∀ i a, Fits (μ i a) e) (hW : ∀ i a, Fits (W i a) g)
    (hw : ∀ i a, Fits (w i a) sw) (hν : ∀ s x i a, Fits ((cest s x i).val a) e)
    (hc : ∀ s x i, (cest s x i).cost ≤ c) (hq : ∀ i x, (cout i x).cost ≤ q)
    (hN : ∀ i, (po i).items.length ≤ N) (hl : ∀ i, (letters i).tail.length + 1 ≤ al)
    (hG : gG g sη e N fo.items.length sw ≤ G) :
    (∀ i a, Fits ((cround fo po w letters io cest cout η μ W).val.2 i a)
      (g + (2 * sη + e + 2))) ∧
    (cround fo po w letters io cest cout η μ W).cost ≤
      roundB fo.items.length N io.items.length al c q (opB G) := by
  have hu := cinter_fits fo po hη hμ hW
  have hsh := cshares_fits fo po hu hN
  have hS : gS g sη e N ≤ G := le_trans (by unfold gG; omega) hG
  have hU : gU g sη e ≤ G := le_trans (by unfold gS; omega) hS
  have hE := cscore_fits fo po (cest := cest) hsh hν hN
  have hEG : ((gS g sη e N + e + 1) * N + 1) * fo.items.length ≤ G :=
    le_trans (by unfold gG gI; omega) hG
  have h1 := cinter_cost fo po hη hμ hW hN hU
  have h2 := cshares_cost fo po hu hN hS
  have h3 := csearch_cost w letters
    (cscore fo po cest (cshares fo po (cinter fo po η μ W).val).val) io.items
    (fun i a => (hw i a).mono (le_trans (by unfold gG; omega) hG))
    (cscore_cost fo po hsh hν hc hN hS (le_trans (by unfold gU; omega) hU)
      (le_trans (by unfold gG gI gS; omega) hG))
    (fun s x => (hE s x).mono hEG) hl
  have h4 := cadvance_cost fo po (cout := cout) hη hu hq hN
    (le_trans (by unfold gS gU; omega) hS : gU g sη e + sη + 1 ≤ G)
  constructor
  · intro i a
    simp only [cround, bind_val, pure_val]
    exact (cadvance_fits fo po hη hu _ i a).mono (by unfold gU; omega)
  · simp only [cround, bind_cost, pure_cost]
    have h4' := h4 (csearch w letters
      (cscore fo po cest (cshares fo po (cinter fo po η μ W).val).val) io.items).val
    unfold roundB
    omega

end Costs

/-- Bits added to a stored weight by one round. -/
abbrev gR (sη e : ℕ) : ℕ := 2 * sη + e + 2

/-- Charge of everything except the estimator calls. -/
abbrev arithB (H N v al m q Q : ℕ) : ℕ :=
  listReads (H * rowReads H N) v (v * al) m + H + H * (N * (0 + 1) + 1) + m * (roundB H N v al 0 q Q + 1)

section Total
variable (fo : Order F) (po : ∀ i, Order (Ω i)) (w : ∀ i, A i → ℚ)
    (letters : ∀ i, Roster (A i)) (io : Order I)
    {cest : Finset I → Word A → ∀ i, Counted (Ω i → ℚ)} {cout : ∀ i, Word A → Counted (Ω i)}
    {η : ℚ} {sη e N c q al sw : ℕ}

omit [(i : I) → DecidableEq (A i)] [Fintype F] in
theorem crun_cost (μ : Weights Ω) (hη : Fits η sη) (hμ : ∀ i a, Fits (μ i a) e)
    (hw : ∀ i a, Fits (w i a) sw) (hν : ∀ s x i a, Fits ((cest s x i).val a) e)
    (hc : ∀ s x i, (cest s x i).cost ≤ c) (hq : ∀ i x, (cout i x).cost ≤ q)
    (hN : ∀ i, (po i).items.length ≤ N) (hl : ∀ i, (letters i).tail.length + 1 ≤ al)
    (m : ℕ) {G : ℕ} (hG : gG (gR sη e * m) sη e N fo.items.length sw ≤ G) (t : ℕ)
    (ht : t ≤ m) :
    (∀ i a, Fits ((crun fo po w letters io cest cout η μ t).val.2 i a) (gR sη e * t)) ∧
    (crun fo po w letters io cest cout η μ t).cost ≤
      fo.items.length * (N * (0 + 1) + 1) +
        t * (roundB fo.items.length N io.items.length al c q (opB G) + 1) := by
  induction t with
  | zero =>
    constructor
    · intro i a
      simp only [crun, bind_val, pure_val, cones_val]
      exact Fits.one.mono (Nat.zero_le _)
    · simpa [crun] using cones_cost fo po hN
  | succ t ih =>
    obtain ⟨fits, cost⟩ := ih (Nat.le_of_succ_le ht)
    have small := (cround_cost fo po w letters io (cest := cest) (cout := cout) hη hμ fits hw
      hν hc hq hN hl (le_refl _)).1
    have big := (cround_cost fo po w letters io (cest := cest) (cout := cout) hη hμ
      (fun i a => (fits i a).mono (Nat.mul_le_mul_left _ (Nat.le_of_succ_le ht))) hw
      hν hc hq hN hl hG).2
    constructor
    · intro i a
      simp only [crun, bind_val, pure_val]
      exact (small i a).mono (by rw [Nat.mul_succ])
    · simp only [crun, bind_cost, tick_cost, pure_cost]
      rw [Nat.succ_mul]
      omega

omit [(i : I) → DecidableEq (A i)] [DecidableEq F] in
/-- The stored weights of the pure algorithm: after `t` rounds each is a
fraction of two integers of at most `(2 sη + e + 2) t` bits, where `η` has
`sη` bits and the estimated unconditional laws have `e` bits. (By
`event_weight` the weight is `(1 + η)^h / (1 + η μ i a)^t` with `h` hits.) -/
theorem state_fits {out : ∀ i, Word A → Ω i} {est : Estimator I A Ω} (hη : Fits η sη)
    (hμ : ∀ i a, Fits (rootLaw letters est i a) e) (t : ℕ) (i : F) (a : Ω i) :
    Fits (state w letters io out est η t i a) (gR sη e * t) := by
  induction t generalizing i a with
  | zero => exact Fits.one.mono (Nat.zero_le _)
  | succ t ih =>
    have h := cadvRow_fits hη
      (fun a => cinterRow_fits hη (hμ i) (ih i) a)
      (out i (chooseWord w letters io est η (state w letters io out est η t))) a
    have r : gR sη e = 2 * sη + e + 2 := rfl
    exact h.mono (by rw [Nat.mul_succ]; omega)

omit [(i : I) → DecidableEq (A i)] [Fintype F] in
/-- **Charge of the algorithm of Theorem 5.** If every estimator call is
charged at most `c` and returns numbers of at most `e` bits, and evaluating
one family's answers on a word is charged at most `q`, the whole run is
charged at most `H (1 + 2 m v a) c` plus `arithB`, a polynomial in the number
`H` of families, the number `N` of patterns per family, the number `v` of
coordinates, the alphabet size `a`, the length `m`, `q` and the bit bound
`gG`. The stored weights have at most `(2 sη + e + 2) t` bits after `t`
rounds. -/
theorem clist_cost (hη : Fits η sη) (hw : ∀ i a, Fits (w i a) sw)
    (hν : ∀ s x i a, Fits ((cest s x i).val a) e) (hc : ∀ s x i, (cest s x i).cost ≤ c)
    (hq : ∀ i x, (cout i x).cost ≤ q) (hN : ∀ i, (po i).items.length ≤ N)
    (hl : ∀ i, (letters i).tail.length + 1 ≤ al) (m : ℕ) :
    (clist fo po w letters io cest cout η m).cost ≤
      fo.items.length * (1 + 2 * m * io.items.length * al) * c +
        arithB fo.items.length N io.items.length al m q
          (opB (gG (gR sη e * m) sη e N fo.items.length sw)) := by
  have root : (croot fo letters cest).cost ≤ fo.items.length * (c + 1) :=
    cfillD_cost _ _ _ fun i => hc _ _ i
  have hμ (i : F) (a : Ω i) : Fits ((croot fo letters cest).val i a) e := by
    rw [croot, cfillD_val]
    exact hν _ _ i a
  have run := (crun_cost fo po w letters io (cest := cest) (cout := cout)
    (croot fo letters cest).val hη hμ hw hν hc hq hN hl m (le_refl _) m le_rfl).2
  conv_lhs => simp only [clist, bind_cost, pure_cost, tick_cost, Nat.add_assoc, Nat.add_zero]
  refine (Nat.add_le_add (readCharge_le fo po letters io hN hl m)
    (Nat.add_le_add root run)).trans (le_of_eq ?_)
  unfold arithB roundB
  ring

end Total

set_option synthInstance.maxSize 100000 in
set_option synthInstance.maxHeartbeats 2000000 in
set_option maxHeartbeats 2000000 in
/-- If `T ≥ 2` bounds the number of families, patterns, coordinates, symbols,
rounds, the evaluation charge and the bit sizes, the charge apart from the
estimator calls is at most `T^60` and there are at most `T^6` calls. -/
theorem arith_poly {T H N v al m q sη e sw : ℕ} (hT : 2 ≤ T) (hH : H ≤ T) (hN : N ≤ T)
    (hv : v ≤ T) (hal : al ≤ T) (hm : m ≤ T) (hq : q ≤ T) (hs : sη ≤ T) (he : e ≤ T)
    (hsw : sw ≤ T) :
    H * (1 + 2 * m * v * al) ≤ T ^ 6 ∧
      arithB H N v al m q (opB (gG (gR sη e * m) sη e N H sw)) ≤ T ^ 60 := by
  have : Fact (2 ≤ T) := ⟨hT⟩
  have : Fact (1 ≤ 1) := ⟨le_rfl⟩
  have : Pw T 1 H 1 0 := ⟨by simpa using hH⟩
  have : Pw T 1 N 1 0 := ⟨by simpa using hN⟩
  have : Pw T 1 v 1 0 := ⟨by simpa using hv⟩
  have : Pw T 1 al 1 0 := ⟨by simpa using hal⟩
  have : Pw T 1 m 1 0 := ⟨by simpa using hm⟩
  have : Pw T 1 q 1 0 := ⟨by simpa using hq⟩
  have : Pw T 1 sη 1 0 := ⟨by simpa using hs⟩
  have : Pw T 1 e 1 0 := ⟨by simpa using he⟩
  have : Pw T 1 sw 1 0 := ⟨by simpa using hsw⟩
  refine ⟨Pw.bound1 T _ hT (by decide), ?_⟩
  have hG : gG (gR sη e * m) sη e N H sw ≤ T ^ 19 := Pw.bound1 T _ hT (by decide)
  generalize gG (gR sη e * m) sη e N H sw = G at hG ⊢
  have : Pw T 1 G 19 0 := ⟨by simpa using hG⟩
  have hQ : opB G ≤ T ^ 44 := Pw.bound1 T _ hT (by decide)
  generalize opB G = Q at hQ ⊢
  have : Pw T 1 Q 44 0 := ⟨by simpa using hQ⟩
  unfold arithB roundB
  rw [Nat.add_assoc (2 * (H * (0 + N * (Q + Q) + Q))) Q 1]
  exact Pw.bound1 T _ hT (by decide)

/-! ### The rational-table families -/

section Tables
variable {I : Type} {A : I → Type} [DecidableEq I] [∀ i, DecidableEq (A i)]
    [Fintype I] [∀ i, Fintype (A i)]
    {F : Type} [Fintype F] [DecidableEq F] {K : F → Type} [∀ i, Fintype (K i)]
    [∀ i, DecidableEq (K i)] {J : ∀ i, K i → Type} [∀ i k, Fintype (J i k)] {d : ℕ}

omit [DecidableEq I] [(i : I) → DecidableEq (A i)] [Fintype I] [(i : I) → Fintype (A i)] in
lemma eventFrequency_fits {n : ℕ} (D : Fin n → Word A) (p : Word A → Bool) :
    Fits (eventFrequency D p) (2 * (Nat.log 2 n + 1)) := by
  have e : eventFrequency D p = ((univ.filter fun j => p (D j) = true).card : ℚ) / n := by
    unfold eventFrequency
    rw [← sum_filter, sum_const, nsmul_eq_mul, div_eq_mul_inv]
  have le : (univ.filter fun j => p (D j) = true).card ≤ n :=
    (card_filter_le _ _).trans_eq (by simp)
  rw [e]
  exact ((Fits.digits _).div (Fits.digits n)).mono
    (by have := Nat.log_mono_right (b := 2) le; omega)

/-- Length of the list returned by the solver for family `i`. It does not
depend on the product law, hence not on the prefix. -/
def callLength (io : Order I) (ko : ∀ i, Order (K i))
    (f : ∀ i k, J i k → RationalTable A d) (a : ∀ i, K i → ℚ) {τ : ℚ} (hτ : 0 < τ) (i : F) :
    ℕ :=
  count io.items.length
    (panelRoster (ko i) (inputBits (withThreshold (fun k j => (f i k j).fraction) (a i)))
      hτ).items.length
    (precision (inputBits (withThreshold (fun k j => (f i k j).fraction) (a i))) τ)

variable (w : ∀ i, A i → ℚ) (letters : ∀ i, Roster (A i)) (io : Order I)
    (ko : ∀ i, Order (K i)) (js : ∀ i k, Order (J i k))
    (f : ∀ i k, J i k → RationalTable A d) (a : ∀ i, K i → ℚ)

omit [Fintype I] in
omit [Fintype F] [DecidableEq F] in
lemma callLaw_fits {τ : ℚ} (hτ : 0 < τ) (μ : ∀ i, A i → ℚ) (i : F) (o : K i → Bool) :
    Fits (callLaw letters io ko js f a hτ μ i o)
      (2 * (Nat.log 2 (callLength io ko f a hτ i) + 1)) :=
  eventFrequency_fits _ _

omit [DecidableEq F] in
lemma ofFn_tableList {ε : ℚ} (he : 0 < ε) :
    List.ofFn (tableList w letters io ko js f a he) =
      (List.range (listLength (patterns K) (Fintype.card F) ε)).map
        (word w letters io (answers f a)
          (tableEstimator letters io ko js f a (tolerance_pos (I := I) he) w) (rate ε)) := by
  refine List.ext_getElem (by simp) fun j h1 h2 => ?_
  simp [tableList, list]

/-- **Theorem 5, bit cost, relative to the charge of one Theorem 1 call.**
`ccall` is any instrumented program computing the estimated answer law of one
family under one product law by the solver (`callLaw`), charged at most `c`;
`cans` is any instrumented evaluation of one family's answers on a word,
charged at most `q`. Then the instrumented algorithm returns exactly the list
`tableList` of `family_list`, makes its solver calls at tolerance
`ε / (16 (v + 1))` on the input with pinned coordinates, and is charged at
most `H (1 + 2 m v a) c + arithB`. Here `n` bounds the lengths of the lists
returned by the solver, `sw` the bits of the input probabilities and `al`
the alphabet sizes. -/
theorem family_cost {ε : ℚ} (he : 0 < ε) (fo : Order F) (po : ∀ i, Order (K i → Bool))
    (ccall : (∀ i, A i → ℚ) → ∀ i, Counted ((K i → Bool) → ℚ))
    (cans : ∀ i, Word A → Counted (K i → Bool))
    (hcall : ∀ μ i, (ccall μ i).val =
      callLaw letters io ko js f a (tolerance_pos (I := I) he) μ i)
    (hans : ∀ i x, (cans i x).val = answers f a i x)
    {c q n sw al : ℕ} (hc : ∀ μ i, (ccall μ i).cost ≤ c) (hq : ∀ i x, (cans i x).cost ≤ q)
    (hn : ∀ i, callLength io ko f a (tolerance_pos (I := I) he) i ≤ n)
    (hw : ∀ i b, scalarBits (w i b) ≤ sw) (hl : ∀ i, (letters i).tail.length + 1 ≤ al) :
    let m := listLength (patterns K) (Fintype.card F) ε
    let run := clist fo po w letters io (fun s x i => ccall (pin w s x) i) cans (rate ε) m
    let e := 2 * (Nat.log 2 n + 1)
    run.val = (List.ofFn (tableList w letters io ko js f a he)).reverse ∧
    run.cost ≤ Fintype.card F * (1 + 2 * m * Fintype.card I * al) * c +
      arithB (Fintype.card F) (patterns K) (Fintype.card I) al m q
        (opB (gG (gR (scalarBits (rate ε)) e * m) (scalarBits (rate ε)) e (patterns K)
          (Fintype.card F) sw)) := by
  intro m run e
  constructor
  · rw [ofFn_tableList]
    exact clist_val fo po w letters io
      (est := tableEstimator letters io ko js f a (tolerance_pos (I := I) he) w)
      (fun s x i => hcall (pin w s x) i) hans (rate ε) m
  · have hN (i : F) : (po i).items.length ≤ patterns K := by
      rw [(po i).length, Fintype.card_fun, Fintype.card_bool]
      exact le_sup (f := fun i => 2 ^ Fintype.card (K i)) (mem_univ i)
    have hν (s : Finset I) (x : Word A) (i : F) (o : K i → Bool) :
        Fits ((ccall (pin w s x) i).val o) e := by
      rw [hcall]
      exact (callLaw_fits letters io ko js f a _ _ i o).mono
        (by have := Nat.log_mono_right (b := 2) (hn i); omega)
    have h := clist_cost fo po w letters io (cest := fun s x i => ccall (pin w s x) i)
      (cout := cans) (η := rate ε) (Fits.of_bits _) (fun i b => Fits.ofBits (hw i b)) hν
      (fun s x i => hc _ i) hq hN hl m
    rw [fo.length, io.length] at h
    exact h

/-- **Theorem 5, bit cost in polynomial form.** Let `T ≥ 2` bound the number
`H` of families, the largest number `K` of answer patterns, the number `v` of
coordinates, the alphabet sizes, the list length `m`, the charge `q` of
evaluating one family on a word, the bits of `η = ε/2`, of the solver outputs
and of the input probabilities. Then the run is charged at most
`T^6 c + T^60`, where `c` bounds the charge of one Theorem 1 call at
tolerance `ε / (16 (v + 1))`. With `c = (L_max + B_max + 1/ε)^{O(2^d)}` this
is the bound `H^{O(1)} (L_max + B_max + 1/ε)^{O(2^d)}` of the paper. -/
theorem family_cost_poly {ε : ℚ} (he : 0 < ε) (fo : Order F) (po : ∀ i, Order (K i → Bool))
    (ccall : (∀ i, A i → ℚ) → ∀ i, Counted ((K i → Bool) → ℚ))
    (cans : ∀ i, Word A → Counted (K i → Bool))
    (hcall : ∀ μ i, (ccall μ i).val =
      callLaw letters io ko js f a (tolerance_pos (I := I) he) μ i)
    (hans : ∀ i x, (cans i x).val = answers f a i x)
    {c q n sw al T : ℕ} (hc : ∀ μ i, (ccall μ i).cost ≤ c) (hq : ∀ i x, (cans i x).cost ≤ q)
    (hn : ∀ i, callLength io ko f a (tolerance_pos (I := I) he) i ≤ n)
    (hw : ∀ i b, scalarBits (w i b) ≤ sw) (hl : ∀ i, (letters i).tail.length + 1 ≤ al)
    (hT : 2 ≤ T) (hH : Fintype.card F ≤ T) (hK : patterns K ≤ T) (hv : Fintype.card I ≤ T)
    (hal : al ≤ T) (hm : listLength (patterns K) (Fintype.card F) ε ≤ T) (hqT : q ≤ T)
    (hη : scalarBits (rate ε) ≤ T) (hnT : 2 * (Nat.log 2 n + 1) ≤ T) (hsw : sw ≤ T) :
    let m := listLength (patterns K) (Fintype.card F) ε
    let run := clist fo po w letters io (fun s x i => ccall (pin w s x) i) cans (rate ε) m
    run.val = (List.ofFn (tableList w letters io ko js f a he)).reverse ∧
      run.cost ≤ T ^ 6 * c + T ^ 60 := by
  intro m run
  obtain ⟨val, cost⟩ := family_cost w letters io ko js f a he fo po ccall cans hcall hans hc hq
    hn hw hl
  obtain ⟨calls, arith⟩ := arith_poly hT hH hK hv hal hm hqT hη hnT hsw
  exact ⟨val, cost.trans (Nat.add_le_add (Nat.mul_le_mul_right _ calls) arith)⟩

end Tables
end ThresholdCounting.Families
