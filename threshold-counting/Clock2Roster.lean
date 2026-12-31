module

public import Clock2Setup

@[expose] public section

/-! Instrumented construction of the panel roster `ProductPanel.panelRoster`, replacing the
former declared tally `rosterCharge`: the list of boxes, the volume of every box, the sampler
parameters (bias, number of primes and shifts), the sampled list `samplingList` with every
arithmetic operation charged on its actual operands (primes by trial division), the
deduplicated support indices of every box, the rows, their concatenation and the final
deduplication. The value is proved equal to `(panelRoster ko b he).items`. -/
namespace ThresholdCounting
open Counted Finset

/-- Product of counted rationals (right fold), each product charged. -/
def cprodQ {α : Type} (f : α → Counted ℚ) : List α → Counted ℚ
  | [] => pure 1
  | x :: xs => do
    let v ← f x
    let r ← cprodQ f xs
    cmul v r

@[simp] lemma cprodQ_val {α : Type} (f : α → Counted ℚ) (l : List α) :
    (cprodQ f l).val = (l.map fun x => (f x).val).prod := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp [cprodQ, ih]

lemma cprodQ_fits {α : Type} (f : α → Counted ℚ) (l : List α) {s : ℕ}
    (hs : ∀ x ∈ l, Fits (f x).val s) : Fits (cprodQ f l).val ((s+1) * l.length) := by
  induction l with
  | nil => simpa [cprodQ] using Fits.one.mono (Nat.zero_le _)
  | cons x xs ih =>
    have h := (hs x (by simp)).mul (ih fun y hy => hs y (List.mem_cons_of_mem _ hy))
    simp only [cprodQ, bind_val, cmul_val, List.length_cons]
    exact h.mono (by rw [Nat.mul_succ]; omega)

lemma cprodQ_cost {α : Type} (f : α → Counted ℚ) (l : List α) {c s : ℕ}
    (hc : ∀ x ∈ l, (f x).cost ≤ c) (hs : ∀ x ∈ l, Fits (f x).val s) :
    (cprodQ f l).cost ≤ l.length * (c + opB ((s+1) * l.length)) := by
  induction l with
  | nil => simp [cprodQ]
  | cons x xs ih =>
    have h1 := hc x (by simp)
    have h2 := ih (fun y hy => hc y (List.mem_cons_of_mem _ hy))
      (fun y hy => hs y (List.mem_cons_of_mem _ hy))
    have h3 := opCost_le' (hs x (by simp))
      (cprodQ_fits f xs fun y hy => hs y (List.mem_cons_of_mem _ hy))
      (G := (s+1) * (xs.length + 1)) (by nlinarith) (by nlinarith)
    have h4 : opB ((s+1) * xs.length) ≤ opB ((s+1) * (xs.length + 1)) := by
      unfold opB; gcongr; omega
    have h5 : xs.length * (c + opB ((s+1) * xs.length)) ≤
        xs.length * (c + opB ((s+1) * (xs.length + 1))) := by gcongr
    have h3' : opCost (f x).val (cprodQ f xs).val ≤ opB ((s+1) * (xs.length + 1)) := h3
    simp only [cprodQ, bind_cost, cmul_cost, List.length_cons]
    rw [Nat.succ_mul xs.length]; omega

namespace ProductPanel
variable {K : Type} [DecidableEq K] [Fintype K] {b : K → ℕ} {ε : ℚ}

/-- The `n+1` operation, index generation, two signed copies and the
optional tag. Each emitted cell pays for its source visits and writing. -/
abbrev blockWork (n : ℕ) := 16 * (opB (n + 2) + 1)

def cblocks (n : ℕ) : Counted (List (Block n)) := do
  tick ((blocks n).length * blockWork n)
  pure (blocks n)

lemma blocks_length (n : ℕ) : (blocks n).length = 2 * (n+2) - 1 := by
  simp [blocks, List.product]; omega

/-- Instrumented `boxes`: every created box charged one cell per comparison plus one. -/
def cboxes (b : K → ℕ) (k : ℕ) : List K → Counted (List (Box b))
  | [] => do
    tick (k+5)
    pure [fun _ => none]
  | i :: is => do
    let r ← cboxes b k is
    let bl ← cblocks (b i)
    tick (r.length * bl.length * (k+5))
    pure (r.flatMap fun p => bl.map fun q => Function.update p i q)

omit [Fintype K] in
lemma cboxes_val (b : K → ℕ) (k : ℕ) (l : List K) : (cboxes b k l).val = boxes b l := by
  induction l with
  | nil => rfl
  | cons i l ih => simp [cboxes, boxes, ih, cblocks]

omit [Fintype K] in
lemma boxes_length_list (b : K → ℕ) (l : List K) :
    (boxes b l).length = (l.map fun i => 2 * (b i + 2) - 1).prod := by
  induction l with
  | nil => simp [boxes]
  | cons i l ih =>
    simp only [boxes, List.length_flatMap, List.length_map, blocks_length, List.map_const',
      List.sum_replicate, smul_eq_mul, ih, List.map_cons, List.prod_cons, mul_comm]

omit [Fintype K] in
lemma cboxes_cost (b : K → ℕ) (k : ℕ) (l : List K) {S : ℕ} (hS : ∀ i ∈ l, b i ≤ S) :
    (cboxes b k l).cost ≤ (l.length + 1) * ((boxes b l).length * (k+5) + (2 * S + 3) * blockWork S) := by
  induction l with
  | nil => simp [cboxes, boxes]
  | cons i l ih =>
    have h0 := ih fun j hj => hS j (List.mem_cons_of_mem _ hj)
    have hb := hS i (by simp)
    have hp : 1 ≤ 2 * (b i + 2) - 1 := by omega
    have e : (boxes b (i :: l)).length = (boxes b l).length * (2 * (b i + 2) - 1) := by
      rw [boxes_length_list, boxes_length_list]; simp [mul_comm]
    have h1 : (boxes b l).length ≤ (boxes b (i :: l)).length := by
      rw [e]; exact Nat.le_mul_of_pos_right _ hp
    have h2 : (blocks (b i)).length * blockWork (b i) ≤ (2 * S + 3) * blockWork S := by
      rw [blocks_length]
      unfold blockWork opB
      gcongr; omega
    have e3 : (boxes b l).length * (blocks (b i)).length * (k + 5) =
        (boxes b (i :: l)).length * (k+5) := by rw [e, blocks_length]
    simp only [cboxes, bind_cost, tick_cost, pure_cost, cboxes_val, cblocks, bind_val, pure_val,
      List.length_cons]
    rw [e3, Nat.succ_mul (l.length + 1)]
    have h3 : (l.length + 1) * ((boxes b l).length * (k+5) + (2 * S + 3) * blockWork S) ≤
        (l.length + 1) * ((boxes b (i :: l)).length * (k+5) + (2 * S + 3) * blockWork S) := by
      gcongr
    omega

/-- Read the successive-update box. For `some (_,j)` the width is 1 or
`2^(j-1)`. Allow a test, counter and doubling per bit at full width;
this does not assume a cached table of powers. -/
abbrev widthWork (n : ℕ) := (n + 2) * (4 * opB (n + 2) + 1)

def cvolume (ko : Order K) (p : Box b) : Counted ℕ :=
  cprodM (fun i => do
    tick (ko.items.length + widthWork (b i))
    pure (width (p i))) ko.items

omit [DecidableEq K] in
lemma cvolume_val (ko : Order K) (p : Box b) : (cvolume ko p).val = volume p := by
  simp only [cvolume, cprodM_val, bind_val, pure_val]
  exact ko.prod_eq _

omit [DecidableEq K] in
lemma cvolume_cost (ko : Order K) (p : Box b) :
    (cvolume ko p).cost ≤ ko.items.length * (ko.items.length + widthWork (∑ i, b i) + opB (∑ i, b i)) := by
  have hb : ∀ i, b i ≤ ∑ i, b i := fun i => single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ i)
  refine cprodM_cost _ _ (fun i _ => ?_) (fun i _ => ?_) (fun i _ => ?_) ?_
  · simp only [bind_cost, tick_cost, pure_cost, Nat.add_zero]
    unfold widthWork opB
    have := hb i
    gcongr
  · exact width_pos _
  · exact (width_bound _).trans (pow_le_pow_of (hb i))
  · simp only [bind_val, pure_val]
    rw [ko.prod_eq]; exact volume_bound p

/-- The sampler parameters: the bias `panelBias b ε` (from the number of boxes `cb` computed in
the setup), the total width `S`, the number of primes and the number of shifts. -/
def cbias (ko : Order K) (b : K → ℕ) (ε : ℚ) (cb : ℕ) : Counted (ℚ × ℕ × ℕ × ℕ) := do
  let S ← csumN (fun i => pure (b i)) ko.items
  let c2 ← cprodM (fun _ => pure 2) ko.items
  let P ← cprodQ (fun i => do
    let x ← cadd (b i : ℚ) 2
    cmul 16 x) ko.items
  let t1 ← cmul 8 c2
  let t2 ← cmul t1 cb
  let t3 ← cmul t2 P
  let η ← cdiv ε t3
  let s1 ← cadd S 1
  let s4 ← cmul 4 s1
  let s5 ← cdiv s4 η
  let K' ← cceil s5
  let e2 ← cmul η η
  let e3 ← cdiv 32 e2
  let Q' ← cceil e3
  pure (η, S, K', Q')

lemma cbias_val (ko : Order K) (b : K → ℕ) (ε : ℚ) :
    (cbias ko b ε (Fintype.card (Box b))).val =
      (panelBias b ε, ∑ i, b i, rosterPrimes b ε, rosterShifts b ε) := by
  have hS : (ko.items.map fun i => (pure (b i) : Counted ℕ).val).sum = ∑ i, b i := by
    simp only [pure_val]; exact ko.sum_eq' _
  have hc : (ko.items.map fun _ => (pure 2 : Counted ℕ).val).prod = Fintype.card (K → Bool) := by
    simp only [pure_val, List.map_const', List.prod_replicate, Fintype.card_fun, Fintype.card_bool]
    rw [← ko.length]
  have hP : (ko.items.map fun i => (do
      let x ← cadd (b i : ℚ) 2
      cmul 16 x : Counted ℚ).val).prod = ∏ i, 16 * ((b i : ℚ) + 2) := by
    simp only [bind_val, cadd_val, cmul_val]; exact ko.prod_eq _
  have hη : ε / (8 * ((Fintype.card (K → Bool) : ℕ) : ℚ) * (Fintype.card (Box b) : ℚ) *
      ∏ i, 16 * ((b i : ℚ) + 2)) = panelBias b ε := rfl
  simp only [cbias, bind_val, pure_val, csumN_val, cprodM_val, cprodQ_val, cmul_val, cdiv_val,
    cadd_val, cceil_val] at hS hc hP ⊢
  rw [hS, hc, hP, hη]
  simp only [rosterPrimes, rosterShifts, pow_two]

/-- One index roster, a residue range for each prime, and a shift range
per residue. Use the proved prime ceiling; zero counts still pay for
every enclosing range that is actually traversed. -/
abbrev rangeReads (K Q : ℕ) :=
  lengthScan K + K * (1 + lengthScan (32 * (K+1)^2) +
    32 * (K+1)^2 * (1 + lengthScan Q + 3*Q))

/-- Instrumented `samplingList`: for every prime index the prime by trial division and the
weight `K⁻¹ p⁻¹ Q⁻¹`; for every residue `j` the product `m j` and its quotient by the prime; for
every shift one addition, one reduction modulo `m` and one cell. -/
def csamplingList {m : ℕ} (hm : 0 < m) (K Q : ℕ) : Counted (List (Fin m × ℚ)) := do
  tick (rangeReads K Q)
  cflatMapM (fun i : Fin K => do
    let p ← cprimeAt i
    let k1 ← cinv (K : ℚ)
    let p1 ← cinv (p : ℚ)
    let w1 ← cmul k1 p1
    let q1 ← cinv (Q : ℚ)
    let w ← cmul w1 q1
    cflatMapM (fun j : ℕ => do
      let mj ← nmulc m j
      let y ← ndivc mj p
      cmapM (fun a : ℕ => do
        let s ← naddc y a
        let r ← cmodFin hm s
        pure (r, w)) (List.range Q)) (List.range p)) (List.finRange K)

lemma csamplingList_val {m : ℕ} (hm : 0 < m) (K Q : ℕ) :
    (csamplingList hm K Q).val = samplingList hm K Q := by
  simp only [csamplingList, samplingList, cflatMapM_val, bind_val, cprimeAt_val, cinv_val,
    cmul_val, cmapM_val, nmulc_val, ndivc_val, naddc_val, pure_val]
  refine List.flatMap_congr fun i _ => ?_
  rw [← List.map_coe_finRange_eq_range (n := primeAt i), List.flatMap_map]
  refine List.flatMap_congr fun j _ => ?_
  rw [← List.map_coe_finRange_eq_range (n := Q), List.map_map]
  rfl

/-- Run the residue sampler at the computed period. The equality changes
only the index of the returned column. -/
def samplePeriod {m : ℕ} (hm : 0 < m) (v : ℕ) (hv : v = m) (primes shifts : ℕ) :
    Counted (List (Fin m × ℚ)) :=
  let r := csamplingList (m := v) (by rw [hv]; exact hm) primes shifts
  hv ▸ r

lemma samplePeriod_eq {m : ℕ} (hm : 0 < m) (v : ℕ) (hv : v = m) (primes shifts : ℕ) :
    samplePeriod hm v hv primes shifts = csamplingList hm primes shifts := by
  subst v; rfl

/-- The two measured loop bounds in the last two fields of `cbias`. -/
abbrev sampleCounts (b : K → ℕ) (ε : ℚ) := (rosterPrimes b ε, rosterShifts b ε)

/-- Compute one period, share it between the singleton test and the
sampler, and use the prime and shift counts returned by setup. -/
def craw (ko : Order K) (p : Box b) (counts : ℕ × ℕ) : Counted (List (Fin (volume p) × ℚ)) := do
  let v := cvolume ko p
  tick v.cost
  let t ← neqc v.val 1
  if t then do
    tick 1
    pure [(⟨0, volume_pos p⟩, (1 : ℚ))]
  else samplePeriod (volume_pos p) v.val (cvolume_val ko p) counts.1 counts.2

lemma craw_val (ko : Order K) (p : Box b) (ε : ℚ) : (craw ko p (sampleCounts b ε)).val = raw p ε := by
  simp only [craw, bind_val, samplePeriod_eq, cvolume_val, neqc_val, raw]
  by_cases h : volume p = 1
  · simp [h]
  · simp only [h, decide_false, Bool.false_eq_true, ite_false, csamplingList_val]
    rfl

/-- Instrumented `supportIndices`: projection to indices and deduplication, comparing indices. -/
def csupp (ko : Order K) (p : Box b) (counts : ℕ × ℕ) : Counted (List (Fin (volume p))) := do
  let r ← craw ko p counts
  tick (2*r.length)
  cdedup (fun x y => neqc x.val y.val) (r.map Prod.fst)

lemma fin_eqc {n : ℕ} (x y : Fin n) : (neqc x.val y.val).val = decide (x = y) := by
  simp [Fin.ext_iff]

lemma csupp_val (ko : Order K) (p : Box b) (ε : ℚ) : (csupp ko p (sampleCounts b ε)).val = supportIndices p ε := by
  simp only [csupp, bind_val, tick, craw_val]
  rw [cdedup_val _ fin_eqc]; rfl

/-- The rows of a box, built from a computed list of support indices. -/
def rowsOf (he : 0 < ε) (p : Box b) (l : List (Fin (volume p))) (h : l = supportIndices p ε) :
    List (Tests b ε) :=
  l.attach.map fun t => ⟨p, t.val, (support_iff he p t.val).mp (h ▸ t.property)⟩

lemma rowsOf_eq (he : 0 < ε) (p : Box b) (l : List (Fin (volume p))) (h : l = supportIndices p ε) :
    rowsOf he p l h = rows he p := by
  subst h; rfl

/-- The proof links the stored loop bounds to the support specification;
`csupp` itself sees only the measured pair. Pay visits and writes for
attachment and row mapping, and the source visit during concatenation. -/
def crowsP (ko : Order K) (he : 0 < ε) (counts : ℕ × ℕ) (hc : counts = sampleCounts b ε)
    (p : Box b) : Counted (List (Tests b ε)) :=
  let r := csupp ko p counts
  ⟨rowsOf he p r.val (by unfold r; rw [hc, csupp_val]), r.cost + 5*r.val.length⟩

lemma crowsP_eq (ko : Order K) (he : 0 < ε) (counts : ℕ × ℕ) (hc : counts = sampleCounts b ε) :
    crowsP ko he counts hc = crowsP ko he (sampleCounts b ε) rfl := by
  subst counts; rfl

lemma crowsP_val (ko : Order K) (he : 0 < ε) (p : Box b) : (crowsP ko he (sampleCounts b ε) rfl p).val = rows he p :=
  rowsOf_eq he p _ (csupp_val ko p ε)

/-- One comparison of two rows: block by block for the boxes, then the two indices. -/
def ctestEq (ko : Order K) (x y : Tests b ε) : Counted Bool :=
  ⟨decide (x = y), ko.items.length * (2 * ko.items.length + (opB (∑ i, b i) + 3)) + opCost x.2.val.val y.2.val.val⟩

/-- Count the generated boxes, then pay for parallel scans of the setup
keys and widths for the sampler, box list and each volume. -/
abbrev widthReads (k boxes : ℕ) := lengthScan boxes + boxes + (4 + boxes) * k * (3*k + 1)

/-- The instrumented roster: sampler parameters, boxes, rows of every box, concatenation,
deduplication. -/
def croster (ko : Order K) (b : K → ℕ) (he : 0 < ε) : Counted (List (Tests b ε)) :=
  let boxesRun := cboxes b ko.items.length ko.items
  let cb := boxesRun.val.length
  let params := cbias ko b ε cb
  let counts := params.val.2.2
  have hc : counts = sampleCounts b ε := by
    unfold counts params cb boxesRun
    rw [cboxes_val, PanelCost.boxes_length, cbias_val]
  do
    tick boxesRun.cost
    tick (widthReads ko.items.length cb)
    tick params.cost
    let l ← cflatMapM (crowsP ko he counts hc) boxesRun.val
    cdedup (ctestEq ko) l

theorem croster_val (ko : Order K) (b : K → ℕ) (he : 0 < ε) :
    (croster ko b he).val = (panelRoster ko b he).items := by
  simp only [croster, bind_val, crowsP_eq, cflatMapM_val, cboxes_val, crowsP_val]
  rw [cdedup_val _ (fun x y => rfl)]
  simp only [panelRoster]
  rw [Roster.fromList_items]

/-! ### Cost bounds of the roster -/

lemma cflatMapM_length {α β : Type} (f : α → Counted (List β)) (l : List α) {c : ℕ}
    (h : ∀ x ∈ l, (f x).val.length ≤ c) : (cflatMapM f l).val.length ≤ l.length * c := by
  rw [cflatMapM_val, List.length_flatMap]
  exact List.sum_map_le_mul _ _ h

abbrev sampB (K Q G : ℕ) : ℕ :=
  rangeReads K Q + K * (primeB K + 5 * opB G + 32 * (K+1)^2 * (2 * opB G + Q * (2 * opB G + 1) + Q) +
    32 * (K+1)^2 * Q)

lemma csamplingList_cost {m : ℕ} (hm : 0 < m) {S : ℕ} (hmS : m ≤ 2 ^ S) (K Q : ℕ) {G : ℕ}
    (hG : S + 32 * (K+1)^2 + Q + K + 1 ≤ G) : (csamplingList hm K Q).cost ≤ sampB K Q G := by
  simp only [csamplingList, bind_cost, tick_cost, sampB]
  refine Nat.add_le_add_left ?_ _
  refine (cflatMapM_cost _ _ fun i _ => ?_).trans (by rw [List.length_finRange])
  set P := 32 * (K+1)^2
  have hp := prime_bound i
  have fK : Fits (K : ℚ) G := Fits.natLe (by omega)
  have fp : Fits (primeAt i : ℚ) G := Fits.natLe (by omega)
  have fQ : Fits (Q : ℚ) G := Fits.natLe (by omega)
  have fK' : Fits (K : ℚ) K := Fits.natSelf K
  have fp' : Fits (primeAt i : ℚ) P := Fits.natLe hp
  have fQ' : Fits (Q : ℚ) Q := Fits.natSelf Q
  have w1 := opCost_fits (Fits.one.mono (Nat.zero_le G)) fK
  have w2 := opCost_fits (Fits.one.mono (Nat.zero_le G)) fp
  have w3 : opCost (K : ℚ)⁻¹ (primeAt i : ℚ)⁻¹ ≤ opB G :=
    opCost_le' fK'.inv fp'.inv (G := G) (by omega) (by omega)
  have w4 := opCost_fits (Fits.one.mono (Nat.zero_le G)) fQ
  have w5 : opCost ((K : ℚ)⁻¹ * (primeAt i : ℚ)⁻¹) (Q : ℚ)⁻¹ ≤ opB G :=
    opCost_le' (fK'.inv.mul fp'.inv) fQ'.inv (G := G) (by omega) (by omega)
  -- the inner loops
  have inner : ∀ y j, j < primeAt i →
      (cmapM (fun a : ℕ => do
        let s ← naddc (m * j / y) a
        let r ← cmodFin hm s
        pure (r, (K : ℚ)⁻¹ * (primeAt i : ℚ)⁻¹ * (Q : ℚ)⁻¹)) (List.range Q)).cost ≤
        Q * (2 * opB G + 1) ∧
      (cmapM (fun a : ℕ => do
        let s ← naddc (m * j / y) a
        let r ← cmodFin hm s
        pure (r, (K : ℚ)⁻¹ * (primeAt i : ℚ)⁻¹ * (Q : ℚ)⁻¹)) (List.range Q)).val.length = Q := by
    intro y j hj
    refine ⟨(cmapM_cost _ _ fun a ha => ?_).trans (by rw [List.length_range]), by simp⟩
    have haQ := List.mem_range.mp ha
    have hjP : j ≤ 2 ^ P := (hj.le.trans hp).trans (le_two_pow_self _)
    have hmj : m * j ≤ 2 ^ (S + P) := by rw [pow_add]; exact Nat.mul_le_mul hmS hjP
    have hy : m * j / y ≤ 2 ^ (S + P) := (Nat.div_le_self _ _).trans hmj
    have hsum : m * j / y + a ≤ 2 ^ G := by
      have e1 : 2 ^ (S + P) ≤ 2 ^ (G - 1) := pow_le_pow_of (by omega)
      have e2 : a ≤ 2 ^ (G - 1) := haQ.le.trans ((le_two_pow_self Q).trans (pow_le_pow_of (by omega)))
      have e3 : 2 ^ G = 2 ^ (G - 1) * 2 := by rw [← pow_succ]; congr 1; omega
      omega
    have a1 := opCost_nat (hy.trans (pow_le_pow_of (by omega))) (haQ.le.trans
      ((le_two_pow_self Q).trans (pow_le_pow_of (by omega : Q ≤ G))))
    have a2 := opCost_nat hsum (hmS.trans (pow_le_pow_of (by omega : S ≤ G)))
    simp only [bind_cost, naddc_cost, cmodFin, pure_cost, naddc_val]
    omega
  let g : ℕ → Counted (List (Fin m × ℚ)) := fun j => do
    let mj ← nmulc m j
    let y ← ndivc mj (primeAt i)
    cmapM (fun a : ℕ => do
      let s ← naddc y a
      let r ← cmodFin hm s
      pure (r, (K : ℚ)⁻¹ * (primeAt i : ℚ)⁻¹ * (Q : ℚ)⁻¹)) (List.range Q)
  have hg : ∀ j ∈ List.range (primeAt i), (g j).cost + (g j).val.length ≤
      2 * opB G + Q * (2 * opB G + 1) + Q := by
    intro j hj
    have hj' := List.mem_range.mp hj
    have hjP : j ≤ 2 ^ P := (hj'.le.trans hp).trans (le_two_pow_self _)
    have hmj : m * j ≤ 2 ^ (S + P) := by rw [pow_add]; exact Nat.mul_le_mul hmS hjP
    have b1 := opCost_nat (hmS.trans (pow_le_pow_of (by omega : S ≤ G)))
      (hjP.trans (pow_le_pow_of (by omega : P ≤ G)))
    have b2 := opCost_nat (hmj.trans (pow_le_pow_of (by omega)))
      (hp.trans ((le_two_pow_self P).trans (pow_le_pow_of (by omega : P ≤ G))))
    obtain ⟨c1, c2⟩ := inner (primeAt i) j hj'
    simp only [g, bind_cost, nmulc_cost, ndivc_cost, bind_val, nmulc_val, ndivc_val]
    omega
  have hgl : (cflatMapM g (List.range (primeAt i))).val.length ≤ P * Q :=
    (cflatMapM_length g _ (c := Q) fun j hj => by
      simp only [g, bind_val, nmulc_val, ndivc_val]
      exact (inner _ j (List.mem_range.mp hj)).2.le).trans
      (by rw [List.length_range]; exact Nat.mul_le_mul_right _ hp)
  have hgc : (cflatMapM g (List.range (primeAt i))).cost ≤
      P * (2 * opB G + Q * (2 * opB G + 1) + Q) :=
    (cflatMapM_cost g _ hg).trans (by rw [List.length_range]; exact Nat.mul_le_mul_right _ hp)
  have hpc := cprimeAt_cost i
  simp only [bind_cost, bind_val, cprimeAt_val, cinv_cost, cinv_val, cmul_cost, cmul_val]
  change (cprimeAt i).cost + (opCost 1 (K : ℚ) + (opCost 1 (primeAt i : ℚ) +
    (opCost (K : ℚ)⁻¹ (primeAt i : ℚ)⁻¹ + (opCost 1 (Q : ℚ) +
    (opCost ((K : ℚ)⁻¹ * (primeAt i : ℚ)⁻¹) (Q : ℚ)⁻¹ + (cflatMapM g (List.range (primeAt i))).cost))))) +
    (cflatMapM g (List.range (primeAt i))).val.length ≤ _
  omega

abbrev crawB (k S K Q G : ℕ) : ℕ := k * (k + widthWork S + opB S) + opB S + 1 + sampB K Q G

lemma craw_cost (ko : Order K) (p : Box b) (ε : ℚ) {G : ℕ}
    (hG : (∑ i, b i) + 32 * (rosterPrimes b ε + 1)^2 + rosterShifts b ε + rosterPrimes b ε + 1 ≤ G) :
    (craw ko p (sampleCounts b ε)).cost ≤
      crawB ko.items.length (∑ i, b i) (rosterPrimes b ε) (rosterShifts b ε) G := by
  have c1 := cvolume_cost ko p
  have hv := volume_bound p
  have c2 := opCost_nat (x := volume p) (y := 1) (G := ∑ i, b i) hv Nat.one_le_two_pow
  have c3 := csamplingList_cost (volume_pos p) hv (rosterPrimes b ε) (rosterShifts b ε) hG
  unfold crawB
  by_cases h : volume p = 1
  · simp only [craw, bind_cost, tick_cost, neqc_cost, cvolume_val, neqc_val, h, decide_true,
      ite_true, pure_cost]
    rw [h] at c2; omega
  · simp only [craw, bind_cost, tick_cost, neqc_cost, samplePeriod_eq, cvolume_val, neqc_val, h, decide_false,
      Bool.false_eq_true, ite_false]
    omega
lemma raw_length_le (ko : Order K) (he : 0 < ε) (p : Box b) :
    (raw p ε).length ≤ PanelCost.draws (∑ i, b i) (PanelCost.size b) ⌈ε⁻¹⌉₊ :=
  (List.single_le_sum (fun _ _ => Nat.zero_le _) _
    (List.mem_map_of_mem (f := fun p => (raw p ε).length) (box_mem ko p))).trans
    (PanelCost.enumeration ko b he).1

lemma supportIndices_length (p : Box b) (ε : ℚ) :
    (supportIndices p ε).length ≤ (raw p ε).length := by
  unfold supportIndices
  exact ((List.dedup_sublist _).length_le).trans (by rw [List.length_map])

abbrev crowsB (k S K Q G D : ℕ) : ℕ := crawB k S K Q G + 2*D + D * (D * (opB S + 1) + 2) + 5*D

lemma crowsP_cost (ko : Order K) (he : 0 < ε) (p : Box b) {G : ℕ}
    (hG : (∑ i, b i) + 32 * (rosterPrimes b ε + 1)^2 + rosterShifts b ε + rosterPrimes b ε + 1 ≤ G) :
    (crowsP ko he (sampleCounts b ε) rfl p).cost ≤ crowsB ko.items.length (∑ i, b i) (rosterPrimes b ε)
      (rosterShifts b ε) G (PanelCost.draws (∑ i, b i) (PanelCost.size b) ⌈ε⁻¹⌉₊) := by
  set D := PanelCost.draws (∑ i, b i) (PanelCost.size b) ⌈ε⁻¹⌉₊
  have hr := raw_length_le ko he p
  have c1 := craw_cost ko p ε hG
  have hrl : ((craw ko p (sampleCounts b ε)).val.map Prod.fst).length ≤ D := by
    rw [List.length_map, craw_val]; exact hr
  have c2 := cdedup_cost (fun x y : Fin (volume p) => neqc x.val y.val) fin_eqc
    ((craw ko p (sampleCounts b ε)).val.map Prod.fst) (c := opB (∑ i, b i)) fun x _ y _ =>
      opCost_nat (x.isLt.le.trans (volume_bound p)) (y.isLt.le.trans (volume_bound p))
  have c3 : (csupp ko p (sampleCounts b ε)).val.length ≤ D := by
    rw [csupp_val]; exact (supportIndices_length p ε).trans hr
  have c4 : ((craw ko p (sampleCounts b ε)).val.map Prod.fst).length *
      (((craw ko p (sampleCounts b ε)).val.map Prod.fst).length * (opB (∑ i, b i) + 1) + 2) ≤
      D * (D * (opB (∑ i, b i) + 1) + 2) := Nat.mul_le_mul hrl (by gcongr)
  have e : (crowsP ko he (sampleCounts b ε) rfl p).cost = (csupp ko p (sampleCounts b ε)).cost + 5*(csupp ko p (sampleCounts b ε)).val.length := rfl
  rw [e]
  simp only [csupp, bind_cost, tick_cost] at c3 ⊢
  rw [craw_val] at hrl
  have : (craw ko p (sampleCounts b ε)).val.length ≤ D := by rw [craw_val]; exact hr
  unfold crowsB
  omega

abbrev biasB (k G : ℕ) : ℕ :=
  k * (0 + opB G) + k * (0 + opB G) + k * (2 * opB (G + 6) + opB ((G + 7) * k)) +
    9 * opB (8 * (G + 7) * (k + 2)) + 2 * (8 * (8 * (G + 7) * (k + 2)) + 13) ^ 2

omit [DecidableEq K] in
lemma cbias_cost (ko : Order K) (b : K → ℕ) (ε : ℚ) (cb : ℕ) {G : ℕ}
    (hk : ko.items.length + 1 ≤ G) (hS : (∑ i, b i) ≤ G) (hcb : cb ≤ 2 ^ G) (hε : Fits ε G) :
    (cbias ko b ε cb).cost ≤ biasB ko.items.length G := by
  obtain ⟨Z, hZ⟩ : ∃ Z, Z = (G + 7) * ko.items.length := ⟨_, rfl⟩
  have hMe : 8 * (G + 7) * (ko.items.length + 2) = 8 * Z + 16 * G + 112 := by rw [hZ]; ring
  have hbG : ∀ i, b i ≤ G := fun i =>
    (single_le_sum (f := b) (fun _ _ => Nat.zero_le _) (mem_univ i)).trans hS
  have h2 : (2:ℕ) ≤ 2 ^ G := by calc (2:ℕ) = 2 ^ 1 := rfl
    _ ≤ 2 ^ G := pow_le_pow_of (by omega)
  have c1 : (csumN (fun i => (pure (b i) : Counted ℕ)) ko.items).cost ≤
      ko.items.length * (0 + opB G) := by
    refine csumN_cost _ _ (fun _ _ => le_rfl) ?_
    simp only [pure_val]; rw [ko.sum_eq']; exact hS.trans (le_two_pow_self G)
  have hSv : (csumN (fun i => (pure (b i) : Counted ℕ)) ko.items).val = ∑ i, b i := by
    simp only [csumN_val, pure_val]; exact ko.sum_eq' _
  have c2 : (cprodM (fun _ => (pure 2 : Counted ℕ)) ko.items).cost ≤
      ko.items.length * (0 + opB G) := by
    refine cprodM_cost _ _ (fun _ _ => le_rfl) (fun _ _ => by simp) (fun _ _ => h2) ?_
    simp only [pure_val, List.map_const', List.prod_replicate]
    exact pow_le_pow_of (by omega)
  have hcv : (cprodM (fun _ => (pure 2 : Counted ℕ)) ko.items).val = 2 ^ ko.items.length := by
    simp
  let q : K → Counted ℚ := fun i => do
    let x ← cadd (b i : ℚ) 2
    cmul 16 x
  have f16 : Fits (16 : ℚ) 4 := fits_lit16
  have fbi : ∀ i, Fits (b i : ℚ) G := fun i => Fits.nat ((hbG i).trans (le_two_pow_self G))
  have fq : ∀ i, Fits (q i).val (G + 6) := fun i => by
    simp only [q, bind_val, cadd_val, cmul_val]
    exact (f16.mul ((fbi i).add Fits.two)).mono (by omega)
  have c3 : (cprodQ q ko.items).cost ≤ ko.items.length * (2 * opB (G + 6) + opB Z) := by
    have h := cprodQ_cost q ko.items (c := 2 * opB (G + 6)) (fun i _ => ?_) (fun i _ => fq i)
    · have e : (G + 6 + 1) * ko.items.length = Z := by rw [hZ]
      rwa [e] at h
    have e1 : opCost (b i : ℚ) 2 ≤ opB (G + 6) :=
      opCost_le' (fbi i) Fits.two (G := G + 6) (by omega) (by omega)
    have e2 : opCost 16 ((b i : ℚ) + 2) ≤ opB (G + 6) :=
      opCost_le' f16 ((fbi i).add Fits.two) (G := G + 6) (by omega) (by omega)
    simp only [q, bind_cost, cadd_cost, cmul_cost, cadd_val]
    omega
  have fP : Fits (cprodQ q ko.items).val Z :=
    (cprodQ_fits q ko.items (fun i _ => fq i)).mono (le_of_eq (by rw [hZ]))
  have fc2 : Fits ((2 ^ ko.items.length : ℕ) : ℚ) G := Fits.nat (pow_le_pow_of (by omega))
  have f8 : Fits (8 : ℚ) 3 := by simpa using Fits.nat (k := 8) (n := 3) (by decide)
  have fcb : Fits (cb : ℚ) G := Fits.nat hcb
  have ft1 := f8.mul fc2
  have ft2 := ft1.mul fcb
  have ft3 := ft2.mul fP
  have fη := hε.div ft3
  have fS : Fits ((∑ i, b i : ℕ) : ℚ) G := Fits.natLe hS
  have fs1 := fS.add Fits.one
  have fs4 := fits_lit4.mul fs1
  have fs5 := fs4.div fη
  have fe2 := fη.mul fη
  have f32 : Fits (32 : ℚ) 5 := by simpa using Fits.nat (k := 32) (n := 5) (by decide)
  have fe3 := f32.div fe2
  have k1 := opCost_le' f8 fc2 (G := 8 * Z + 16 * G + 112) (by omega) (by omega)
  have k2 := opCost_le' ft1 fcb (G := 8 * Z + 16 * G + 112) (by omega) (by omega)
  have k3 := opCost_le' ft2 fP (G := 8 * Z + 16 * G + 112) (by omega) (by omega)
  have k4 := opCost_le' hε ft3 (G := 8 * Z + 16 * G + 112) (by omega) (by omega)
  have k5 := opCost_le' fS Fits.one (G := 8 * Z + 16 * G + 112) (by omega) (by omega)
  have k6 := opCost_le' fits_lit4 fs1 (G := 8 * Z + 16 * G + 112) (by omega) (by omega)
  have k7 := opCost_le' fs4 fη (G := 8 * Z + 16 * G + 112) (by omega) (by omega)
  have k8 := cceil_cost_le (fs5.mono (show _ ≤ 8 * Z + 16 * G + 112 by omega))
  have k9 := opCost_le' fη fη (G := 8 * Z + 16 * G + 112) (by omega) (by omega)
  have k10 := opCost_le' f32 fe2 (G := 8 * Z + 16 * G + 112) (by omega) (by omega)
  have k11 := cceil_cost_le (fe3.mono (show _ ≤ 8 * Z + 16 * G + 112 by omega))
  have hZb : opB Z ≤ opB ((G + 7) * ko.items.length) := by rw [hZ]
  simp only [cbias, bind_cost, pure_cost, cmul_cost, cdiv_cost, cadd_cost, cmul_val,
    cdiv_val, cadd_val]
  rw [hSv, hcv]
  unfold biasB
  rw [hMe]
  have c3' : ko.items.length * (2 * opB (G + 6) + opB Z) ≤
      ko.items.length * (2 * opB (G + 6) + opB ((G + 7) * ko.items.length)) := by gcongr
  simp only [q] at k3 k4 k7 k8 k9 k10 k11 c3
  unfold opB at *
  omega

abbrev rosterB2 (k S B D K Q G Gs : ℕ) : ℕ :=
  widthReads k (B^2) + biasB k G + (k + 1) * (B^2 * (k + 5) + (2 * S + 3) * blockWork S) +
    B^2 * (crowsB k S K Q Gs D + D) + D * (D * (k * (2 * k + (opB S + 3)) + opB S + 1) + 2)

theorem croster_cost (ko : Order K) (b : K → ℕ) (he : 0 < ε) {G : ℕ}
    (hk : ko.items.length + 1 ≤ G) (hS : (∑ i, b i) ≤ G)
    (hcb : Fintype.card (Box b) ≤ 2 ^ G) (hε : Fits ε G) :
    (croster ko b he).cost ≤ rosterB2 ko.items.length (∑ i, b i) (PanelCost.size b)
      (PanelCost.draws (∑ i, b i) (PanelCost.size b) ⌈ε⁻¹⌉₊) (rosterPrimes b ε)
      (rosterShifts b ε) G (samplerG b ε) := by
  have hB : Fintype.card (Box b) ≤ (PanelCost.size b)^2 := (panel_parameters b).2.1
  have hbS : ∀ i ∈ ko.items, b i ≤ (∑ i, b i) := fun i _ =>
    single_le_sum (f := b) (fun _ _ => Nat.zero_le _) (mem_univ i)
  have c1 := cbias_cost ko b ε (Fintype.card (Box b)) hk hS hcb hε
  have c2 := cboxes_cost b ko.items.length ko.items hbS
  rw [PanelCost.boxes_length] at c2
  have c2' : (ko.items.length + 1) * (Fintype.card (Box b) * (ko.items.length + 5) + (2 * (∑ i, b i) + 3) * blockWork (∑ i, b i)) ≤
      (ko.items.length + 1) * ((PanelCost.size b)^2 * (ko.items.length + 5) + (2 * (∑ i, b i) + 3) * blockWork (∑ i, b i)) := by gcongr
  have c3 : (cflatMapM (crowsP ko he (sampleCounts b ε) rfl) (boxes b ko.items)).cost ≤
      (PanelCost.size b)^2 * (crowsB ko.items.length (∑ i, b i) (rosterPrimes b ε) (rosterShifts b ε) (samplerG b ε) (PanelCost.draws (∑ i, b i) (PanelCost.size b) ⌈ε⁻¹⌉₊) + (PanelCost.draws (∑ i, b i) (PanelCost.size b) ⌈ε⁻¹⌉₊)) := by
    refine (cflatMapM_cost _ _ (c := crowsB ko.items.length (∑ i, b i) (rosterPrimes b ε) (rosterShifts b ε)
      (samplerG b ε) (PanelCost.draws (∑ i, b i) (PanelCost.size b) ⌈ε⁻¹⌉₊) + (PanelCost.draws (∑ i, b i) (PanelCost.size b) ⌈ε⁻¹⌉₊)) fun p _ => ?_).trans ?_
    · have := crowsP_cost ko he p (G := samplerG b ε) le_rfl
      have h2 : (crowsP ko he (sampleCounts b ε) rfl p).val.length ≤ (PanelCost.draws (∑ i, b i) (PanelCost.size b) ⌈ε⁻¹⌉₊) := by
        rw [crowsP_val]; unfold rows
        rw [List.length_map, List.length_attach]
        exact (supportIndices_length p ε).trans (raw_length_le ko he p)
      omega
    · rw [PanelCost.boxes_length]; exact Nat.mul_le_mul_right _ hB
  have hlen : (cflatMapM (crowsP ko he (sampleCounts b ε) rfl) (boxes b ko.items)).val.length ≤ (PanelCost.draws (∑ i, b i) (PanelCost.size b) ⌈ε⁻¹⌉₊) := by
    rw [cflatMapM_val, List.length_flatMap]
    refine le_trans ?_ (PanelCost.enumeration ko b he).1
    refine List.sum_le_sum fun p _ => ?_
    rw [crowsP_val]; unfold rows
    rw [List.length_map, List.length_attach]
    exact supportIndices_length p ε
  have c4 := cdedup_cost (ctestEq ko) (fun x y => rfl)
    (cflatMapM (crowsP ko he (sampleCounts b ε) rfl) (boxes b ko.items)).val (c := ko.items.length * (2 * ko.items.length + (opB (∑ i, b i) + 3)) + opB (∑ i, b i))
    fun x _ y _ => by
      unfold ctestEq
      have := opCost_nat (x.2.val.isLt.le.trans (volume_bound x.1))
        (y.2.val.isLt.le.trans (volume_bound y.1))
      simp only; omega
  have c4' : (cflatMapM (crowsP ko he (sampleCounts b ε) rfl) (boxes b ko.items)).val.length *
      ((cflatMapM (crowsP ko he (sampleCounts b ε) rfl) (boxes b ko.items)).val.length * (ko.items.length * (2 * ko.items.length + (opB (∑ i, b i) + 3)) + opB (∑ i, b i) + 1) + 2) ≤
      (PanelCost.draws (∑ i, b i) (PanelCost.size b) ⌈ε⁻¹⌉₊) * ((PanelCost.draws (∑ i, b i) (PanelCost.size b) ⌈ε⁻¹⌉₊) * (ko.items.length * (2 * ko.items.length + (opB (∑ i, b i) + 3)) + opB (∑ i, b i) + 1) + 2) := Nat.mul_le_mul hlen (by gcongr)
  have hwidth : widthReads ko.items.length (boxes b ko.items).length ≤
      widthReads ko.items.length ((PanelCost.size b)^2) := by
    rw [PanelCost.boxes_length]
    unfold widthReads lengthScan
    gcongr
  have hcount := PanelCost.boxes_length ko b
  rw [hcount] at hwidth
  simp only [croster, bind_cost, crowsP_eq, cboxes_val, tick_cost, hcount]
  unfold rosterB2
  omega
end ProductPanel
end ThresholdCounting
