module

public import RecoverCostNat
public import RecoverCostPool

@[expose] public section

/-!
# The instrumented fitting search (`walkPhase`, `fitSearch`)

Vertices of `𝔽_p^ℓ` are stored as coordinate tables; every field operation is a natural
number operation on representatives followed by a reduction, both charged. Starts and words
are enumerated by their numbers and decoded digit by digit; each walk is followed step by
step; each vertex is numbered in base `p` and its pool index looked up in the stored pool.
-/


namespace ThresholdCounting.Recover
open Counted Finset Matrix ThresholdCounting.ImplicitRecovery

/-! ### Field arithmetic -/

section Field
variable {p : ℕ}

/-- A product in `ZMod p`: one multiplication and one reduction. -/
def czmul (a b : ZMod p) : Counted (ZMod p) :=
  ⟨a * b, opCost (a.val : ℚ) (b.val : ℚ) + opCost ((a.val * b.val : ℕ) : ℚ) (p : ℚ)⟩

/-- A sum in `ZMod p`: one addition and one reduction. -/
def czadd (a b : ZMod p) : Counted (ZMod p) :=
  ⟨a + b, opCost (a.val : ℚ) (b.val : ℚ) + opCost ((a.val + b.val : ℕ) : ℚ) (p : ℚ)⟩

/-- `x ^ k` in `ZMod p` by `k` products. -/
def czpow (x : ZMod p) : ℕ → Counted (ZMod p)
  | 0 => pure 1
  | k + 1 => do
    let y ← czpow x k
    czmul y x

lemma czpow_val (x : ZMod p) : ∀ k, (czpow x k).val = x ^ k
  | 0 => by simp [czpow]
  | k + 1 => by simp [czpow, czmul, czpow_val x k, pow_succ]

/-- One step of the walk: add `a • (1, x, x², …)`. Each old coordinate
is read from the `ℓ`-entry vertex; `cvec` charges the new stores. -/
def cstep (p ℓ : ℕ) (v : Fin ℓ → ZMod p) (g : ZMod p × ZMod p) : Counted (Fin ℓ → ZMod p) :=
  cvec fun j => do
    let xj ← czpow g.2 j
    let y ← czmul g.1 xj
    tick ℓ
    czadd (v j) y

lemma cstep_val (p ℓ : ℕ) (v : Fin ℓ → ZMod p) (g : ZMod p × ZMod p) :
    (cstep p ℓ v g).val = curveStep p ℓ v g := by
  funext j
  simp [cstep, czadd, czmul, czpow_val, curveStep, curve]

end Field

/-! ### Walks -/

/-- `Fin.tail` is a view into the original word. Each step reads one letter
at the full backing width `rd` and stores one destination in the path. -/
def cdestFrom {V G : Type} (cs : V → G → Counted V) (rd : ℕ) :
    (n : ℕ) → V → (Fin n → G) → Counted (Fin n → V)
  | 0, _, _ => pure Fin.elim0
  | n + 1, v, w => do
    tick (rd + 1)
    let a ← cs v (w 0)
    let rest ← cdestFrom cs rd n a (Fin.tail w)
    pure (Fin.cons a rest)

/-- The counted `destinations`. -/
def cdest {V G : Type} (cs : V → G → Counted V) (n : ℕ) : V → (Fin n → G) → Counted (Fin n → V) :=
  cdestFrom cs n n

lemma cdest_val {V G : Type} (cs : V → G → Counted V) (step : V → G → V)
    (h : ∀ v g, (cs v g).val = step v g) :
    ∀ (n : ℕ) (v : V) (w : Fin n → G), (cdest cs n v w).val = destinations step n v w := by
  suffices ∀ rd n v w, (cdestFrom cs rd n v w).val = destinations step n v w from
    fun n => this n n
  intro rd n
  induction n with
  | zero => intro v w; funext k; exact k.elim0
  | succ n ih =>
    intro v w
    simp only [cdestFrom, bind_val, pure_val, h, ih, destinations]

lemma cdest_cost {V G : Type} (cs : V → G → Counted V) {c : ℕ} (h : ∀ v g, (cs v g).cost ≤ c) :
    ∀ (n : ℕ) (v : V) (w : Fin n → G), (cdest cs n v w).cost ≤ n * (n + 1 + c) := by
  suffices ∀ rd n v w, (cdestFrom cs rd n v w).cost ≤ n * (rd + 1 + c) from
    fun n => this n n
  intro rd n
  induction n with
  | zero => intro v w; simp [cdestFrom]
  | succ n ih =>
    intro v w
    have := ih (cs v (w 0)).val (Fin.tail w)
    have h1 := h v (w 0)
    simp only [cdestFrom, bind_cost, tick_cost, pure_cost, Nat.succ_mul]
    omega

/-! ### Numbering -/

/-- A counted sum of natural numbers, one cell visited per summand. -/
def cnsum {α : Type} (g : α → Counted ℕ) : List α → Counted ℕ
  | [] => pure 0
  | a :: as => do
    tick 1
    let x ← g a
    let r ← cnsum g as
    cnat (· + ·) x r

lemma cnsum_val {α : Type} (g : α → Counted ℕ) (l : List α) :
    (cnsum g l).val = (l.map fun a => (g a).val).sum := by
  induction l with
  | nil => rfl
  | cons a as ih => simp [cnsum, ih]

section Coding
variable (p : ℕ)

/-- Decode a start number digit by digit. -/
def cdecodeV (ℓ n : ℕ) : Counted (Fin ℓ → ZMod p) :=
  cvec fun j => do
    let pj ← cpowN p j
    tick (opCost (n : ℚ) (pj : ℚ) + opCost ((n / pj : ℕ) : ℚ) (p : ℚ))
    pure (((n / pj % p : ℕ) : ZMod p))

lemma cdecodeV_val (ℓ n : ℕ) : (cdecodeV p ℓ n).val = decodeV p ℓ n := by
  funext j
  simp [cdecodeV, decodeV, cpowN_val]

/-- Decode a word number letter by letter (`pp = p * p` is computed once). -/
def cdecodeW (pp k r : ℕ) : Counted (Fin k → ZMod p × ZMod p) :=
  cvec fun j => do
    let ppj ← cpowN pp j
    tick (opCost (r : ℚ) (ppj : ℚ) + opCost ((r / ppj : ℕ) : ℚ) (pp : ℚ) +
      2 * opCost ((r / ppj % pp : ℕ) : ℚ) (p : ℚ))
    pure (((r / ppj % pp % p : ℕ) : ZMod p), ((r / ppj % pp / p : ℕ) : ZMod p))

lemma cdecodeW_val (k r : ℕ) : (cdecodeW p (p * p) k r).val = decodeW p k r := by
  funext j
  simp [cdecodeW, decodeW, cpowN_val]

/-- Number a vertex in base `p`. Each summand pays for its coordinate
lookup and one `finRange` cell created; `cnsum` pays for visiting it. -/
def cencodeV {ℓ : ℕ} (v : Fin ℓ → ZMod p) : Counted ℕ :=
  cnsum (fun j : Fin ℓ => do
    tick (ℓ + 1)
    let pj ← cpowN p j
    cnat (· * ·) (v j).val pj) (List.finRange ℓ)

lemma cencodeV_val {ℓ : ℕ} (v : Fin ℓ → ZMod p) : (cencodeV p v).val = encodeV p v := by
  simp only [cencodeV, cnsum_val, bind_val, cnat_val, cpowN_val, encodeV]
  rw [← List.ofFn_eq_map, List.sum_ofFn]

/-- The pool index of a vertex: its number modulo the pool size, looked up in the pool. -/
def cidx {m : ℕ} (pl : List (Fin m)) (hpl : 0 < pl.length) {ℓ : ℕ} (v : Fin ℓ → ZMod p) :
    Counted (Fin m) := do
  let e ← cencodeV p v
  tick (opCost (e : ℚ) (pl.length : ℚ))
  cget pl ⟨e % pl.length, Nat.mod_lt _ hpl⟩

lemma cidx_val {m : ℕ} (pl : List (Fin m)) (hpl : 0 < pl.length) {ℓ : ℕ} (v : Fin ℓ → ZMod p) :
    (cidx p pl hpl v).val = pl.get ⟨encodeV p v % pl.length, Nat.mod_lt _ hpl⟩ := by
  simp only [cidx, bind_val, cget_val]
  congr 2
  simp [cencodeV_val]

end Coding

/-! ### The walk phase and the search -/

variable {m t : ℕ}

/-- The enumeration of starts and words for given `p` and `ℓ` (pure). -/
def walkEnum (A : Matrix (Fin m) (Fin t) ℚ) (f : Fin m → ℚ) (u : ℕ) (pl : List (Fin m))
    (hpl : 0 < pl.length) (q ℓ : ℕ) : Option (Fin t → ℚ) :=
  (List.range (q ^ ℓ)).findSome? fun n =>
    (List.range ((q * q) ^ Fintype.card (Fin t))).findSome? fun r =>
      walkCandidate A f u ((fun v => pl.get ⟨encodeV q v % pl.length, Nat.mod_lt _ hpl⟩) ∘
        destinations (curveStep q ℓ) _ (decodeV q ℓ n) (decodeW q _ r))

lemma walkPhase_eq (A : Matrix (Fin m) (Fin t) ℚ) (f : Fin m → ℚ) (u : ℕ) (pl : List (Fin m))
    (hpl : 0 < pl.length) : walkPhase A f u pl hpl = walkEnum A f u pl hpl
      (primeSearch (16 * t ^ 2 * Nat.clog 2 (pl.length + 1)))
      (Nat.clog (primeSearch (16 * t ^ 2 * Nat.clog 2 (pl.length + 1))) pl.length) := rfl

/-- One walk: decode, follow, number, look up, solve and check. -/
noncomputable def cwalkOne (A : Matrix (Fin m) (Fin t) ℚ) (f : Fin m → ℚ) (u : ℕ) (pl : List (Fin m))
    (hpl : 0 < pl.length) (q ℓ pp n r : ℕ) : Counted (Option (Fin t → ℚ)) := do
  let v0 ← cdecodeV q ℓ n
  let w ← cdecodeW q pp (Fintype.card (Fin t)) r
  let path ← cdest (cstep q ℓ) _ v0 w
  let idx ← cvec fun k => do
    tick (Fintype.card (Fin t))
    cidx q pl hpl (path k)
  cwalkCandidate A f u idx

/-- The counted enumeration. -/
noncomputable def cwalkEnum (A : Matrix (Fin m) (Fin t) ℚ) (f : Fin m → ℚ) (u : ℕ) (pl : List (Fin m))
    (hpl : 0 < pl.length) (q ℓ : ℕ) : Counted (Option (Fin t → ℚ)) := do
  let h ← cpowN q ℓ
  let pp ← cnat (· * ·) q q
  let W ← cpowN pp (Fintype.card (Fin t))
  -- Build both ranges once, sharing the word range across initial vertices.
  tick (counterCost h + counterCost W)
  let words := List.range W
  cfindSome (fun n => cfindSome (fun r => cwalkOne A f u pl hpl q ℓ pp n r) words)
    (List.range h)

lemma cwalkEnum_val (A : Matrix (Fin m) (Fin t) ℚ) (f : Fin m → ℚ) (u : ℕ) (pl : List (Fin m))
    (hpl : 0 < pl.length) (q ℓ : ℕ) :
    (cwalkEnum A f u pl hpl q ℓ).val = walkEnum A f u pl hpl q ℓ := by
  simp only [cwalkEnum, bind_val, cnat_val, cpowN_val, cfindSome_val, walkEnum]
  congr 1
  funext n
  congr 1
  funext r
  simp only [cwalkOne, bind_val, cwalkCandidate_val, cvec_val, cidx_val, cdecodeV_val,
    cdecodeW_val, cdest_val _ _ (cstep_val _ _)]
  rfl

/-- The pool length has already been counted and is retained for the index lookups. -/
noncomputable def cwalkPhaseKnown (A : Matrix (Fin m) (Fin t) ℚ) (f : Fin m → ℚ) (u : ℕ)
    (pl : List (Fin m)) (hpl : 0 < pl.length) : Counted (Option (Fin t → ℚ)) := do
  let M1 ← cnat (· + ·) pl.length 1
  let L ← cclog 2 M1
  let t2 ← cpowN t 2
  let a ← cnat (· * ·) 16 t2
  let P0 ← cnat (· * ·) a L
  let p ← cprimeSearch P0
  let ℓ ← cclog p pl.length
  cwalkEnum A f u pl hpl p ℓ

/-- The standalone walk phase includes the initial pool length scan. -/
noncomputable def cwalkPhase (A : Matrix (Fin m) (Fin t) ℚ) (f : Fin m → ℚ) (u : ℕ) (pl : List (Fin m))
    (hpl : 0 < pl.length) : Counted (Option (Fin t → ℚ)) := do
  tick (counterCost pl.length)
  cwalkPhaseKnown A f u pl hpl

lemma primeSearch_two_le (P : ℕ) : 2 ≤ primeSearch P := by
  unfold primeSearch
  cases h : ((List.range (P + 1)).map (P + ·)).find? isPrimeTD with
  | none => rfl
  | some n =>
    simp only [Option.getD_some]
    exact ((isPrimeTD_iff n).mp (List.find?_some h)).two_le

theorem cwalkPhase_val (A : Matrix (Fin m) (Fin t) ℚ) (f : Fin m → ℚ) (u : ℕ) (pl : List (Fin m))
    (hpl : 0 < pl.length) : (cwalkPhase A f u pl hpl).val = walkPhase A f u pl hpl := by
  have hp := primeSearch_two_le (16 * t ^ 2 * Nat.clog 2 (pl.length + 1))
  simp only [cwalkPhase, cwalkPhaseKnown, bind_val, cnat_val, cpowN_val, cclog_val (show 1 < 2 by norm_num),
    cwalkEnum_val, cprimeSearch_val]
  rw [cclog_val (by omega), walkPhase_eq]

/-- The counted fitting search. -/
noncomputable def cfitSearch (A : Matrix (Fin m) (Fin t) ℚ) (f : Fin m → ℚ) (u : ℕ) :
    Counted (Option (Fin t → ℚ)) := do
  let z ← cisZero (t : ℚ)
  if z then do
    let ok ← cpass A f u 0
    pure (if ok then some 0 else none)
  else do
    let pl ← cpoolList A u
    tick (counterCost pl.length)
    tick (opCost ((2 : ℕ) : ℚ) (pl.length : ℚ))
    if h : 2 ≤ pl.length then cwalkPhaseKnown A f u pl (by omega)
    else cfindSome (fun i => cwalkCandidate A f u (fun _ => i)) pl

theorem cfitSearch_val (A : Matrix (Fin m) (Fin t) ℚ) (f : Fin m → ℚ) (u : ℕ) :
    (cfitSearch A f u).val = fitSearch A f u := by
  unfold cfitSearch fitSearch
  simp only [bind_val, cisZero_val, Nat.cast_eq_zero]
  by_cases ht : t = 0
  · simp only [ht, decide_true, ite_true, bind_val, pure_val, cpass_val, decide_eq_true_eq]
  · simp only [ht, decide_false, Bool.false_eq_true, ite_false, bind_val]
    rw [cpoolList_val]
    split
    · simpa only [cwalkPhase, bind_val] using cwalkPhase_val A f u (poolList A u) (by omega)
    · rw [cfindSome_val]
      simp only [cwalkCandidate_val]

end ThresholdCounting.Recover
