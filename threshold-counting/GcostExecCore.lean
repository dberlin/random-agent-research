module

public import MonoClockSolve
import ClockPasses
import ExecutionArithmetic

@[expose] public section

/-!
# A clocked twin of `ProductPanel.execute`

`ProductPanel.ctables` (`Clock2Tables.lean`) and `ProductPanel.CFrac.ctables`
(`MonoClockSolve.lean`) are instrumented twins of `ProductPanel.tables` and
`ProductPanel.solve`, which compute the comparison widths themselves from a family of
rational summands.  `ProjectionGuard.GuardPanel.run` is instead a direct call of
`ProductPanel.execute`: the widths `b` are *fixed in advance* and the summands are already
integer `LocalScore`s obtained by substituting Boolean tables into cleared rational rows.

This file provides the missing twin for that shape of call.  A `CScore` is a family of
integer local scores together with an instrumented program computing one summand on a word,
with a value proof, a per-read charge `cq` and a bound `2 ^ vb` on the summand.  `cexecute`
is the clocked run (scalar parameters, panel roster, supported compression, and finally the
answers of every output word), `cexecute_val` identifies its value with `execute`'s output
list and the original answers on it, and `cexecute_cost_le` bounds its charge by

  `(L + ⌈1/ε⌉ + B)^(18620 · 2^d)`,

the very exponent of `tables_bit_cost`, for any `L` dominating the data of the run.
-/

namespace ThresholdCounting
open Counted Finset

namespace ProductPanel

/-! ### Scalar parameters of one `execute` run

`Clock2Setup.cparams` computes the same quantities, but reads the number of compiled factors
off `termOrder ko js`; `execute` is handed an arbitrary order of the factors, so the length is
taken from that list instead. -/

variable {I K : Type} {A : I → Type} {J : K → Type} {d vb cq : ℕ} {ε : ℚ}

/-- Instrumented scalar parameters from the given widths `ws` and the list `ts` of compiled
factors: the number of boxes, the precision `ε / (4 · #boxes)`, the number of factors, the
local accuracy and the phase precision `log₂ ⌈1/δ⌉ + 1`. -/
def cparamsE {σ : Type} (ts : List σ) (ε : ℚ) (ws : List ℕ) : Counted (ℚ × ℕ) := do
  tick (3 * ws.length + ts.length)
  let cb ← cprodM (fun w => do
    let x ← naddc w 2
    let y ← nmulc 2 x
    nsubc y 1) ws
  let c4 ← cmul 4 cb
  let _ρ ← cdiv ε c4
  let len ← csumN (fun _ => pure 1) ts
  let e8 ← cmul 8 cb
  let l1 ← cadd len 1
  let dn ← cmul e8 l1
  let δ ← cdiv ε dn
  let iδ ← cdiv 1 δ
  let c ← cceil iδ
  let lg ← clog2 c c
  let phaseBits ← naddc lg 1
  pure (_ρ, phaseBits)

/-- Read each width through the original dictionary once. Keep an ordered
local dictionary for both the sampler and the phase computation. -/
def widthStore (ko : Order K) (b : K → ℕ) (price : ℕ) :=
  cmapM (fun i => (⟨(0, b i), price+2⟩ : Counted (ℕ × ℕ))) ko.items

lemma widthStore_val (ko : Order K) (b : K → ℕ) (price : ℕ) :
    (widthStore ko b price).val = ko.items.map fun i => (0,b i) := by
  rw [widthStore, cmapM_val]

lemma widthStore_cost {price X : ℕ} (ko : Order K) (b : K → ℕ) (hX : 2 ≤ X)
    (hk : ko.items.length ≤ X) (hc : price ≤ X^12) :
    (widthStore ko b price).cost ≤ X^60 := by
  refine (cmapM_cost _ _ (c := price+2) (fun _ _ => le_rfl)).trans ?_
  have : Fact (2 ≤ X) := ⟨hX⟩
  have : Fact (1 ≤ 1) := ⟨le_rfl⟩
  have : Pw X 1 ko.items.length 1 0 := ⟨by simpa using hk⟩
  have : Pw X 1 price 12 0 := ⟨by simpa using hc⟩
  exact Pw.bound1 X _ hX (by decide)

variable [Fintype K] [DecidableEq K]

lemma cparamsE_val {σ : Type} (ts : List σ) (ε : ℚ) (ko : Order K) (b : K → ℕ) :
    (cparamsE ts ε (ko.items.map b)).val =
      (precision b ε, phasePrecision (localAccuracy ε (Fintype.card (Box b)) ts.length)) := by
  have hc := cardBox_eq ko b
  have hl : ((ts.map fun _ => (pure 1 : Counted ℕ).val).sum) = ts.length := by simp
  simp only [cparamsE, bind_val, pure_val, cprodM_val, csumN_val, naddc_val, nmulc_val,
    nsubc_val, cmul_val, cdiv_val, cadd_val, List.map_map, Function.comp_def] at hc hl ⊢
  rw [hc, hl, cceil_val, clog2_val _ _ le_rfl]
  refine Prod.ext rfl ?_
  simp only [phasePrecision, localAccuracy]

lemma cparamsE_cost {σ : Type} (ts : List σ) (ε : ℚ) (ko : Order K) (b : K → ℕ) {G : ℕ}
    (hb : ∀ i, 2 * (b i + 2) ≤ 2 ^ G) (hcb : Fintype.card (Box b) ≤ 2 ^ G) (hε : Fits ε G)
    (hlen : ts.length ≤ G) (h1 : 1 ≤ G) :
    (cparamsE ts ε (ko.items.map b)).cost ≤ paramsB ko.items.length ts.length G := by
  have h2 : (2:ℕ) ≤ 2 ^ G := by
    calc (2:ℕ) = 2 ^ 1 := rfl
      _ ≤ 2 ^ G := pow_le_pow_of h1
  have hcbE := cardBox_eq ko b
  let g : ℕ → Counted ℕ := fun w => do
    let x ← naddc w 2
    let y ← nmulc 2 x
    nsubc y 1
  have hg : ∀ w, (g w).val = 2 * (w + 2) - 1 := fun w => rfl
  have c1 : (cprodM g (ko.items.map b)).cost ≤ ko.items.length * (3 * opB G + opB G) := by
    refine (cprodM_cost g _ (c := 3 * opB G) (G := G) (fun w hw => ?_) (fun w hw => ?_)
      (fun w hw => ?_) ?_).trans (by rw [List.length_map])
    · obtain ⟨i, _, rfl⟩ := List.mem_map.mp hw
      have := hb i
      have e1 := opCost_nat (x := b i) (y := 2) (G := G) (by omega) h2
      have e2 := opCost_nat (x := 2) (y := b i + 2) (G := G) h2 (by omega)
      have e3 := opCost_nat (x := 2 * (b i + 2)) (y := 1) (G := G) this (by omega)
      simp only [g, bind_cost, naddc_cost, nmulc_cost, nsubc_cost, naddc_val, nmulc_val]
      omega
    · rw [hg]; omega
    · obtain ⟨i, _, rfl⟩ := List.mem_map.mp hw
      rw [hg]; have := hb i; omega
    · simp only [hg]; rw [hcbE]; exact hcb
  have hcbv : (cprodM g (ko.items.map b)).val = Fintype.card (Box b) := by
    rw [cprodM_val]; simp only [hg]; exact hcbE
  have c2 : (csumN (fun _ => (pure 1 : Counted ℕ)) ts).cost ≤ ts.length * (0 + opB G) := by
    refine csumN_cost _ _ (fun _ _ => le_rfl) ?_
    simp only [pure_val, List.map_const', List.sum_replicate, smul_eq_mul, mul_one]
    exact hlen.trans (le_two_pow_self G)
  have hlv : (csumN (fun _ => (pure 1 : Counted ℕ)) ts).val = ts.length := by simp
  set cb := Fintype.card (Box b)
  set len := ts.length
  have fcb : Fits (cb : ℚ) G := Fits.nat hcb
  have f4 : Fits (4 : ℚ) 4 := fits_lit4
  have f8 : Fits (8 : ℚ) 3 := by simpa using Fits.nat (k := 8) (n := 3) (by decide)
  have fl : Fits (len : ℚ) G := Fits.natLe hlen
  have fc4 := f4.mul fcb
  have fρ := hε.div fc4
  have fe8 := f8.mul fcb
  have fl1 := fl.add Fits.one
  have fdn := fe8.mul fl1
  have fδ := hε.div fdn
  have fiδ := Fits.one.div fδ
  have k1 := opCost_le' f4 fcb (G := (3 * G + 5)) (by omega) (by omega)
  have k2 := opCost_le' hε fc4 (G := (3 * G + 5)) (by omega) (by omega)
  have k3 := opCost_le' f8 fcb (G := (3 * G + 5)) (by omega) (by omega)
  have k4 := opCost_le' fl Fits.one (G := (3 * G + 5)) (by omega) (by omega)
  have k5 := opCost_le' fe8 fl1 (G := (3 * G + 5)) (by omega) (by omega)
  have k6 := opCost_le' hε fdn (G := (3 * G + 5)) (by omega) (by omega)
  have k7 := opCost_le' Fits.one fδ (G := (3 * G + 5)) (by omega) (by omega)
  have k8 := cceil_cost_le (fiδ.mono (show 0 + (G + (3 + G + (G + 0 + 1))) ≤ (3 * G + 5) by omega))
  have hc : ⌈(1 : ℚ) / (ε / (8 * cb * (len + 1)))⌉₊ ≤ 2 ^ ((3 * G + 5) + 1) := by
    have ha := fiδ.abs_le
    have hle : (1 : ℚ) / (ε / (8 * cb * (len + 1))) ≤ 2 ^ ((3 * G + 5)) := by
      refine (le_abs_self _).trans (ha.trans ?_)
      exact pow_le_pow_right₀ (by norm_num) (by omega)
    have := Nat.ceil_le_floor_add_one ((1 : ℚ) / (ε / (8 * cb * (len + 1))))
    have h3 : ⌈(1 : ℚ) / (ε / (8 * cb * (len + 1)))⌉₊ ≤ 2 ^ (3 * G + 5) + 1 := by
      rw [Nat.ceil_le]; push_cast
      linarith
    have : 2 ^ (3 * G + 5) + 1 ≤ 2 ^ ((3 * G + 5) + 1) := by
      rw [pow_succ 2 (3 * G + 5)]; have := Nat.one_le_two_pow (n := (3 * G + 5)); omega
    omega
  have k9 := clog2_cost (⌈(1 : ℚ) / (ε / (8 * cb * (len + 1)))⌉₊)
    (⌈(1 : ℚ) / (ε / (8 * cb * (len + 1)))⌉₊) hc
  have hlog : Nat.log 2 ⌈(1 : ℚ) / (ε / (8 * cb * (len + 1)))⌉₊ ≤ (3 * G + 5) + 1 := by
    have := Nat.log_mono_right (b := 2) hc
    rwa [Nat.log_pow (by decide)] at this
  simp only [cparamsE, bind_cost, pure_cost, cmul_cost, cdiv_cost, cadd_cost, cmul_val,
    cdiv_val, cadd_val, cceil_val, tick_cost, List.length_map, naddc_cost]
  change 3 * ko.items.length + ts.length + ((cprodM g (ko.items.map b)).cost + _) ≤ _
  rw [hcbv, hlv, clog2_val _ _ le_rfl]
  have k10 : (Nat.log 2 ⌈(1 : ℚ) / (ε / (8 * cb * (len + 1)))⌉₊ + 1) *
      (3 * opB ((3 * G + 5) + 1)) ≤ (3 * G + 7) * (3 * opB (3 * G + 6)) :=
    Nat.mul_le_mul_right _ (by omega)
  have k11 : opB ((3 * G + 5) + 1) = opB (3 * G + 6) := rfl
  rw [k11] at k9 k10
  have k12 : opB (3 * G + 5) = (4 * (3 * G + 5) + 5) ^ 2 := rfl
  have k13 := opCost_nat (hlog.trans (Nat.lt_two_pow_self (n := 3 * G + 6)).le)
    (Nat.one_le_two_pow (n := 3 * G + 6))
  simp only [one_div] at k9 k10 k7 k8 k13 ⊢
  unfold paramsB
  omega

/-! ### Instrumented integer summands -/

/-- An instrumented presentation of a family of integer local scores: the scores themselves,
an instrumented program evaluating one summand on a word with a value proof, a per-read
charge `cq`, and a bound `2 ^ vb` on the absolute value of a summand. -/
structure CScore {I K : Type} (A : I → Type) (d : ℕ) (J : K → Type) (vb cq : ℕ) where
  /-- The integer summands themselves. -/
  score : ∀ i, J i → LocalScore A d
  /-- Retrieval of the actual support used by phase compilation. -/
  cscope : ∀ i, J i → Counted (Finset I)
  scope_val : ∀ i j, (cscope i j).val = (score i j).scope
  scope_cost : ∀ i j, (cscope i j).cost ≤ cq
  /-- Upper price of retrieving one supplied width before compacting it. -/
  widthPrice : ℕ
  width_le : widthPrice ≤ cq
  /-- Instrumented evaluation of one summand on a word. -/
  cval : ∀ i, J i → Word A → Counted ℤ
  val_val : ∀ i j x, (cval i j x).val = (score i j).value x
  val_cost : ∀ i j x, (cval i j x).cost ≤ cq
  val_abs : ∀ i j x, ((score i j).value x).natAbs ≤ 2 ^ vb

namespace CScore

variable (G : CScore A d J vb cq)

/-- Load and retain the supports before making any phase tests. -/
def loadScopes (t : Order (Σ i, J i)) :=
  cmapM (fun r : Σ i, J i => do
    tick 1
    let s ← G.cscope r.1 r.2
    pure (r, s)) t.items

omit [Fintype K] [DecidableEq K] in
lemma loadScopes_val (t : Order (Σ i, J i)) :
    (G.loadScopes t).val = t.items.map fun r => (r, (G.score r.1 r.2).scope) := by
  simp only [loadScopes, cmapM_val, bind_val, pure_val, G.scope_val]

omit [Fintype K] [DecidableEq K] in
lemma loadScopes_cost (t : Order (Σ i, J i)) :
    (G.loadScopes t).cost ≤ t.items.length * ((1+cq)+1) := by
  apply cmapM_cost
  intro r _
  simp only [bind_cost, pure_cost, Nat.add_zero, tick_cost]
  exact Nat.add_le_add_left (G.scope_cost _ _) _


variable [∀ i, Fintype (J i)]

/-- The summand reads in the shape `ccompile` expects. -/
def cvalS (r : Σ i, J i) (x : Word A) : Counted ℤ := G.cval r.1 r.2 x

omit [Fintype K] [DecidableEq K] [(i : K) → Fintype (J i)] in
lemma cvalS_val (r : Σ i, J i) (x : Word A) :
    (G.cvalS r x).val = (G.score r.1 r.2).value x := G.val_val _ _ _

omit [Fintype K] [DecidableEq K] [(i : K) → Fintype (J i)] in
lemma cvalS_cost (r : Σ i, J i) (x : Word A) : (G.cvalS r x).cost ≤ cq := G.val_cost _ _ _

omit [Fintype K] [DecidableEq K] [(i : K) → Fintype (J i)] in
lemma cvalS_abs (r : Σ i, J i) (x : Word A) : (G.cvalS r x).val.natAbs ≤ 2 ^ vb := by
  rw [G.cvalS_val]; exact G.val_abs _ _ _

/-- The rational value of one summand (the integer, read once). -/
def cvalQ (i : K) (j : J i) (x : Word A) : Counted ℚ := do
  tick 1
  let z ← G.cval i j x
  pure ((z : ℚ))

omit [Fintype K] [DecidableEq K] [(i : K) → Fintype (J i)] in
lemma cvalQ_val (i : K) (j : J i) (x : Word A) :
    (G.cvalQ i j x).val = (((G.score i j).value x : ℤ) : ℚ) := by
  simp only [cvalQ, bind_val, pure_val, G.val_val]

omit [Fintype K] [DecidableEq K] [(i : K) → Fintype (J i)] in
lemma cvalQ_cost (i : K) (j : J i) (x : Word A) : (G.cvalQ i j x).cost ≤ 1 + cq := by
  simp only [cvalQ, bind_cost, tick_cost, pure_cost, Nat.add_zero]
  exact Nat.add_le_add_left (G.val_cost i j x) 1

variable [Fintype I] [DecidableEq I] [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)]

/-- One original answer `0 ≤ ∑ j, score i j` on a word. -/
def canswer (js : ∀ i, Order (J i)) (x : Word A) (i : K) : Counted Bool := do
  let s ← csum (fun j => G.cvalQ i j x) (js i).items
  cle 0 s

omit [Fintype K] [DecidableEq K] [Fintype I] [DecidableEq I] [(i : I) → Fintype (A i)] [∀ (i : I), Nonempty (A i)] in
lemma canswer_val (js : ∀ i, Order (J i)) (x : Word A) (i : K) :
    (G.canswer js x i).val = answers (scores G.score x) i := by
  have h : ((js i).items.map fun j => (((G.score i j).value x : ℤ) : ℚ)).sum =
      ((scores G.score x i : ℤ) : ℚ) := by
    rw [Order.sum_eq, scores]
    push_cast
    rfl
  simp only [canswer, bind_val, cle_val, csum_val, G.cvalQ_val, h, answers]
  exact decide_eq_decide.mpr (by exact_mod_cast Iff.rfl)

/-- Charge of one final answer. -/
abbrev eansB (vb cq lj : ℕ) : ℕ := sumB lj (1 + cq) vb + opB ((vb + 1) * lj)

omit [Fintype K] [DecidableEq K] [(i : K) → Fintype (J i)] [Fintype I] [DecidableEq I] [(i : I) → Fintype (A i)] [∀ (i : I), Nonempty (A i)] in
lemma canswer_cost {lj : ℕ} (js : ∀ i, Order (J i)) (hl : ∀ i, (js i).items.length ≤ lj)
    (x : Word A) (i : K) : (G.canswer js x i).cost ≤ eansB vb cq lj := by
  have hc : ∀ j ∈ (js i).items, (G.cvalQ i j x).cost ≤ 1 + cq := fun j _ => G.cvalQ_cost i j x
  have hs : ∀ j ∈ (js i).items, Fits (G.cvalQ i j x).val vb := fun j _ => by
    rw [G.cvalQ_val]; exact Fits.int (G.val_abs i j x)
  have c1 := csum_cost' _ _ (hl i) hc hs
  have f1 := csum_fits' _ _ (hl i) hs
  have c2 : opCost 0 (csum (fun j => G.cvalQ i j x) (js i).items).val ≤ opB ((vb + 1) * lj) :=
    opCost_fits Fits.zero f1
  simp only [canswer, bind_cost, cle_cost]
  unfold eansB
  omega

/-! ### The clocked run -/

section run
variable [∀ i, DecidableEq (A i)]
variable (w : ∀ i, A i → ℚ) (letters : ∀ i, Roster (A i)) (io : Order I)
    (ko : Order K) (terms : Order (Σ i, J i)) (js : ∀ i, Order (J i)) (b : K → ℕ) (he : 0 < ε)

/-- Number of output words of `execute`. -/
abbrev ecount (io : Order I) (ko : Order K) (b : K → ℕ) (he : 0 < ε) : ℕ :=
  count io.items.length (panelRoster ko b he).items.length (precision b ε)

/-- The compiled, instrumented panel tests. -/
abbrev ctests (ko : Order K) (terms : Order (Σ i, J i)) (ε : ℚ) (b : K → ℕ)
    (u : Tests b ε) : CTest A :=
  ccompile ko terms ε G.score G.cvalS u

/-- **The instrumented twin of `ProductPanel.execute`**: the scalar parameters, the panel
roster, the supported compression, and finally the original answers on every output word. -/
def cexecute : SizedRun (ecount io ko b he) ((Fin (ecount io ko b he) → Word A) ×
    (Fin (ecount io ko b he) → K → Bool)) :=
  let ws := widthStore ko b G.widthPrice
  let data := scales ko ws.val
  let widths := fun i => (data i).2
  have eq : widths = b := by
    unfold widths data ws
    rw [widthStore_val, scales_map]
  let params := cparamsE terms.items ε (ws.val.map Prod.snd)
  let rows := croster ko widths he
  let loaded := G.loadScopes terms
  let panel := measuredPanel w letters io ko terms b he G.score G.cvalS
    loaded.val (G.loadScopes_val terms) widths eq params.val rows.val (croster_val ko widths he)
    (by simp only [params, ws, widthStore_val, List.map_map, Function.comp_def, cparamsE_val])
  let run : Counted ((Fin (ecount io ko b he) → Word A) ×
      (Fin (ecount io ko b he) → K → Bool)) := do
    tick (ws.cost + loaded.cost)
    tick params.cost
    tick rows.cost
    let D ← panel.toCounted
    let bits ← panel.answers ko D (G.canswer js)
    pure (D, bits)
  ⟨run, panel.size, panel.size_eq⟩

omit [(i : I) → Fintype (A i)] [∀ (i : I), Nonempty (A i)] in
theorem cexecute_val :
    (G.cexecute w letters io ko terms js b he).val.1 =
      (execute w letters io ko terms b he G.score).1 ∧
    ∀ j i, (G.cexecute w letters io ko terms js b he).val.2 j i =
      answers (scores G.score ((execute w letters io ko terms b he G.score).1 j)) i := by
  have h : (G.cexecute w letters io ko terms js b he).val.1 =
      (execute w letters io ko terms b he G.score).1 := by
    simp only [cexecute, bind_val, pure_val, measuredPanel_eq, csupported_val]
    have e : (fun u => erase (G.ctests ko terms ε b u)) = compile ko terms ε G.score :=
      funext fun u => ccompile_erase ko terms ε _ _ (fun r x => G.cvalS_val r x) u
    rw [e]
    rfl
  refine ⟨h, fun j i => ?_⟩
  rw [← h]
  simp only [cexecute, bind_val, pure_val, SizedRun.answers_val, G.canswer_val]

omit [(i : K) → Fintype (J i)] [(i : I) → Fintype (A i)] [∀ (i : I), Nonempty (A i)] in
/-- The cost of `cexecute`, split into its parts. -/
lemma cexecute_cost :
    (G.cexecute w letters io ko terms js b he).cost =
      ((widthStore ko b G.widthPrice).cost + (G.loadScopes terms).cost) +
      ((cparamsE terms.items ε (ko.items.map b)).cost +
      ((croster ko b he).cost +
      ((csupported w letters io d (precision b ε) (precision_pos b he)
        (panelRoster ko b he) (G.ctests ko terms ε b)).cost +
      (SizedRun.storeReads (ecount io ko b he) + ((List.finRange (ecount io ko b he)).map fun j =>
        2 + (ko.items.map fun i => (G.canswer js
          ((csupported w letters io d (precision b ε) (precision_pos b he)
            (panelRoster ko b he) (G.ctests ko terms ε b)).val j) i).cost
            + 2).sum).sum)))) := by
  have roster : (croster ko (fun i => (scales ko (widthStore ko b G.widthPrice).val i).2) he).cost =
      (croster ko b he).cost := by
    apply congrArg (fun z : K → ℕ => (croster ko z he).cost)
    rw [widthStore_val, scales_map]
  simp only [cexecute, bind_cost, tick_cost, pure_cost, Nat.add_zero, SizedRun.answers_cost,
    measuredPanel_eq, roster, widthStore_val, List.map_map, Function.comp_def]

end run

/-! ### The closed cost -/

section cost
variable [∀ i, DecidableEq (A i)]
variable (w : ∀ i, A i → ℚ) (letters : ∀ i, Roster (A i)) (io : Order I)
    (ko : Order K) (terms : Order (Σ i, J i)) (js : ∀ i, Order (J i)) (b : K → ℕ) (he : 0 < ε)

/-- All polynomial bounds used in the cost theorem, in one place; the twin of
`ClockTheorem1.final_poly` for a run of `execute` with the widths supplied. -/
lemma exec_poly (X n L kk len S vb E B sε cB p h rc K' Q' lj Dr cq : ℕ) (hX : 2 ≤ X)
    (hn : n ≤ X) (hL : L ≤ X) (hkk : kk ≤ X) (hlen : len ≤ X) (hlj : lj ≤ X)
    (hS : S ≤ X^2) (hvb : vb ≤ X^2) (hE : E ≤ X) (hB : B ≤ X) (hsε : sε ≤ X)
    (hcq : cq ≤ X^12)
    (hcB : cB ≤ B^2) (hp : p ≤ 8*B^2*(len+1)*E+1) (hh : h ≤ Dr) (hrc : rc ≤ 4*B^2*E)
    (hK : K' ≤ 4*(S+1)*(8*B^8*E)) (hQ : Q' ≤ 32*(8*B^8*E)^2)
    (hDr : Dr ≤ B^2 * ((4*(S+1)*(8*B^8*E)) *
      (32*((4*(S+1)*(8*B^8*E))+1)^2 * (32*(8*B^8*E)^2)))) :
    32 * (n+1)^2 * (h+1) * rc ≤ X^133 ∧
    phaseEvalB kk S cq vb p + n * repB n L L ≤ X^133 ∧
    pinB n + (phaseR S vb p + 3)^2 ≤ X^133 ∧
    sε + (4 + cB) ≤ X^133 ∧
    kk + 1 ≤ X^60 ∧
    paramsB kk len (sε + B^2 + len + S + 3) ≤ X^60 ∧
    rosterB2 kk S B Dr K' Q' (sε + B^2 + S + kk + 1)
      (S + 32 * (K'+1)^2 + Q' + K' + 1) ≤ X^256 ∧
    2 + kk * (eansB vb cq lj + 2) ≤ X^30 := by
  have prec := PhaseArithmetic.precision hX hlen hB hE hp
  obtain ⟨u₁,u₄,u₆,u₇⟩ := RosterArithmetic.common hX hn hkk hlen hS hE hB hsε hcB hh hrc hK hQ hDr
  obtain ⟨u₂,u₃,u₅,u₈⟩ := ExecutionArithmetic.scores hX hn hL hkk hlj hS hvb hcq prec
  exact ⟨u₁,u₂,u₃,u₄,u₅,u₆,u₇,u₈⟩

omit [(i : K) → Fintype (J i)] [(i : I) → Fintype (A i)] [∀ (i : I), Nonempty (A i)] in
/-- **The bit cost of the clocked `execute`**: for any `L` dominating the data of the run,
the charge is at most `(L + ⌈1/ε⌉ + B)^(18620 · 2^d)`, where `B = PanelCost.size b` is the
product of the width bounds of the integer scores. -/
theorem cexecute_cost_le (L : ℕ) (hL2 : 2 ≤ L) (hcard : Fintype.card I ≤ L)
    (hko : ko.items.length ≤ L) (hlet : ∀ i, (letters i).items.length ≤ L)
    (hwt : ∀ i x, scalarBits (w i x) ≤ L) (hjs : ∀ i, (js i).items.length ≤ L)
    (hlen : terms.items.length ≤ L) (heps : scalarBits ε ≤ L)
    (hS : (∑ i, b i) ≤ L^2) (hvb : vb ≤ L^2) (hcq : cq ≤ L^12) :
    (G.cexecute w letters io ko terms js b he).cost ≤
      (L + ⌈1/ε⌉₊ + PanelCost.size b) ^ (18620 * 2^d) := by
  rw [one_div]
  set X := L + ⌈ε⁻¹⌉₊ + PanelCost.size b with hXdef
  have hX : 2 ≤ X := by omega
  have hLX : L ≤ X := by omega
  have hLsq : L^2 ≤ X^2 := Nat.pow_le_pow_left hLX 2
  have hvbX : vb ≤ X^2 := hvb.trans hLsq
  have hSX : (∑ i, b i) ≤ X^2 := hS.trans hLsq
  have hcqX : cq ≤ X^12 := hcq.trans (Nat.pow_le_pow_left hLX 12)
  have hcB : Fintype.card (Box b) ≤ (PanelCost.size b)^2 := (panel_parameters b).2.1
  have hceil : ε⁻¹ ≤ ((⌈ε⁻¹⌉₊ : ℕ) : ℚ) := Nat.le_ceil _
  have hrc : ⌈1 / precision b ε⌉₊ ≤ 4 * (PanelCost.size b)^2 * ⌈ε⁻¹⌉₊ := by
    have := ceil_scaled_le (m := 4) hcB hceil he
    simpa [precision] using this
  have hp : phasePrecision (localAccuracy ε (Fintype.card (Box b)) terms.items.length) ≤
      8 * (PanelCost.size b)^2 * (terms.items.length + 1) * ⌈ε⁻¹⌉₊ + 1 := by
    unfold phasePrecision
    refine Nat.add_le_add_right ((Nat.log_le_self _ _).trans ?_) 1
    have hc2 : Fintype.card (Box b) * (terms.items.length + 1) ≤
        (PanelCost.size b)^2 * (terms.items.length + 1) := Nat.mul_le_mul_right _ hcB
    have h := ceil_scaled_le (m := 8) hc2 hceil he
    have e : localAccuracy ε (Fintype.card (Box b)) terms.items.length =
        ε / (((8 : ℕ) : ℚ) * ((Fintype.card (Box b) * (terms.items.length + 1) : ℕ) : ℚ)) := by
      unfold localAccuracy; push_cast; ring
    rw [e]
    exact h.trans_eq (by ring)
  obtain ⟨p1, p2, p3, p4, p5, p5', p6, p7⟩ := exec_poly X (Fintype.card I) L ko.items.length
    terms.items.length (∑ i, b i) vb ⌈ε⁻¹⌉₊ (PanelCost.size b)
    (scalarBits ε) (Fintype.card (Box b))
    (phasePrecision (localAccuracy ε (Fintype.card (Box b)) terms.items.length))
    (panelRoster ko b he).items.length ⌈1 / precision b ε⌉₊
    (rosterPrimes b ε) (rosterShifts b ε) L
    (PanelCost.draws (∑ i, b i) (PanelCost.size b) ⌈ε⁻¹⌉₊) cq hX
    (hcard.trans hLX) hLX (hko.trans hLX) (hlen.trans hLX) hLX hSX hvbX (by omega) (by omega)
    (heps.trans hLX) hcqX hcB hp (PanelCost.enumeration ko b he).2 hrc
    (rosterPrimes_le b he) (rosterShifts_le b he) le_rfl
  have hW : ∀ i x, Fits (w i x) L := fun i x => Fits.ofBits (hwt i x)
  have hXL : L ≤ X^133 := hLX.trans (Nat.le_self_pow (by decide) X)
  have hRle : phaseR (∑ i, b i) vb
      (phasePrecision (localAccuracy ε (Fintype.card (Box b)) terms.items.length)) ≤ X^133 :=
    (le_sq_add3 _).trans ((Nat.le_add_left _ _).trans p3)
  have hρ : Fits (precision b ε) (scalarBits ε + (4 + Fintype.card (Box b))) :=
    (Fits.ofBits le_rfl).div (fits_lit4.mul (Fits.natSelf _))
  have hT : 32 * (Fintype.card I + 1)^2 * ((panelRoster ko b he).items.length + 1) *
      ⌈1 / precision b ε⌉₊ ≤ X^133 := p1
  have csup := csupported_cost w letters io hW hlet d (X^133) (precision b ε)
    (precision_pos b he) (panelRoster ko b he) (G.ctests ko terms ε b)
    terms.items.length _ _
    (fun u => ccompile_bdd ko terms ε G.score G.cvalS
      (fun r x => G.cvalS_cost r x) (fun r x => G.cvalS_abs r x) u)
    hρ hT hXL ((hlen.trans hLX).trans (Nat.le_self_pow (by decide) X)) p2 hRle hXL p4 p3
  have hcount : ecount io ko b he ≤ (X^133)^2 :=
    count_le_T (precision_pos b he) io.length.le hT
  have heval : ((List.finRange (ecount io ko b he)).map fun j =>
      2 + (ko.items.map fun i => (G.canswer js
        ((csupported w letters io d (precision b ε) (precision_pos b he)
          (panelRoster ko b he) (G.ctests ko terms ε b)).val j) i).cost + 2).sum).sum ≤
      (X^133)^2 * X^32 := by
    refine (List.sum_map_le_mul _ _ (c := 2 + ko.items.length * (eansB vb cq L + 2)) fun j _ =>
      Nat.add_le_add le_rfl (List.sum_map_le_mul _ _ fun i _ =>
        Nat.add_le_add_right (G.canswer_cost js hjs _ i) 2)).trans ?_
    rw [List.length_finRange]
    exact Nat.mul_le_mul hcount (p7.trans (Nat.pow_le_pow_right (by omega) (by decide)))
  have hread := widthStore_cost ko b hX (hko.trans hLX) (G.width_le.trans hcqX)
  set B := PanelCost.size b with hBdef
  set S := ∑ i, b i with hSdef
  have hwS : ∀ i, b i ≤ S := fun i =>
    single_le_sum (f := b) (fun _ _ => Nat.zero_le _) (mem_univ i)
  have hcB2 : Fintype.card (Box b) ≤ 2 ^ (B^2) := hcB.trans (le_two_pow_self _)
  have two_mul_le : ∀ m : ℕ, 2 * (m + 1) ≤ 2 ^ (m + 1) := fun m => by
    have := Nat.lt_two_pow_self (n := m); rw [pow_succ]; omega
  have hparams := (cparamsE_cost terms.items ε ko b
    (G := scalarBits ε + B^2 + terms.items.length + S + 3)
    (fun i => (two_mul_le (b i + 1)).trans (pow_le_pow_of (by have := hwS i; omega)))
    (hcB2.trans (pow_le_pow_of (by omega))) (Fits.ofBits (by omega)) (by omega)
    (by omega)).trans p5'
  have hroster := (croster_cost ko b he
    (G := scalarBits ε + B^2 + S + ko.items.length + 1)
    (by omega) (by omega) (hcB2.trans (pow_le_pow_of (by omega)))
    (Fits.ofBits (by omega))).trans p6
  have hscope := (G.loadScopes_cost terms).trans (scope_pass_poly hX (hlen.trans hLX) hcqX)
  have hload := SizedRun.storeReads_poly hX hcount
  have hstore := SizedRun.storeReads_poly (m := (X^133)^2) hX le_rfl
  have hfin := mono_arith X d hX
  rw [G.cexecute_cost]
  exact ClockTotals.passes hread hscope hparams hroster csup hstore hload heval hfin

omit [(i : K) → Fintype (J i)] in
/-- The number of output words is at most `(L + ⌈1/ε⌉ + B)^266`. -/
theorem ecount_le (L : ℕ) (hL2 : 2 ≤ L) (hcard : Fintype.card I ≤ L)
    (hko : ko.items.length ≤ L) (hlen : terms.items.length ≤ L)
    (heps : scalarBits ε ≤ L) (hS : (∑ i, b i) ≤ L^2) (hvb : vb ≤ L^2) (hcq : cq ≤ L^12) :
    ecount io ko b he ≤ (L + ⌈1/ε⌉₊ + PanelCost.size b) ^ 266 := by
  rw [one_div]
  set X := L + ⌈ε⁻¹⌉₊ + PanelCost.size b with hXdef
  have hX : 2 ≤ X := by omega
  have hLX : L ≤ X := by omega
  have hLsq : L^2 ≤ X^2 := Nat.pow_le_pow_left hLX 2
  have hvbX : vb ≤ X^2 := hvb.trans hLsq
  have hSX : (∑ i, b i) ≤ X^2 := hS.trans hLsq
  have hcqX : cq ≤ X^12 := hcq.trans (Nat.pow_le_pow_left hLX 12)
  have hcB : Fintype.card (Box b) ≤ (PanelCost.size b)^2 := (panel_parameters b).2.1
  have hceil : ε⁻¹ ≤ ((⌈ε⁻¹⌉₊ : ℕ) : ℚ) := Nat.le_ceil _
  have hrc : ⌈1 / precision b ε⌉₊ ≤ 4 * (PanelCost.size b)^2 * ⌈ε⁻¹⌉₊ := by
    have := ceil_scaled_le (m := 4) hcB hceil he
    simpa [precision] using this
  have hp : phasePrecision (localAccuracy ε (Fintype.card (Box b)) terms.items.length) ≤
      8 * (PanelCost.size b)^2 * (terms.items.length + 1) * ⌈ε⁻¹⌉₊ + 1 := by
    unfold phasePrecision
    refine Nat.add_le_add_right ((Nat.log_le_self _ _).trans ?_) 1
    have hc2 : Fintype.card (Box b) * (terms.items.length + 1) ≤
        (PanelCost.size b)^2 * (terms.items.length + 1) := Nat.mul_le_mul_right _ hcB
    have h := ceil_scaled_le (m := 8) hc2 hceil he
    have e : localAccuracy ε (Fintype.card (Box b)) terms.items.length =
        ε / (((8 : ℕ) : ℚ) * ((Fintype.card (Box b) * (terms.items.length + 1) : ℕ) : ℚ)) := by
      unfold localAccuracy; push_cast; ring
    rw [e]
    exact h.trans_eq (by ring)
  obtain ⟨p1, -, -, -, -, -, -, -⟩ := exec_poly X (Fintype.card I) L ko.items.length
    terms.items.length (∑ i, b i) vb ⌈ε⁻¹⌉₊ (PanelCost.size b)
    (scalarBits ε) (Fintype.card (Box b))
    (phasePrecision (localAccuracy ε (Fintype.card (Box b)) terms.items.length))
    (panelRoster ko b he).items.length ⌈1 / precision b ε⌉₊
    (rosterPrimes b ε) (rosterShifts b ε) L
    (PanelCost.draws (∑ i, b i) (PanelCost.size b) ⌈ε⁻¹⌉₊) cq hX
    (hcard.trans hLX) hLX (hko.trans hLX) (hlen.trans hLX) hLX hSX hvbX (by omega) (by omega)
    (heps.trans hLX) hcqX hcB hp (PanelCost.enumeration ko b he).2 hrc
    (rosterPrimes_le b he) (rosterShifts_le b he) le_rfl
  exact (count_le_T (precision_pos b he) io.length.le p1).trans_eq (by rw [← pow_mul])

end cost

end CScore
end ProductPanel
end ThresholdCounting
