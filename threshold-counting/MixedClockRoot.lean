module

public import MixedRotations
public import ClockFeed
public import MixedClockCost
public import ClockTheorem1

@[expose] public section

/-!
# The instrumented algorithm of Theorem 6

`cmixed` runs the normalization twin `cprep`, the instrumented roster (`croster`) and scalar
parameters (`cparams`) of Theorem 1, and then the instrumented recursive selection `cmSel` on the
root tests, stored as `troot`. The root phases are evaluated by `reval`: the mixed-radix digit and
the rational frequency exactly as in Theorem 1 (`cslot`, `cfreq`), times the integer summand
(`cval`: a table entry read at its row and scaled, or the looked-up constant).

* `cmixed_val`: the value is exactly `mixedList` of `MixedMain`.
-/


namespace ThresholdCounting.Mixed
open Counted Finset ParityScope ProductPanel

namespace MixedInput
variable {I K : Type} [Fintype I] [DecidableEq I] [Fintype K] [DecidableEq K]
  {J : K → Type} [∀ i, Fintype (J i)] {d : ℕ} (P : MixedInput I K J d)

/-- Instrumented integer summand `(score i oj).value y`. -/
def cvalFrom (den : K → ℕ) (ct : K → ℤ) (i : K) : Option (J i) → Bits I → Counted ℤ
  | none, _ => do
    tick (Fintype.card K)
    pure (ct i)
  | some j, y => do
    let a := (P.tab i j).entry fun k => y k
    tick (Fintype.card K + Fintype.card (∀ _ : (P.tab i j).scope, Bool) + scalarBits a)
    cscale a (den i)

def cval := P.cvalFrom P.den P.constant

omit [Fintype I] [DecidableEq K] in
lemma cval_val (i : K) (oj : Option (J i)) (y : Bits I) :
    (P.cval i oj y).val = (P.score i oj).value y := by
  cases oj with
  | none => rfl
  | some j =>
    let t := P.tab i j
    let r : ∀ _ : t.scope, Bool := fun k => y k
    have hd : (t.entry r).den ∣ t.den := dvd_prod_of_mem (fun a => (t.entry a).den) (mem_univ r)
    change scale (t.entry r) (P.den i) = (P.tabScore i j).value y
    apply Int.cast_injective (α := ℚ)
    exact (scale_cast (hd.trans (P.tab_dvd i j))).trans (P.tabScore_cast i j y).symm

variable (ko : Order K) (ε : ℚ)

/-- Instrumented root phase: digit, frequency, summand, product. -/
def revalFrom (den : K → ℕ) (ct : K → ℤ) (b : K → ℕ) (u : Tests b ε) : (Σ i, Option (J i)) → Bits I → Counted ℚ
  | ⟨i, oj⟩, y => do
    let s ← cslot u.1 ko.items (u.2.val : ℕ) i
    tick (phaseReads ko.items.length (b i))
    let fq ← cfreq (u.1 i) s
    let v ← P.cvalFrom den ct i oj y
    cmul fq v

def reval := P.revalFrom ko ε P.den P.constant (P.width ko)

omit [Fintype I] in
lemma reval_val (u : Tests (P.width ko) ε) (j : Σ i, Option (J i)) (y : Bits I) :
    (P.reval ko ε u j y).val = ((P.tests ko ε u).tab j).angle y := by
  obtain ⟨i, oj⟩ := j
  simp only [reval, revalFrom, bind_val, tick, cmul_val, cfreq_val, cslot_val,
    show P.cvalFrom P.den P.constant = P.cval from rfl, cval_val]
  rfl

omit [Fintype I] [Fintype K] [DecidableEq K] [(i : K) → Fintype (J i)] in
private lemma stored_items {T : Type} (r : Roster T) (l : List T) (h : l = r.items) :
    stored r l h = r := by
  subst l; cases r; rfl

def testedRoster (b : K → ℕ) {ε : ℚ} (he : 0 < ε) : Counted (Roster (Tests b ε)) :=
  let rows := croster ko b he
  ⟨stored (panelRoster ko b he) rows.val (croster_val ko b he), rows.cost⟩

omit [∀ i, Fintype (J i)] in
lemma testedRoster_val (b : K → ℕ) {ε : ℚ} (he : 0 < ε) :
    (testedRoster ko b he).val = panelRoster ko b he :=
  stored_items (panelRoster ko b he) (croster ko b he).val (croster_val ko b he)

def testedPrecision (js : ∀ i, Order (J i)) (b : K → ℕ) {ε : ℚ} (he : 0 < ε) :
    Counted {ρ : ℚ // 0 < ρ} :=
  let a := cparams ko js ε (ko.items.map b)
  ⟨⟨a.val.1, by unfold a; rw [cparams_val]; exact precision_pos _ he⟩, a.cost⟩

omit [∀ i, Fintype (J i)] in
lemma testedPrecision_val (js : ∀ i, Order (J i)) (b : K → ℕ) {ε : ℚ} (he : 0 < ε) :
    (testedPrecision ko js b he).val = ⟨precision b ε, precision_pos _ he⟩ :=
  Subtype.ext (congrArg Prod.fst (cparams_val ko js ε b))

omit [Fintype I] [DecidableEq K] in
private lemma flagged (q : ℕ) :
    (univ.filter fun a => (P.reference ko q).free a) = P.exempt ko q := by
  ext a; simp [reference]

/-- The length is retained as data; its type records agreement with the advertised count. -/
abbrev Batch (I : Type) (n : ℕ) := {m : ℕ // m = n} × (Fin n → Bits I)

set_option maxHeartbeats 2000000 in
/-- The roster, accuracy and all rotation turns passed to the recursive
selection are stored values. Only the result type uses the reference data. -/
def follow {R : ℕ} (O : MeanOracle R) (io : Order I) (js : ∀ i, Order (J i)) {p : I → ℚ}
    (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1) (q : ℕ) {ε : ℚ} (he : 0 < ε)
    (z : Prepared I K (P.Mk ko)) :
    Counted (Batch I (count io.items.length (panelRoster ko z.bits he).items.length
      (precision z.bits ε))) :=
  feed (fun us : Roster (Tests z.bits ε) =>
      Batch I (count io.items.length us.items.length (precision z.bits ε)))
    (testedRoster ko z.bits he) (testedRoster_val ko z.bits he) fun us =>
  feed (fun ρ : {ρ : ℚ // 0 < ρ} =>
      Batch I (count io.items.length us.items.length ρ.val))
    (testedPrecision ko js z.bits he) (testedPrecision_val ko js z.bits he) fun ρ => do
  let mo := z.order
  let bank ← rotateBank ko mo z.mask z.coef us
  tick (mo.items.length * (mo.items.length + 1))
  let tests := fun u => (⟨u, [(true, ∅, fun _ => false)], bank u⟩ : MT (Tests z.bits ε) I (P.Mk ko))
  let law ← prepareLaw io hp
  -- Returning the size as data computes it again outside the indexed solver.
  tick (compressionSetup io.items.length us.items.length ρ.val)
  let D ← cmSel io (termOrder ko js) mo O (P.revalFrom ko ε z.den z.ct z.bits)
    (mo.items.toFinset.filter fun a => z.free a) law (max d q - 1) ρ.val ρ.property us tests
  let n := count io.items.length us.items.length ρ.val
  pure ((⟨n, rfl⟩, fun j : Fin n => emb (D j)) : Batch I n)

set_option maxHeartbeats 2000000 in
/-- **The instrumented algorithm of Theorem 6.** -/
def cmixed {R : ℕ} (O : MeanOracle R) (io : Order I) (js : ∀ i, Order (J i)) {p : I → ℚ}
    (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1) (q : ℕ) {ε : ℚ} (he : 0 < ε) :
    Counted (Fin (P.len io ko he) → Bits I) :=
  let out := feed (expected := P.reference ko q) (fun z : Prepared I K (P.Mk ko) =>
    Batch I (count io.items.length (panelRoster ko z.bits he).items.length (precision z.bits ε)))
    (P.cprep io ko js q) (P.cprep_val io ko js q) (P.follow ko O io js hp q he)
  ⟨out.val.2, out.cost⟩

set_option maxHeartbeats 2000000 in
theorem cmixed_val {R : ℕ} (O : MeanOracle R) (io : Order I) (js : ∀ i, Order (J i))
    {p : I → ℚ} (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1) (q : ℕ) {ε : ℚ} (he : 0 < ε) :
    (P.cmixed ko O io js hp q he).val = P.mixedList O io ko hp q he := by
  simp only [cmixed, feed_val, follow, bind_val, pure_val, prepareLaw_val, rotateBank_val, Order.toFinset_eq, flagged]
  change (fun j => emb ((cmSel io (termOrder ko js) (maskOrder (P.maskList ko).length) O
    (P.reval ko ε) (P.exempt ko q) (lawSpec hp) (max d q - 1) (P.rho ko ε) (P.rho_pos ko he)
    (panelRoster ko (P.width ko) he) (fun u => troot (P.tests ko ε) u)).val j)) = _
  rw [cmSel_val io (termOrder ko js) (maskOrder (P.maskList ko).length) O
    (F0 := P.tests ko ε) (P.reval_val ko ε) _ hp _ _ _ _ (P.tests ko ε)
    _ (fun u => Rep.root _ u)]
  rfl

/-! ### Cost -/

/-- Put the computed length next to its indexed result. -/
def packBatch {n : ℕ} (b : Batch I n) : Σ m : ℕ, Fin m → Bits I :=
  ⟨b.1.val, fun j => b.2 (Fin.cast b.1.property j)⟩

omit [Fintype I] [DecidableEq I] in
lemma packBatch_eq {n : ℕ} (b : Batch I n) : packBatch b = ⟨n, b.2⟩ := by
  obtain ⟨⟨m, rfl⟩, f⟩ := b
  rfl

section readout
set_option maxHeartbeats 2000000
variable {R : ℕ} (O : MeanOracle R) (io : Order I) (js : ∀ i, Order (J i)) {p : I → ℚ}
    (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1) (q : ℕ) {ε : ℚ} (he : 0 < ε)

def runWords (z : Prepared I K (P.Mk ko)) : Counted (Σ n : ℕ, Fin n → Bits I) :=
  let ys := P.follow ko O io js hp q he z
  ⟨packBatch ys.val, ys.cost⟩

lemma runWords_val : (P.runWords ko O io js hp q he (P.reference ko q)).val =
    ⟨P.len io ko he, (P.cmixed ko O io js hp q he).val⟩ := by
  simp only [runWords, packBatch_eq, cmixed, feed_val]
  rfl

lemma runWords_cost : (P.cprep io ko js q).cost +
    (P.runWords ko O io js hp q he (P.reference ko q)).cost =
    (P.cmixed ko O io js hp q he).cost := by
  simp only [runWords, cmixed, feed_cost]

/-- Retain the tables and count for exact evaluation of the generated words. -/
def mixedBatch : Counted (Prepared I K (P.Mk ko) × (Σ n : ℕ, Fin n → Bits I)) := do
  let z ← P.cprep io ko js q
  let ys ← P.runWords ko O io js hp q he z
  pure (z, ys)

lemma mixedBatch_val : (P.mixedBatch ko O io js hp q he).val =
    (P.reference ko q, ⟨P.len io ko he, (P.cmixed ko O io js hp q he).val⟩) := by
  simp only [mixedBatch, bind_val, pure_val, cprep_val, runWords_val]

lemma mixedBatch_cost : (P.mixedBatch ko O io js hp q he).cost =
    (P.cmixed ko O io js hp q he).cost := by
  simp only [mixedBatch, bind_cost, pure_cost, add_zero, cprep_val, runWords_cost]

end readout

/-- The input size `L` of Theorem 6: the normalization data (bits `v`, comparisons, tables,
thresholds, parity terms with bit-vector masks, the grid depth `q`), the law and the precision. -/
def mixedSize (p : I → ℚ) (ε : ℚ) (q : ℕ) : ℕ :=
  P.normSize q + scalarBits ε + ∑ i, scalarBits (p i)

lemma Fits.finset_sum {α : Type} (s : Finset α) (g : α → ℚ) {m : ℕ} (h : ∀ a ∈ s, Fits (g a) m) :
    Fits (∑ a ∈ s, g a) (s.card * (m + 1)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (Fits.zero : Fits 0 0)
  | insert x s hx ih =>
    rw [sum_insert hx, card_insert_of_notMem hx]
    have h1 := h x (mem_insert_self x s)
    have h2 := ih fun a ha => h a (mem_insert_of_mem ha)
    exact (h1.add h2).mono (by rw [Nat.succ_mul]; omega)

lemma sum_le_prod_two {α : Type} (s : Finset α) (f : α → ℕ) : ∑ i ∈ s, f i ≤ ∏ i ∈ s, (f i + 2) := by
  classical
  suffices (∑ i ∈ s, f i) + 1 ≤ ∏ i ∈ s, (f i + 2) by omega
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [sum_insert hi, prod_insert hi]
    refine le_trans ?_ (Nat.mul_le_mul_left (f i + 2) ih)
    have e : (f i + 2) * (∑ x ∈ s, f x + 1) =
        f i * (∑ x ∈ s, f x) + f i + 2 * (∑ x ∈ s, f x) + 2 := by ring
    omega

section rootcost
variable {q L : ℕ} (hL : P.normSize q ≤ L)
include hL

omit [DecidableEq K] in
lemma tabScore_le (i : K) (j : J i) (y : Bits I) : ((P.tabScore i j).value y).natAbs ≤ 2 ^ (5 * L) := by
  have h1 : ((P.tabScore i j).value y).natAbs ≤
      (P.tab i j).fraction.cap * (P.den i / (P.tab i j).den) := by
    simp only [tabScore, Int.natAbs_mul, Int.natAbs_natCast]
    exact Nat.mul_le_mul_right _ ((P.tab i j).fraction.bound y)
  have h2 := table_cap_le (P.tab i j) (P.nL_tab hL i j)
  have h3 : P.den i / (P.tab i j).den ≤ 2 ^ L := (Nat.div_le_self _ _).trans (P.nL_den hL i)
  calc _ ≤ 2 ^ L * 2 ^ L := h1.trans (Nat.mul_le_mul h2 h3)
    _ = 2 ^ (2 * L) := by rw [← pow_add]; ring_nf
    _ ≤ _ := pow_le_pow_of (by omega)

omit [DecidableEq K] in
lemma cval_spec (i : K) (oj : Option (J i)) (y : Bits I) :
    (P.cval i oj y).cost ≤ L + 4 * opB (16 * L) ∧ (P.cval i oj y).val.natAbs ≤ 2 ^ (5 * L) := by
  cases oj with
  | none =>
    refine ⟨?_, ?_⟩
    · simp only [cval, cvalFrom, bind_cost, tick_cost, pure_cost]; have := P.nL_card_K hL; omega
    · exact (P.nL_const hL i).trans (pow_le_pow_of (by omega))
  | some j =>
    refine ⟨?_, by rw [cval_val]; exact P.tabScore_le hL i j y⟩
    have ht := P.nL_tab hL i j
    set t := P.tab i j
    set r : ∀ _ : t.scope, Bool := fun k => y k
    have hrow := rows_le_bits t
    have hent := entry_bits_le t r
    have htL : t.bits ≤ L := by omega
    have hc := cscale_cost (hent.trans htL) (P.nL_den hL i)
    have hn := P.nL_card_K hL
    have ho : opB L ≤ opB (16 * L) := opB_mono (by omega)
    have hL' : L ≤ opB (16 * L) := by unfold opB; nlinarith
    simp only [cval, cvalFrom, bind_cost, tick_cost]
    exact (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add hn (hrow.trans htL))
      (hent.trans htL)) hc).trans (by omega)

/-- Bounds of the root phase evaluation. -/
abbrev revalC (k S L : ℕ) : ℕ :=
  k * (S + 2 + (4 * S + 5)^2) + phaseReads k S + 6 * (4 * freqS S + 5)^2 + (L + 4 * opB (16 * L)) +
    (4 * (freqS S + 5 * L) + 5)^2

lemma reval_spec (u : Tests (P.width ko) ε) (j : Σ i, Option (J i)) (y : Bits I) :
    (P.reval ko ε u j y).cost ≤ revalC ko.items.length (∑ i, P.width ko i) L ∧
    Fits (P.reval ko ε u j y).val (freqS (∑ i, P.width ko i) + 5 * L) := by
  obtain ⟨i, oj⟩ := j
  set S := ∑ i, P.width ko i with hS
  have hb : ∀ i, P.width ko i ≤ S := fun i => single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ i)
  have ht : (u.2.val : ℕ) ≤ 2 ^ S := u.2.val.isLt.le.trans (volume_bound u.1)
  have hs : slot u.1 ko.items (u.2.val : ℕ) i ≤ 2 ^ S := (slot_bound u.1 ko.items _ i).le.trans
    ((width_bound _).trans (Nat.pow_le_pow_right (by decide) (hb i)))
  obtain ⟨ff, fc⟩ := cfreq_spec (hb i) (u.1 i) hs
  obtain ⟨vc, vv⟩ := P.cval_spec hL i oj y
  unfold cval at vc vv
  have c1 := cslot_cost u.1 hb ko.items _ ht i
  have c2 := opCost_le' (ff : Fits (cfreq (u.1 i) (slot u.1 ko.items (u.2.val : ℕ) i)).val _)
    (Fits.int vv) (G := freqS S + 5 * L) (Nat.le_add_right _ _) (Nat.le_add_left _ _)
  have h3 := hb i
  simp only [reval, revalFrom, bind_cost, tick_cost, cmul_cost, bind_val, cmul_val, cslot_val]
  refine ⟨?_, ff.mul (Fits.int vv)⟩
  unfold revalC phaseReads
  omega

lemma root_MBd (u : Tests (P.width ko) ε) :
    MBd (troot (P.tests ko ε) u) 1
      (1 + Fintype.card K * (freqS (∑ i, P.width ko i) + 3 * L + 1)) := by
  refine ⟨by simp [troot], fun a => ?_⟩
  set S := ∑ i, P.width ko i with hS
  have hb : ∀ i, P.width ko i ≤ S := fun i => single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ i)
  have hf : ∀ i ∈ (univ : Finset K), Fits (rationalFreq (u.1 i) (slot u.1 ko.items (u.2.val : ℕ) i) *
      (P.coef ko i a : ℚ)) (freqS S + 3 * L) := fun i _ => by
    have hs : slot u.1 ko.items (u.2.val : ℕ) i ≤ 2 ^ S := (slot_bound u.1 ko.items _ i).le.trans
      ((width_bound _).trans (Nat.pow_le_pow_right (by decide) (hb i)))
    have := (cfreq_spec (hb i) (u.1 i) hs).1
    rw [cfreq_val] at this
    exact this.mul (Fits.int (P.nL_coef ko hL i a))
  have := Fits.two.mul (Fits.finset_sum _ _ hf)
  rw [card_univ] at this
  exact this

end rootcost

section arith
set_option synthInstance.maxSize 100000
set_option synthInstance.maxHeartbeats 4000000
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

lemma root_poly {X n L k S : ℕ} (hX : 2 ≤ X) (hn : n ≤ X) (hL : L ≤ X) (hk : k ≤ X) (hS : S ≤ X) :
    prepB n L ≤ X ^ 256 ∧ revalC k S L ≤ X ^ 133 ∧ freqS S + 5 * L ≤ X ^ 133 ∧
    1 + k * (freqS S + 3 * L + 1) ≤ X ^ 133 ∧ L ≤ X ^ 133 ∧ 1 ≤ X ^ 133 := by
  have : Fact (2 ≤ X) := ⟨hX⟩
  have : Fact (1 ≤ 1) := ⟨le_rfl⟩
  have : Pw X 1 n 1 0 := ⟨by simpa using hn⟩
  have : Pw X 1 L 1 0 := ⟨by simpa using hL⟩
  have : Pw X 1 k 1 0 := ⟨by simpa using hk⟩
  have : Pw X 1 S 1 0 := ⟨by simpa using hS⟩
  exact ⟨Pw.bound1 X _ hX (by decide), Pw.bound1 X _ hX (by decide), Pw.bound1 X _ hX (by decide),
    Pw.bound1 X _ hX (by decide), Pw.bound1 X _ hX (by decide), Pw.bound1 X _ hX (by decide)⟩

set_option synthInstance.maxSize 100000 in
set_option synthInstance.maxHeartbeats 4000000 in
lemma law_price {I : Type} [DecidableEq I] (io : Order I) {p : I → ℚ}
    (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1) {X L : ℕ} (hX : 2 ≤ X) (hn : io.items.length ≤ X)
    (hl : L ≤ X) (hb : ∀ i, scalarBits (p i) ≤ L) : (prepareLaw io hp).cost ≤ X^256 := by
  let n := io.items.length
  have hc (i : I) : (lawCell hp n i).cost ≤ 4 * (4 * n + 4) + 8 + 4 * opB (L+1) := by
    have h : Fits (p i) L := Fits.ofBits (hb i)
    have ha := opCost_fits (Fits.one.mono (Nat.zero_le (L+1))) (h.mono (Nat.le_succ _))
    have hf : Fits (1 - p i) (L+1) := by simpa using Fits.one.sub h
    have h0 := opCost_fits Fits.zero hf
    have h1 : opCost 0 (p i) ≤ opB (L+1) := opCost_fits Fits.zero (h.mono (Nat.le_succ _))
    simp only [lawCell]
    omega
  refine (Families.cfillD_cost (Q := fun i => Option (ℚ × ℚ × Roster (Sup p i)))
    (lawCell hp n) (fun _ => none) io.items hc).trans ?_
  have : Fact (2 ≤ X) := ⟨hX⟩
  have : Fact (1 ≤ 1) := ⟨le_rfl⟩
  have : Pw X 1 io.items.length 1 0 := ⟨by simpa using hn⟩
  have : Pw X 1 L 1 0 := ⟨by simpa using hl⟩
  unfold n
  exact Pw.bound1 X _ hX (by decide)

set_option exponentiation.threshold 3000 in
lemma root_final (X Q : ℕ) (hX : 2 ≤ X) (hQ : 22 ≤ Q) {a b c y : ℕ} (ha : a ≤ X ^ 256)
    (hb : b ≤ X ^ 256) (hc : c ≤ X ^ 60) {r f : ℕ} (hr : r ≤ X ^ 256)
    (hf : f ≤ X ^ 256) {u v : ℕ} (hu : u ≤ X ^ 256) (hv : v ≤ (X ^ 133) ^ 21)
    (hy : y ≤ (X ^ 133) ^ Q) :
    a + (b + (c + (r + (f + (u + (v + y)))))) ≤ X ^ (133 * Q + 2) := by
  have h1 : 1 ≤ X := by omega
  rw [← pow_mul] at hy hv
  have ev : X ^ (133 * 21) ≤ X ^ (133 * Q) := Nat.pow_le_pow_right h1 (by omega)
  have e1 : 8 * X ^ 256 ≤ X ^ (133 * Q) := by
    calc 8 * X ^ 256 ≤ X^3 * X ^ 256 := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hX 3)
      _ = X ^ 259 := by rw [← pow_add]
      _ ≤ _ := Nat.pow_le_pow_right h1 (by omega)
  have e2 : X ^ 60 ≤ X ^ (133 * Q) := Nat.pow_le_pow_right h1 (by omega)
  have e3 : 4 ≤ X ^ 2 := by nlinarith
  have e4 : 4 * X ^ (133 * Q) ≤ X ^ 2 * X ^ (133 * Q) := Nat.mul_le_mul_right _ e3
  rw [pow_add, mul_comm (X ^ (133 * Q))]
  omega

lemma root_expo (D c : ℕ) : 133 * (c * (2 ^ (D - 1 + 1) - 1)) + 2 ≤ (133 * c + 2) * 2 ^ D := by
  have h : 2 ^ (D - 1 + 1) - 1 ≤ 2 ^ D := by
    rcases Nat.eq_zero_or_pos D with rfl | hD
    · simp
    · rw [Nat.sub_add_cancel hD]; exact Nat.sub_le _ _
  have h1 := Nat.one_le_two_pow (n := D)
  have := Nat.mul_le_mul_left c h
  nlinarith

end arith

lemma two_le_scalarBits (r : ℚ) : 2 ≤ scalarBits r := by unfold scalarBits; omega

omit [DecidableEq K] in
lemma termOrder_le {q : ℕ} (js : ∀ i, Order (J i)) :
    (termOrder ko js).items.length ≤ P.normSize q := by
  rw [termOrder_length', Order.sum_eq' ko (fun i => (js i).items.length + 1)]
  have : (∑ i, ((js i).items.length + 1)) ≤ ∑ i, P.compBits i := sum_le_sum fun i _ => by
    have h1 := (js i).unique.length_le_card
    have h2 : Fintype.card (J i) ≤ ∑ j, (1 + 2 * (P.tab i j).bits) := by
      rw [← Finset.card_univ, card_eq_sum_ones]; exact sum_le_sum fun _ _ => by omega
    have h3 := two_le_scalarBits (P.thr i)
    unfold compBits; omega
  unfold normSize; omega

set_option maxHeartbeats 4000000 in
/-- **Theorem 6, bit cost (paper line 234).** The instrumented algorithm `cmixed` (whose value is
`mixedList`, `cmixed_val`) runs in at most `(L + ⌈1/ε⌉ + B)^(C_R · 2^D)` charged bit operations,
`D = max d q`, `B = ∏_i b_i` (`PanelCost.size` of the widths: `b_i = width i + 2`),
`L = mixedSize`, with the explicit exponent constant `C_R = 133 · (500 + 400 · c_R) + 2`, where
`c_R = O.expo` is the exponent of the mean algorithm (each oracle call is charged its supplied cost
bound `(N + ⌈1/ξ⌉)^{c_R}`). -/
theorem cmixed_cost {R : ℕ} (O : MeanOracle R) (io : Order I) (js : ∀ i, Order (J i))
    {p : I → ℚ} (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1) (q : ℕ) (hread : P.ReadBound ko q R)
    {ε : ℚ} (he : 0 < ε) (hr : ε ≤ 1) :
    (P.cmixed ko O io js hp q he).cost ≤
      (P.mixedSize p ε q + ⌈1 / ε⌉₊ + PanelCost.size (P.width ko)) ^
        ((133 * (KM + KO * O.expo) + 2) * 2 ^ (max d q)) := by
  rw [one_div]
  set L := P.mixedSize p ε q with hLdef
  set b := P.width ko with hbdef
  set B := PanelCost.size b with hBdef
  set X := L + ⌈ε⁻¹⌉₊ + B with hXdef
  have hLn : P.normSize q ≤ L := by simp only [hLdef, mixedSize]; omega
  have hL2 : 2 ≤ L := P.nL_two hLn
  have hX : 2 ≤ X := by omega
  have hLX : L ≤ X := by omega
  have hcB : Fintype.card (Box b) ≤ B ^ 2 := (panel_parameters b).2.1
  have hceil : ε⁻¹ ≤ ((⌈ε⁻¹⌉₊ : ℕ) : ℚ) := Nat.le_ceil _
  have hrc : ⌈1 / precision b ε⌉₊ ≤ 4 * B ^ 2 * ⌈ε⁻¹⌉₊ := by
    have := ceil_scaled_le (m := 4) hcB hceil he
    simpa [precision] using this
  set S := ∑ i, b i with hSdef
  have hSB : S ≤ B := sum_le_prod_two _ _
  have hn : io.items.length ≤ L := io.unique.length_le_card.trans (P.nL_card_I hLn)
  have hk : ko.items.length ≤ L := ko.unique.length_le_card.trans (P.nL_card_K hLn)
  have hnj : (termOrder ko js).items.length ≤ L := (P.termOrder_le ko js).trans hLn
  have hsε : scalarBits ε ≤ L := by simp only [hLdef, mixedSize]; omega
  have hpB : ∀ i, scalarBits (p i) ≤ L := fun i => by
    have := single_le_sum (f := fun i => scalarBits (p i)) (fun _ _ => Nat.zero_le _) (mem_univ i)
    simp only [hLdef, mixedSize]; omega
  have hnm : (maskOrder (P.maskList ko).length).items.length ≤ L := by
    simp only [maskOrder, List.length_finRange]; exact P.nL_masks ko hLn
  obtain ⟨p1, p2, p3, p4, p5, p5', p6, p7⟩ := final_poly X io.items.length L ko.items.length
    (termOrder ko js).items.length S 0 ⌈ε⁻¹⌉₊ B (scalarBits ε) (Fintype.card (Box b)) 0
    (panelRoster ko b he).items.length ⌈1 / precision b ε⌉₊ (rosterPrimes b ε)
    (rosterShifts b ε) 0 (PanelCost.draws S B ⌈ε⁻¹⌉₊) hX (hn.trans hLX) hLX (hk.trans hLX)
    (hnj.trans hLX) (Nat.zero_le _) ((hSB.trans (by omega : B ≤ X)).trans (Nat.le_self_pow (by decide) X))
    (Nat.zero_le _) (by omega) (by omega) (hsε.trans hLX) hcB (Nat.zero_le _)
    (PanelCost.enumeration ko b he).2 hrc (rosterPrimes_le b he) (rosterShifts_le b he) le_rfl
  -- the scalar parameters and the roster (as in Theorem 1)
  have hwS : ∀ i, b i ≤ S := fun i =>
    single_le_sum (f := b) (fun _ _ => Nat.zero_le _) (mem_univ i)
  have hcB2 : Fintype.card (Box b) ≤ 2 ^ (B ^ 2) := hcB.trans (le_two_pow_self _)
  have two_mul_le : ∀ m : ℕ, 2 * (m + 1) ≤ 2 ^ (m + 1) := fun m => by
    have := Nat.lt_two_pow_self (n := m); rw [pow_succ]; omega
  have hparams := (cparams_cost ko js ε b
    (G := scalarBits ε + B ^ 2 + (termOrder ko js).items.length + S + 3)
    (fun i => (two_mul_le (b i + 1)).trans (pow_le_pow_of (by have := hwS i; omega)))
    (hcB2.trans (pow_le_pow_of (by omega))) (Fits.ofBits (by omega)) (by omega)
    (by omega)).trans p5'
  have hroster := (croster_cost ko b he (G := scalarBits ε + B ^ 2 + S + ko.items.length + 1)
    (by omega) (by omega) (hcB2.trans (pow_le_pow_of (by omega))) (Fits.ofBits (by omega))).trans p6
  -- the normalization
  obtain ⟨q1, q2, q3, q4, q5, q6⟩ := root_poly hX (hn.trans hLX) hLX (hk.trans hLX)
    (hSB.trans (by omega : B ≤ X))
  have hprep := (P.cprep_cost io ko js hLn).trans q1
  -- the selection
  have hρ : Fits (P.rho ko ε) (scalarBits ε + (4 + Fintype.card (Box b))) :=
    (Fits.ofBits le_rfl).div (fits_lit4.mul (Fits.natSelf _))
  have hk' : ko.items.length = Fintype.card K := ko.length
  have heL : 1 + Fintype.card K * (freqS S + 3 * L + 1) ≤ X ^ 133 := by rw [← hk']; exact q4
  have hsel := cmSel_cost io (termOrder ko js) (maskOrder (P.maskList ko).length) O
    (F0 := P.tests ko ε) (reval := P.reval ko ε) (P.reval_val ko ε)
    (c0 := revalC ko.items.length S L) (e0 := freqS S + 5 * L)
    (fun r j y => (P.reval_spec ko ε hLn r j y).1) (fun r j y => (P.reval_spec ko ε hLn r j y).2)
    (P.exempt ko q) hp (pB := L) hpB (max d q - 1) (X ^ 133) (P.rho ko ε) (P.rho_pos ko he)
    (panelRoster ko b he) (fun u => troot (P.tests ko ε) u) 1
    (1 + Fintype.card K * (freqS S + 3 * L + 1)) (scalarBits ε + (4 + Fintype.card (Box b)))
    (P.rho_le ko hr) hρ (fun u => P.root_MBd ko ε hLn u)
    (fun u => ⟨_, Rep.root _ u, (P.tests_shape ko q ε hread u).mono (by omega) (by omega)⟩)
    p1 ((hnj.trans hLX).trans (Nat.le_self_pow (by decide) X))
    ((hnm.trans hLX).trans (Nat.le_self_pow (by decide) X)) q2 q3 q5 q6 heL p4
  have hQ : 22 ≤ (KM + KO * O.expo) * (2 ^ (max d q - 1 + 1) - 1) := by
    have : 1 ≤ 2 ^ (max d q - 1 + 1) - 1 := by
      have := Nat.pow_le_pow_right (n := 2) (by decide) (Nat.le_add_left 1 (max d q - 1))
      omega
    have h2 : KM ≤ KM + KO * O.expo := Nat.le_add_right _ _
    calc 22 ≤ KM * 1 := by decide
      _ ≤ _ := Nat.mul_le_mul h2 this
  have hnode := node_base _ (precision_pos b he) p1
  have hus := hnode.2.2.1
  have hlaw := law_price io hp hX (hn.trans hLX) hLX hpB
  have hpay := bound_param (N := io.items.length) (h := (panelRoster ko b he).items.length)
    ((by decide : 2 ≤ 32).trans hnode.1) hρ hnode.2.1 hus p4
  have hrot := rotateBank_cost ko (maskOrder (P.maskList ko).length) (P.mask ko) (P.coef ko)
    (panelRoster ko b he) (le_refl S) (P.nL_coef ko hLn) hX
    (hSB.trans (by omega : B ≤ X)) hLX (hk.trans hLX) (hnm.trans hLX) hus
  have hf : (maskOrder (P.maskList ko).length).items.length *
      ((maskOrder (P.maskList ko).length).items.length + 1) ≤ X ^ 256 := by
    refine (Nat.mul_le_mul (hnm.trans hLX) (Nat.add_le_add_right (hnm.trans hLX) 1)).trans ?_
    have hb : X + 1 ≤ X ^ 2 := by
      rw [pow_two]
      exact (Nat.add_le_add_left (show 1 ≤ X from Nat.le_trans (by decide) hX) X).trans
        ((two_mul X).symm.le.trans (Nat.mul_le_mul_right X hX))
    have hc : X * (X + 1) ≤ X ^ 3 := by
      rw [pow_succ' X 2]
      exact Nat.mul_le_mul_left X hb
    exact hc.trans (Nat.pow_le_pow_right (show 1 ≤ X by omega) (show 3 ≤ 256 by decide))
  simp only [cmixed, feed_cost, follow, bind_cost, tick_cost, pure_cost, add_zero, prepareLaw_val,
    rotateBank_val, Order.toFinset_eq, flagged]
  refine (root_final X _ hX hQ hprep hroster hparams hrot hf hlaw
    ((Nat.le_add_right _ _).trans hpay) hsel).trans
    (Nat.pow_le_pow_right (by omega) ?_)
  exact root_expo (max d q) (KM + KO * O.expo)
#print axioms cmixed_val
#print axioms cmixed_cost

end MixedInput
end ThresholdCounting.Mixed
