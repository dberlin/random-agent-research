module

public import MixedClockEval
public import FamilySetup
public import PatternRead

@[expose] public section

/-!
# Corollary "Separate families" of Theorem 6 (paper, after Theorem 6)

`H` mixed families on one product of bit laws, with common bounds `R, d, q` and one mean algorithm.
The algorithm is the list of Theorem 5 (`Families.list`), with every conditional law estimate
supplied by Theorem 6: at a prefix `(s, x)` the pinned bits are made deterministic in the law
(`pinP`), which changes no score, width or exemption, and the estimate of family `f` is the
empirical answer law of the Theorem 6 list `mixedList` at tolerance `ε / (16 (v + 1))`.

* `families_counting`: the list has length `⌈8 (K + ⌈log₂ H⌉) / ε²⌉`, consists of supported
  words, and in each family separately every answer event has empirical frequency within `ε`.
* `cfamilies_val`, `cfamilies_cost`: the instrumented twin returns that list (latest word
  first), and its cost is at most `(H + 1)^60 · (L_max + B_max + ⌈1/ε⌉)^(C · 2^D)` with an
  explicit `C` depending only on the mean algorithm's exponent.
-/

set_option exponentiation.threshold 4000

namespace ThresholdCounting.Mixed
open Counted Finset ParityScope ProductPanel

/-- The law with the coordinates in `s` made deterministic, with the bits of `x`. -/
def pinP {I : Type} [DecidableEq I] (p : I → ℚ) (s : Finset I) (x : Bits I) : I → ℚ :=
  fun i => if i ∈ s then (if x i then 1 else 0) else p i

lemma pinP_bounds {I : Type} [DecidableEq I] {p : I → ℚ} (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1)
    (s : Finset I) (x : Bits I) (i : I) : 0 ≤ pinP p s x i ∧ pinP p s x i ≤ 1 := by
  unfold pinP
  split_ifs
  · norm_num
  · norm_num
  · exact hp i

lemma pin_bitLaw {I : Type} [DecidableEq I] (p : I → ℚ) (s : Finset I) (x : Bits I) :
    Families.pin (bitLaw p) s x = bitLaw (pinP p s x) := by
  funext i b
  by_cases h : i ∈ s <;> cases b <;> cases hx : x i <;> simp [Families.pin, bitLaw, pinP, h, hx]

section Families
variable {I F : Type} [Fintype I] [DecidableEq I] [Fintype F]
  {K : F → Type} [∀ f, Fintype (K f)] [∀ f, DecidableEq (K f)]
  {J : ∀ f, K f → Type} [∀ f k, Fintype (J f k)] {d R : ℕ}
  (P : ∀ f, MixedInput I (K f) (J f) d) (O : MeanOracle R) (io : Order I) (ko : ∀ f, Order (K f))
  {p : I → ℚ} (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1) (q : ℕ)

/-- The estimator: at prefix `(s, x)`, family `f`, the empirical answer law of the Theorem 6 list
for the pinned law at tolerance `τ`. -/
noncomputable def famEst {τ : ℚ} (hτ : 0 < τ) :
    Families.Estimator I (fun _ => Bool) (fun f => K f → Bool) :=
  fun s x f o => eventFrequency ((P f).mixedList O io (ko f) (pinP_bounds hp s x) q hτ)
    fun y => decide ((P f).answer y = o)

/-- **The algorithm of the corollary "Separate families"**: Theorem 5's list with the Theorem 6
estimator. Its length is `⌈8 (K + ⌈log₂ H⌉) / ε²⌉` with `K = max_f 2^(k_f)`. -/
noncomputable def famList {ε : ℚ} (he : 0 < ε) :
    Fin (Families.listLength (Families.patterns K) (Fintype.card F) ε) → Bits I :=
  Families.list (bitLaw p) (fun _ => mbools) io (fun f => (P f).answer)
    (famEst P O io ko hp q (Families.tolerance_pos (I := I) he)) (Families.rate ε)
    (Families.listLength (Families.patterns K) (Fintype.card F) ε)

omit [Fintype F] in
lemma famEst_valid {τ : ℚ} (hτ : 0 < τ) (h1 : τ ≤ 1) (hread : ∀ f, (P f).ReadBound (ko f) q R) :
    Families.Valid (bitLaw p) (fun f => (P f).answer) (famEst P O io ko hp q hτ) τ := by
  intro s x _
  refine ⟨fun f o => ?_, fun f S => ?_⟩
  · unfold famEst eventFrequency
    exact sum_nonneg fun j _ => by split_ifs <;> positivity
  · have e : ∑ o ∈ S, famEst P O io ko hp q hτ s x f o =
        eventFrequency ((P f).mixedList O io (ko f) (pinP_bounds hp s x) q hτ)
          fun y => decide ((P f).answer y ∈ S) :=
      Families.frequency_sum _ ((P f).answer) S
    rw [e, pin_bitLaw]
    have h := ((P f).mixed_counting O io (ko f) (pinP_bounds hp s x) q (hread f) hτ h1).2.2
      fun o => decide (o ∈ S)
    exact h.trans (by linarith)

lemma card_le_patterns (f : F) : Fintype.card (K f → Bool) ≤ Families.patterns K := by
  rw [Fintype.card_fun, Fintype.card_bool]
  exact le_sup (f := fun f => 2 ^ Fintype.card (K f)) (mem_univ f)

/-- **Corollary "Separate families" (correctness).** Under the mean hypothesis (one mean algorithm
`O` for the common read bound `R`), for `H` mixed families on the same bit laws with common `d`
(built into the type) and common `q`, each family satisfying the read bound, and rational
`0 < ε ≤ 1`: the list `famList` of length `⌈8 (K + ⌈log₂ H⌉) / ε²⌉` consists of supported words,
and for every family separately and every event on its answers, the empirical frequency is within
`ε` of the true probability. -/
theorem families_counting (hread : ∀ f, (P f).ReadBound (ko f) q R) {ε : ℚ} (he : 0 < ε)
    (hr : ε ≤ 1) :
    let xs := famList P O io ko hp q he
    (∀ j, 0 < wordMass (bitLaw p) (xs j)) ∧
      ∀ (f : F) (event : (K f → Bool) → Bool),
        |eventFrequency xs (event ∘ (P f).answer) - eventMass (bitLaw p) (event ∘ (P f).answer)|
          ≤ ε :=
  Families.list_spec (letters := fun _ => mbools) (bitLaw_nonneg hp) (bitLaw_total p) io he
    (card_le_patterns (K := K)) (famEst_valid P O io ko hp q _
      ((Families.tolerance_le (I := I) he).trans hr) hread)

end Families

/-! ### Bit cost -/

namespace MixedInput
variable {I K : Type} [Fintype I] [DecidableEq I] [Fintype K] [DecidableEq K]
  {J : K → Type} [∀ i, Fintype (J i)] {d : ℕ} (P : MixedInput I K J d) (ko : Order K)

/-- The length of the Theorem 6 list is polynomial in `L + ⌈1/ε⌉ + B`. -/
theorem len_le (io : Order I) (js : ∀ i, Order (J i)) (p : I → ℚ) (q : ℕ) {ε : ℚ} (he : 0 < ε) :
    P.len io ko he ≤ (P.mixedSize p ε q + ⌈1 / ε⌉₊ + PanelCost.size (P.width ko)) ^ 266 := by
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
  obtain ⟨p1, -⟩ := final_poly X io.items.length L ko.items.length
    (termOrder ko js).items.length S 0 ⌈ε⁻¹⌉₊ B (scalarBits ε) (Fintype.card (Box b)) 0
    (panelRoster ko b he).items.length ⌈1 / precision b ε⌉₊ (rosterPrimes b ε)
    (rosterShifts b ε) 0 (PanelCost.draws S B ⌈ε⁻¹⌉₊) hX (hn.trans hLX) hLX (hk.trans hLX)
    (hnj.trans hLX) (Nat.zero_le _) ((hSB.trans (by omega : B ≤ X)).trans (Nat.le_self_pow (by decide) X))
    (Nat.zero_le _) (by omega) (by omega) (hsε.trans hLX) hcB (Nat.zero_le _)
    (PanelCost.enumeration ko b he).2 hrc (rosterPrimes_le b he) (rosterShifts_le b he) le_rfl
  have h := count_le_T (n := io.items.length) (n' := io.items.length)
    (h := (panelRoster ko b he).items.length) (P.rho_pos ko he) le_rfl p1
  unfold len
  refine h.trans (le_of_eq ?_)
  rw [← pow_mul]

end MixedInput

set_option synthInstance.maxSize 100000 in
set_option synthInstance.maxHeartbeats 4000000 in
set_option maxHeartbeats 4000000 in
/-- The arithmetic of one estimator call apart from Theorem 6 itself. -/
lemma table_arith {X n L B : ℕ} (hX : 2 ≤ X) (hn : n ≤ X ^ 266) (hL : L ≤ X) (hB : B ≤ X) :
    n * n + (n * (MixedInput.cansB L + 1) + B * (n * (Families.patternReads 0 L + opB n) + opB n + 1)) ≤ X ^ 1000 := by
  have : Fact (2 ≤ X) := ⟨hX⟩
  have : Fact (1 ≤ 1) := ⟨le_rfl⟩
  have : Pw X 1 n 266 0 := ⟨by simpa using hn⟩
  have : Pw X 1 L 1 0 := ⟨by simpa using hL⟩
  have : Pw X 1 B 1 0 := ⟨by simpa using hB⟩
  exact Pw.bound1 X _ hX (by decide)

set_option synthInstance.maxSize 100000 in
set_option synthInstance.maxHeartbeats 4000000 in
set_option maxHeartbeats 4000000 in
lemma cansB_le {X L : ℕ} (hX : 2 ≤ X) (hL : L ≤ X) : MixedInput.cansB L ≤ X ^ 30 := by
  have : Fact (2 ≤ X) := ⟨hX⟩
  have : Fact (1 ≤ 1) := ⟨le_rfl⟩
  have : Pw X 1 L 1 0 := ⟨by simpa using hL⟩
  exact Pw.bound1 X _ hX (by decide)

lemma sum_ite_le_length {α : Type} [DecidableEq α] (o : α) (l : List α) :
    (l.map fun a => if a = o then 1 else 0).sum ≤ l.length := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    split_ifs <;> omega

lemma scalarBits_pinP {I : Type} [DecidableEq I] (p : I → ℚ) (s : Finset I) (x : Bits I) (i : I) :
    scalarBits (pinP p s x i) ≤ scalarBits (p i) + 2 := by
  unfold pinP
  split_ifs
  · simp [scalarBits]
  · simp [scalarBits]
  · omega

lemma pow_add_pow_le {X a b : ℕ} (hX : 2 ≤ X) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    X ^ a + X ^ b ≤ X ^ (a + b) := by
  rw [pow_add]
  have h1 : 2 ≤ X ^ a := hX.trans (Nat.le_self_pow (by omega) X)
  have h2 : 2 ≤ X ^ b := hX.trans (Nat.le_self_pow (by omega) X)
  nlinarith

section FamilyClock
variable {I F : Type} [Fintype I] [DecidableEq I] [Fintype F] [DecidableEq F]
  {K : F → Type} [∀ f, Fintype (K f)] [∀ f, DecidableEq (K f)]
  {J : ∀ f, K f → Type} [∀ f k, Fintype (J f k)] {d R : ℕ}
  (P : ∀ f, MixedInput I (K f) (J f) d) (O : MeanOracle R) (io : Order I) (ko : ∀ f, Order (K f))
  (js : ∀ f k, Order (J f k)) (po : ∀ f, Order (K f → Bool)) (fo : Order F)
  {p : I → ℚ} (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1) (q : ℕ)

/-- One estimator call, instrumented: the Theorem 6 list for the pinned law (`cmixed`), the exact
answers on each of its words (`cans`), and for every answer pattern the count of matching words
and its division by the list length. -/
def ctableFrom {τ : ℚ} (hτ : 0 < τ) (s : Finset I) (x : Bits I) (f : F)
    (z : MixedInput.Prepared I (K f) ((P f).Mk (ko f))) :
    Counted ((K f → Bool) → ℚ) := do
  let D ← (P f).runWords (ko f) O io (js f) (pinP_bounds hp s x) q hτ z
  tick (D.1 * D.1)
  let As ← cmapM (fun j => (P f).cansFrom (ko f) (js f) z (D.2 j))
    (List.finRange D.1)
  Families.cfillD (Q := fun _ : K f → Bool => ℚ) (fun o => do
      let c ← csumN (fun a => do
        tick (Families.patternReads 0 (Fintype.card (K f)))
        pure (if a = o then 1 else 0)) As
      cdiv (c : ℚ) (D.1 : ℚ)) (fun _ => 0) (po f).items

def ctable {τ : ℚ} (hτ : 0 < τ) (s : Finset I) (x : Bits I) (f : F) :=
  ctableFrom P O io ko js po hp q hτ s x f ((P f).reference (ko f) q)

omit [Fintype F] [DecidableEq F] in
lemma ctable_val {τ : ℚ} (hτ : 0 < τ) (s : Finset I) (x : Bits I) (f : F) :
    (ctable P O io ko js po hp q hτ s x f).val = famEst P O io ko hp q hτ s x f := by
  unfold ctable ctableFrom
  rw [bind_val, MixedInput.runWords_val]
  simp only [bind_val, MixedInput.cansFrom_reference, cmapM_val, Families.cfillD_val, csumN_val, pure_val,
    cdiv_val, List.map_map, Function.comp_def, MixedInput.cmixed_val]
  funext o
  exact Families.pattern_read _ ((P f).answer)
    (fun j => ((P f).cans (ko f) (js f)
      ((P f).mixedList O io (ko f) (pinP_bounds hp s x) q hτ j)).val) o
    (fun j => (P f).cans_val (ko f) (js f) _)

/-- Normalize once per family member, before any pinning or evaluation. -/
def preparedBank : Counted (∀ f, MixedInput.Prepared I (K f) ((P f).Mk (ko f))) :=
  let slots := Families.cfillD (Q := fun f => Option (MixedInput.Prepared I (K f) ((P f).Mk (ko f))))
    (fun f => do let z ← (P f).cprep io (ko f) (js f) q; pure (some z)) (fun _ => none) fo.items
  have full (f) : (slots.val f).isSome := by
    simp only [slots, Families.cfillD_val, bind_val, pure_val, Option.isSome_some]
  ⟨fun f => (slots.val f).get (full f), slots.cost⟩

omit [Fintype F] [Fintype I] in
lemma preparedBank_val : (preparedBank P io ko js fo q).val = fun f => (P f).reference (ko f) q := by
  funext f
  apply Option.some.inj
  simp only [preparedBank, Option.some_get, Families.cfillD_val, bind_val, pure_val,
    MixedInput.cprep_val]

/-- Lookup in a successive-update table. -/
def afterRead {α : Type} (n : ℕ) (r : Counted α) : Counted α := ⟨r.val, n + r.cost⟩

private lemma law_projection {I : Type} {p : I → ℚ} (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1) :
    (fun i (b : Bool) => if b then (lawSpec hp i).1 else (lawSpec hp i).2.1) = bitLaw p := rfl

/-- Shared loop with the actual stored answer orders and scalar inputs. -/
def familyLoop (η : ℚ) (m : ℕ) {τ : ℚ} (ht : 0 < τ) : Counted (List (Bits I)) := do
  let bank ← preparedBank P io ko js fo q
  let law ← prepareLaw io hp
  Families.clist fo po (fun i b => if b then (law i).1 else (law i).2.1) (fun _ => mbools) io
    (fun s x f => afterRead (Fintype.card F) (ctableFrom P O io ko js po hp q
      ht s x f (bank f)))
    (fun f y => afterRead (Fintype.card F) ((P f).cansFrom (ko f) (js f) (bank f) y)) η m

/-- **The instrumented twin of `famList`** (latest word first). The
input orders cover families, coordinates, comparisons and summands only. -/
def cfamilies {ε : ℚ} (he : 0 < ε) : Counted (List (Bits I)) :=
  let data := FamilySetup.prepare fo ko io ε
  let r := familyLoop P O io ko js data.val.po fo hp q data.val.rate data.val.listLength
    (τ := data.val.tolerance) (FamilySetup.prepare_pos fo ko io he)
  ⟨r.val, data.cost + r.cost⟩

omit [∀ f k, Fintype (J f k)] in
lemma familyLoop_eq {ε : ℚ} (he : 0 < ε) {η τ : ℚ} {m : ℕ}
    (ht : 0 < τ) (et : τ = Families.tolerance I ε) (er : η = Families.rate ε)
    (em : m = Families.listLength (Families.patterns K) (Fintype.card F) ε) :
    familyLoop P O io ko js po fo hp q η m ht =
      familyLoop P O io ko js po fo hp q (Families.rate ε)
        (Families.listLength (Families.patterns K) (Fintype.card F) ε)
        (Families.tolerance_pos (I := I) he) := by
  subst τ η m
  rfl

omit [∀ f k, Fintype (J f k)] in
theorem cfamilies_split {ε : ℚ} (he : 0 < ε) :
    let data := FamilySetup.prepare fo ko io ε
    let r := familyLoop P O io ko js data.val.po fo hp q (Families.rate ε)
      (Families.listLength (Families.patterns K) (Fintype.card F) ε)
      (Families.tolerance_pos (I := I) he)
    cfamilies P O io ko js fo hp q he = ⟨r.val, data.cost + r.cost⟩ := by
  have h := familyLoop_eq P O io ko js (FamilySetup.prepare fo ko io ε).val.po fo hp q he
    (FamilySetup.prepare_pos fo ko io he) (FamilySetup.prepare_tolerance fo ko io ε)
    (FamilySetup.prepare_rate fo ko io ε) (FamilySetup.prepare_listLength fo ko io ε)
  simp only [cfamilies, h]

theorem cfamilies_val {ε : ℚ} (he : 0 < ε) :
    (cfamilies P O io ko js fo hp q he).val = (List.ofFn (famList P O io ko hp q he)).reverse := by
  let po := (FamilySetup.prepare fo ko io ε).val.po
  rw [cfamilies_split]
  simp only [familyLoop, bind_val, preparedBank_val, prepareLaw_val, law_projection, MixedInput.cansFrom_reference]
  rw [Families.clist_val (est := famEst P O io ko hp q (Families.tolerance_pos (I := I) he))
    (out := fun f => (P f).answer)
    (cest := fun s x f => afterRead (Fintype.card F) (ctableFrom P O io ko js po hp q
      (Families.tolerance_pos (I := I) he) s x f ((P f).reference (ko f) q)))
    (cout := fun f y => afterRead (Fintype.card F) ((P f).cans (ko f) (js f) y))
    fo po (bitLaw p) (fun _ => mbools) io
    (fun s x f => ctable_val P O io ko js po hp q _ s x f)
    (fun f y => (P f).cans_val (ko f) (js f) y) _ _]
  congr 1
  refine List.ext_getElem (by simp) fun j h1 h2 => ?_
  simp [famList, Families.list]

end FamilyClock

/-- The exponent of one Theorem 6 call (`cmixed_cost`), before the factor `2^D`. -/
abbrev mixedExpo {R : ℕ} (O : MeanOracle R) : ℕ := 133 * (KM + KO * O.expo) + 2

/-- The exponent of the corollary "Separate families", before the factor `2^D`. -/
abbrev famExpo {R : ℕ} (O : MeanOracle R) : ℕ := 10 * (mixedExpo O + 1000) + 2000

set_option synthInstance.maxSize 100000 in
set_option synthInstance.maxHeartbeats 4000000 in
set_option maxHeartbeats 4000000 in
lemma pin_size_arith {Z L v E B M : ℕ} (hZ : 2 ≤ Z) (hL : L ≤ Z) (hv : v ≤ L) (hE : E ≤ Z)
    (hB : B ≤ Z) (hM : M ≤ 64 * L) : M + 16 * (v + 1) * E + B ≤ Z ^ 10 := by
  have h1 : M + 16 * (v + 1) * E + B ≤ 64 * L + 16 * (L + 1) * E + B := by
    have : 16 * (v + 1) * E ≤ 16 * (L + 1) * E := by gcongr
    omega
  refine h1.trans ?_
  have : Fact (2 ≤ Z) := ⟨hZ⟩
  have : Fact (1 ≤ 1) := ⟨le_rfl⟩
  have : Pw Z 1 L 1 0 := ⟨by simpa using hL⟩
  have : Pw Z 1 E 1 0 := ⟨by simpa using hE⟩
  have : Pw Z 1 B 1 0 := ⟨by simpa using hB⟩
  exact Pw.bound1 Z _ hZ (by decide)

section FamilyCost
variable {I F : Type} [Fintype I] [DecidableEq I] [Fintype F] [DecidableEq F]
  {K : F → Type} [∀ f, Fintype (K f)] [∀ f, DecidableEq (K f)]
  {J : ∀ f, K f → Type} [∀ f k, Fintype (J f k)] {d R : ℕ}
  (P : ∀ f, MixedInput I (K f) (J f) d) (O : MeanOracle R) (io : Order I) (ko : ∀ f, Order (K f))
  (js : ∀ f k, Order (J f k)) (po : ∀ f, Order (K f → Bool)) (fo : Order F)
  {p : I → ℚ} (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1) (q : ℕ)

omit [Fintype F] [DecidableEq F] [∀ f, DecidableEq (K f)] in
/-- Input size of one call (pinned law, tolerance `τ`) against the family's own input size. -/
lemma pin_size {ε : ℚ} (he : 0 < ε) (s : Finset I) (x : Bits I) (f : F) :
    (P f).mixedSize (pinP p s x) (Families.tolerance I ε) q + ⌈1 / Families.tolerance I ε⌉₊ +
        PanelCost.size ((P f).width (ko f)) ≤
      ((P f).mixedSize p ε q + ⌈1 / ε⌉₊ + PanelCost.size ((P f).width (ko f))) ^ 10 := by
  set L := (P f).mixedSize p ε q with hLdef
  set v := Fintype.card I with hvdef
  have hLn : (P f).normSize q ≤ L := by simp only [hLdef, MixedInput.mixedSize]; omega
  have hL2 : 2 ≤ L := (P f).nL_two hLn
  have hv : v ≤ L := (P f).nL_card_I hLn
  have hsε : scalarBits ε ≤ L := by simp only [hLdef, MixedInput.mixedSize]; omega
  have h16 : Fits (16 * ((v : ℚ) + 1)) (16 * (v + 1)) := by
    have := Fits.natSelf (16 * (v + 1)); push_cast at this; exact this
  have hτ : scalarBits (Families.tolerance I ε) ≤ 2 * (scalarBits ε + 16 * (v + 1) + 1) :=
    ((Fits.ofBits le_rfl).div h16).bits
  have hsum : ∑ i, scalarBits (pinP p s x i) ≤ ∑ i, scalarBits (p i) + 2 * v := by
    calc _ ≤ ∑ i, (scalarBits (p i) + 2) := sum_le_sum fun i _ => scalarBits_pinP p s x i
      _ = _ := by rw [sum_add_distrib]; simp [hvdef, mul_comm]
  have hM : (P f).mixedSize (pinP p s x) (Families.tolerance I ε) q ≤ 64 * L := by
    have e1 : (P f).mixedSize (pinP p s x) (Families.tolerance I ε) q = (P f).normSize q +
        scalarBits (Families.tolerance I ε) + ∑ i, scalarBits (pinP p s x i) := rfl
    have e2 : L = (P f).normSize q + scalarBits ε + ∑ i, scalarBits (p i) := rfl
    omega
  have hceil : ε⁻¹ ≤ ((⌈1 / ε⌉₊ : ℕ) : ℚ) := by rw [← one_div]; exact Nat.le_ceil _
  have hc : ⌈1 / Families.tolerance I ε⌉₊ ≤ 16 * (v + 1) * ⌈1 / ε⌉₊ := by
    have e : Families.tolerance I ε = ε / (((16 : ℕ) : ℚ) * ((v + 1 : ℕ) : ℚ)) := by
      unfold Families.tolerance; push_cast; rfl
    rw [e]
    exact ceil_scaled_le (m := 16) (c := v + 1) (M := v + 1) le_rfl hceil he
  have := pin_size_arith (Z := L + ⌈1 / ε⌉₊ + PanelCost.size ((P f).width (ko f)))
    (L := L) (v := v) (E := ⌈1 / ε⌉₊) (B := PanelCost.size ((P f).width (ko f))) (by omega)
    (by omega) hv (by omega) (by omega) hM
  omega

omit [Fintype F] [DecidableEq F] in
/-- Cost of one estimator call: polynomial in the family's own `L + ⌈1/ε⌉ + B`, with exponent
`10 (mixedExpo O + 1000) 2^D`. -/
theorem ctable_cost (hread : ∀ f, (P f).ReadBound (ko f) q R) {ε : ℚ} (he : 0 < ε) (hr : ε ≤ 1)
    (s : Finset I) (x : Bits I) (f : F) :
    (ctable P O io ko js po hp q (Families.tolerance_pos (I := I) he) s x f).cost ≤
      ((P f).mixedSize p ε q + ⌈1 / ε⌉₊ + PanelCost.size ((P f).width (ko f))) ^
        (10 * (mixedExpo O + 1000) * 2 ^ (max d q)) := by
  set τ := Families.tolerance I ε with hτdef
  have hτ : 0 < τ := Families.tolerance_pos (I := I) he
  have hτ1 : τ ≤ 1 := (Families.tolerance_le (I := I) he).trans hr
  set Z := (P f).mixedSize p ε q + ⌈1 / ε⌉₊ + PanelCost.size ((P f).width (ko f)) with hZdef
  set X := (P f).mixedSize (pinP p s x) τ q + ⌈1 / τ⌉₊ + PanelCost.size ((P f).width (ko f))
    with hXdef
  have hXZ : X ≤ Z ^ 10 := pin_size P ko q he s x f
  have hLn : (P f).normSize q ≤ X := by simp only [hXdef, MixedInput.mixedSize]; omega
  have hX2 : 2 ≤ X := ((P f).nL_two hLn).trans (le_refl _)
  have hZ1 : 1 ≤ Z := by
    have : (P f).normSize q ≤ (P f).mixedSize p ε q := by simp only [MixedInput.mixedSize]; omega
    have := (P f).nL_two this; omega
  set n := (P f).len io (ko f) hτ with hndef
  have hn : n ≤ X ^ 266 := (P f).len_le (ko f) io (js f) (pinP p s x) q hτ
  have c1 := (P f).cmixed_cost (ko f) O io (js f) (pinP_bounds hp s x) q (hread f) hτ hτ1
  have hk : Fintype.card (K f) ≤ X := ((P f).nL_card_K hLn)
  have hpo : (po f).items.length ≤ X := by
    rw [(po f).length]
    exact (panel_parameters ((P f).width (ko f))).1.trans (Nat.le_add_left _ _)
  set D := (P f).cmixed (ko f) O io (js f) (pinP_bounds hp s x) q hτ with hDdef
  have c2 : (cmapM (fun j => (P f).cans (ko f) (js f) (D.val j)) (List.finRange n)).cost ≤
      n * (MixedInput.cansB X + 1) := by
    have := cmapM_cost (fun j => (P f).cans (ko f) (js f) (D.val j)) (List.finRange n)
      fun j _ => (P f).cans_cost (ko f) (js f) hLn (D.val j)
    simpa using this
  have hAs : ∀ As : List (K f → Bool), As.length = n → ∀ o,
      ((do
        let c ← csumN (fun a => do
          tick (Families.patternReads 0 (Fintype.card (K f)))
          pure (if a = o then 1 else 0)) As
        cdiv (c : ℚ) (n : ℚ)) : Counted ℚ).cost ≤ n * (Families.patternReads 0 X + opB n) + opB n := by
    intro As hl o
    have hsum : (As.map fun a => ((do
        tick (Families.patternReads 0 (Fintype.card (K f)))
        pure (if a = o then 1 else 0) : Counted ℕ)).val).sum ≤ n := by
      simp only [bind_val, tick, pure_val]
      exact (sum_ite_le_length o As).trans hl.le
    have h1 := csumN_cost (fun a => (do
        tick (Families.patternReads 0 (Fintype.card (K f)))
        pure (if a = o then 1 else 0) : Counted ℕ)) As (c := Families.patternReads 0 X) (G := n)
      (fun a _ => by simpa only [bind_cost, tick_cost, pure_cost, Nat.add_zero] using
        Families.patternReads_le 0 hk)
      (hsum.trans (le_two_pow_self n))
    have h2 : opCost (((csumN (fun a => (do
        tick (Families.patternReads 0 (Fintype.card (K f)))
        pure (if a = o then 1 else 0) : Counted ℕ)) As).val : ℕ) : ℚ) (n : ℚ) ≤ opB n :=
      opCost_fits (Fits.natLe (by rw [csumN_val]; exact hsum)) (Fits.natSelf n)
    simp only [bind_cost, cdiv_cost]
    rw [hl] at h1
    omega
  have c3 : ∀ As : List (K f → Bool), As.length = n →
      (Families.cfillD (Q := fun _ : K f → Bool => ℚ) (fun o => (do
        let c ← csumN (fun a => do
          tick (Families.patternReads 0 (Fintype.card (K f)))
          pure (if a = o then 1 else 0)) As
        cdiv (c : ℚ) (n : ℚ) : Counted ℚ)) (fun _ => 0) (po f).items).cost ≤
        X * (n * (Families.patternReads 0 X + opB n) + opB n + 1) :=
    fun As hl => (Families.cfillD_cost _ _ _ fun o => hAs As hl o).trans (Nat.mul_le_mul_right _ hpo)
  have hlen : (cmapM (fun j => (P f).cans (ko f) (js f) (D.val j)) (List.finRange n)).val.length
      = n := by simp
  have c3' := c3 _ hlen
  have ar := table_arith hX2 hn le_rfl le_rfl
  have hE1 : 1 ≤ mixedExpo O * 2 ^ max d q := by
    have : 1 ≤ 2 ^ max d q := Nat.one_le_two_pow
    have h2 : 1 ≤ mixedExpo O := by simp only [mixedExpo]; omega
    exact Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
  have total : (ctable P O io ko js po hp q hτ s x f).cost ≤ X ^ (mixedExpo O * 2 ^ max d q) +
      X ^ 1000 := by
    unfold ctable ctableFrom
    rw [bind_cost, MixedInput.runWords_val]
    simp only [bind_cost, tick_cost, MixedInput.cansFrom_reference]
    rw [← hDdef]
    have run := (Nat.le_add_left _ _).trans (((P f).runWords_cost (ko f) O io (js f)
      (pinP_bounds hp s x) q hτ).le.trans c1)
    exact (Nat.add_le_add run (Nat.add_le_add le_rfl (Nat.add_le_add c2 c3'))).trans (Nat.add_le_add_left ar _)
  have hp2 : 1 ≤ 2 ^ max d q := Nat.one_le_two_pow
  calc _ ≤ X ^ (mixedExpo O * 2 ^ max d q) + X ^ 1000 := total
    _ ≤ X ^ (mixedExpo O * 2 ^ max d q + 1000) := pow_add_pow_le hX2 hE1 (by norm_num)
    _ ≤ X ^ ((mixedExpo O + 1000) * 2 ^ max d q) := by
        apply Nat.pow_le_pow_right (by omega)
        exact (Nat.add_le_add_left (Nat.le_mul_of_pos_right 1000 hp2) _).trans_eq
          (add_mul (mixedExpo O) 1000 _).symm
    _ ≤ (Z ^ 10) ^ ((mixedExpo O + 1000) * 2 ^ max d q) := Nat.pow_le_pow_left hXZ _
    _ = _ := by rw [← pow_mul, mul_assoc]


lemma fam_T {H Y x : ℕ} (hY : 2 ≤ Y) (hx : x ≤ Y) :
    2 ≤ (H + 1) * Y ^ 30 ∧ x ≤ (H + 1) * Y ^ 30 ∧ H ≤ (H + 1) * Y ^ 30 := by
  have hY30 : 1 ≤ Y ^ 30 := Nat.one_le_pow _ _ (by omega)
  have hYY : Y ≤ Y ^ 30 := Nat.le_self_pow (by norm_num) Y
  have hYT : Y ^ 30 ≤ (H + 1) * Y ^ 30 := Nat.le_mul_of_pos_left _ (by omega)
  have hHT : H + 1 ≤ (H + 1) * Y ^ 30 := Nat.le_mul_of_pos_right _ hY30
  omega

lemma fam_m_le {N H E Y : ℕ} (hY2 : 2 ≤ Y) (hN : N ≤ Y) (hE : E ≤ Y) :
    8 * (N + H) * E ^ 2 ≤ (H + 1) * Y ^ 30 := by
  have a1 : 8 ≤ Y ^ 27 := le_trans (by norm_num) (Nat.pow_le_pow_left hY2 27)
  have a2 : 8 ≤ Y ^ 28 := le_trans (by norm_num) (Nat.pow_le_pow_left hY2 28)
  have b1 : 8 * Y ^ 3 ≤ Y ^ 30 := by
    calc 8 * Y ^ 3 ≤ Y ^ 27 * Y ^ 3 := Nat.mul_le_mul_right _ a1
      _ = Y ^ 30 := by rw [← pow_add]
  have b2 : 8 * Y ^ 2 ≤ Y ^ 30 := by
    calc 8 * Y ^ 2 ≤ Y ^ 28 * Y ^ 2 := Nat.mul_le_mul_right _ a2
      _ = Y ^ 30 := by rw [← pow_add]
  calc _ ≤ 8 * (Y + H) * Y ^ 2 := by gcongr
    _ = 8 * Y ^ 3 + H * (8 * Y ^ 2) := by ring
    _ ≤ Y ^ 30 + H * Y ^ 30 := Nat.add_le_add b1 (Nat.mul_le_mul_left _ b2)
    _ = _ := by ring

lemma fam_e_le {H Y : ℕ} (hY2 : 2 ≤ Y) : 2 * (2660 * Y + 1) ≤ (H + 1) * Y ^ 30 := by
  have a1 : 8192 ≤ Y ^ 29 := le_trans (by norm_num) (Nat.pow_le_pow_left hY2 29)
  have : 8192 * Y ≤ Y ^ 30 := by
    calc 8192 * Y ≤ Y ^ 29 * Y := Nat.mul_le_mul_right _ a1
      _ = Y ^ 30 := by rw [← pow_succ]
  have := (fam_T (H := H) hY2 le_rfl).2.1
  have hYT : Y ^ 30 ≤ (H + 1) * Y ^ 30 := Nat.le_mul_of_pos_left _ (by omega)
  omega

lemma fam_final {C H Y A k M : ℕ} (hY2 : 2 ≤ Y) (hk : 1 ≤ k) (_hA : 1 ≤ A)
    (hM : A + 2000 * k ≤ M)
    (hC : C ≤ (Y+H)^32 + ((H+1) * (Y ^ 256 + 1) + (((H + 1) * Y ^ 30) ^ 6 * ((H+1) * Y ^ A) +
      ((H + 1) * Y ^ 30) ^ 60))) : C ≤ (H + 1) ^ 60 * Y ^ M := by
  have e6 : ((H + 1) * Y ^ 30) ^ 6 * ((H+1) * Y ^ A) = (H + 1) ^ 7 * Y ^ (180 + A) := by
    rw [mul_pow, ← pow_mul, pow_add, pow_succ (H+1) 6]; ring
  have e60 : ((H + 1) * Y ^ 30) ^ 60 = (H + 1) ^ 60 * Y ^ 1800 := by rw [mul_pow, ← pow_mul]
  have hH : H+1 ≤ (H + 1) ^ 60 := Nat.le_self_pow (by decide) _
  have b : Y ^ 256 + 1 ≤ Y ^ (A+1800) := by
    have : 1 ≤ Y ^ 256 := Nat.one_le_pow _ _ (by omega)
    calc _ ≤ 2 * Y ^ 256 := by omega
         _ ≤ Y * Y ^ 256 := Nat.mul_le_mul_right _ hY2
         _ = Y ^ 257 := (pow_succ' Y 256).symm
         _ ≤ _ := Nat.pow_le_pow_right (by omega) (by omega)
  rw [e6, e60] at hC
  have h7 : (H+1)^7 ≤ (H+1)^60 := Nat.pow_le_pow_right (by omega) (by decide)
  have h6 : Y^(180+A) ≤ Y^(A+1800) := Nat.pow_le_pow_right (by omega) (by omega)
  have h60 : Y^1800 ≤ Y^(A+1800) := Nat.pow_le_pow_right (by omega) (by omega)
  have hsetup : (Y+H)^32 ≤ (H+1)^60 * Y^(A+1800) := by
    have bound : Y+H ≤ (H+1)*Y := by
      rw [Nat.succ_mul]
      have : H ≤ H*Y := Nat.le_mul_of_pos_right _ (by omega)
      omega
    refine (Nat.pow_le_pow_left bound 32).trans ?_
    rw [mul_pow]
    exact Nat.mul_le_mul (Nat.pow_le_pow_right (by omega) (by decide))
      (Nat.pow_le_pow_right (by omega) (by omega))
  refine hC.trans ((Nat.add_le_add hsetup (Nat.add_le_add (Nat.mul_le_mul hH b) (Nat.add_le_add
    (Nat.mul_le_mul h7 h6) (Nat.mul_le_mul_left _ h60)))).trans ?_)
  rw [← Nat.mul_add, ← Nat.mul_add, ← Nat.mul_add]
  apply Nat.mul_le_mul_left
  have h3 : 4 ≤ Y^2 := by nlinarith
  have hmk : 2000 ≤ 2000*k := Nat.le_mul_of_pos_right _ hk
  have hexp : 2+(A+1800) ≤ M := by
    rw [Nat.add_left_comm]
    exact (Nat.add_le_add_left ((by decide : 2 + 1800 ≤ 2000).trans hmk) A).trans hM
  calc _ = 4 * Y^(A+1800) := by ring
       _ ≤ Y^2 * Y^(A+1800) := Nat.mul_le_mul_right _ h3
       _ = Y^(2+(A+1800)) := (pow_add ..).symm
       _ ≤ _ := Nat.pow_le_pow_right (Nat.le_trans (by decide : 1 ≤ 2) hY2) hexp

omit [Fintype I] [DecidableEq F] in
lemma patterns_le {Bm : ℕ} (h : ∀ f, PanelCost.size ((P f).width (ko f)) ≤ Bm) :
    Families.patterns K ≤ Bm := by
  refine Finset.sup_le fun f _ => ?_
  have := (panel_parameters ((P f).width (ko f))).1
  rw [Fintype.card_fun, Fintype.card_bool] at this
  exact this.trans (h f)

lemma listLength_le {ε : ℚ} (he : 0 < ε) (N H : ℕ) :
    Families.listLength N H ε ≤ 8 * (N + H) * ⌈1 / ε⌉₊ ^ 2 := by
  unfold Families.listLength
  rw [Nat.ceil_le]
  have hclog : ((Nat.clog 2 H : ℕ) : ℚ) ≤ H := by
    exact_mod_cast Nat.clog_le_of_le_pow (Nat.lt_two_pow_self).le
  have hc : 1 / ε ≤ ((⌈1 / ε⌉₊ : ℕ) : ℚ) := Nat.le_ceil _
  have e : 8 * ((N : ℚ) + (Nat.clog 2 H : ℕ)) / ε ^ 2 = 8 * ((N : ℚ) + (Nat.clog 2 H : ℕ)) * (1 / ε) ^ 2 := by
    field_simp
  rw [e]
  push_cast
  have h0 : 0 ≤ 1 / ε := by positivity
  gcongr

/-- **Corollary "Separate families" (bit cost).** The instrumented twin `cfamilies` returns the list
`famList` (`cfamilies_val`) and, for `H ≥ 1` families each satisfying the read bound and rational
`0 < ε ≤ 1`, costs at most `(H + 1)^60 · (L_max + B_max + ⌈1/ε⌉)^(famExpo O · 2^D)`, where
`L_max` is the largest family input length (including the common law and `ε`), `B_max` the largest
width product of one family, `D = max(d, q)`, and `famExpo O` depends only on the mean algorithm's
exponent. Every estimator call is charged by the instrumented Theorem 6 twin `cmixed` (with its
own oracle charges) plus the exact evaluation of the answers on the returned words. -/
theorem cfamilies_cost [Nonempty F] (hread : ∀ f, (P f).ReadBound (ko f) q R) {ε : ℚ}
    (he : 0 < ε) (hr : ε ≤ 1) :
    (cfamilies P O io ko js fo hp q he).cost ≤
      (Fintype.card F + 1) ^ 60 *
        ((univ.sup fun f => (P f).mixedSize p ε q) +
          (univ.sup fun f => PanelCost.size ((P f).width (ko f))) + ⌈1 / ε⌉₊) ^
          (famExpo O * 2 ^ (max d q)) := by
  let po := (FamilySetup.prepare fo ko io ε).val.po
  set Lm := univ.sup fun f => (P f).mixedSize p ε q with hLm
  set Bm := univ.sup fun f => PanelCost.size ((P f).width (ko f)) with hBm
  set E := ⌈1 / ε⌉₊ with hE
  set Y := Lm + Bm + E with hY
  set H := Fintype.card F with hH
  set A := 10 * (mixedExpo O + 1000) * 2 ^ max d q with hA
  obtain ⟨f0⟩ := ‹Nonempty F›
  have hLf : ∀ f, (P f).mixedSize p ε q ≤ Lm := fun f =>
    le_sup (f := fun f => (P f).mixedSize p ε q) (mem_univ f)
  have hBf : ∀ f, PanelCost.size ((P f).width (ko f)) ≤ Bm := fun f =>
    le_sup (f := fun f => PanelCost.size ((P f).width (ko f))) (mem_univ f)
  have hn0 : ∀ f, (P f).normSize q ≤ Lm := fun f =>
    le_trans (by simp only [MixedInput.mixedSize]; omega) (hLf f)
  have hL2 : 2 ≤ Lm := (P f0).nL_two (hn0 f0)
  have hY2 : 2 ≤ Y := by omega
  have hXY : ∀ f, (P f).mixedSize p ε q + E + PanelCost.size ((P f).width (ko f)) ≤ Y :=
    fun f => by have := hLf f; have := hBf f; omega
  have hsε : scalarBits ε ≤ Lm :=
    le_trans (by simp only [MixedInput.mixedSize]; omega) (hLf f0)
  have hsp : ∀ i, scalarBits (p i) ≤ Lm := fun i => by
    have := single_le_sum (f := fun i => scalarBits (p i)) (fun _ _ => Nat.zero_le _) (mem_univ i)
    exact le_trans (by simp only [MixedInput.mixedSize]; omega) (hLf f0)
  have hv : Fintype.card I ≤ Lm := (P f0).nL_card_I (hn0 f0)
  -- the estimator calls
  have hc : ∀ s x f, (ctable P O io ko js po hp q (Families.tolerance_pos (I := I) he) s x f).cost
      ≤ Y ^ A := fun s x f =>
    (ctable_cost P O io ko js po hp q hread he hr s x f).trans (Nat.pow_le_pow_left (hXY f) _)
  have hν : ∀ s x f o, Fits ((ctable P O io ko js po hp q (Families.tolerance_pos (I := I) he)
      s x f).val o) (2 * (2660 * Y + 1)) := by
    intro s x f o
    rw [ctable_val]
    refine (Families.eventFrequency_fits _ _).mono ?_
    set n := (P f).len io (ko f) (Families.tolerance_pos (I := I) he)
    have hn : n ≤ Y ^ 2660 := by
      have h1 := (P f).len_le (ko f) io (js f) (pinP p s x) q (Families.tolerance_pos (I := I) he)
      have h2 := pin_size P ko (p := p) q he s x f
      calc n ≤ _ := h1
        _ ≤ (((P f).mixedSize p ε q + ⌈1 / ε⌉₊ + PanelCost.size ((P f).width (ko f))) ^ 10) ^ 266 :=
          Nat.pow_le_pow_left h2 _
        _ ≤ (Y ^ 10) ^ 266 := Nat.pow_le_pow_left (Nat.pow_le_pow_left (hXY f) _) _
        _ = _ := by rw [← pow_mul]
    have hlog : Nat.log 2 n ≤ 2660 * Y := by
      by_cases h0 : n = 0
      · simp [h0]
      · refine (Nat.log_lt_of_lt_pow h0 ?_).le
        calc n ≤ Y ^ 2660 := hn
          _ < (2 ^ Y) ^ 2660 := Nat.pow_lt_pow_left Nat.lt_two_pow_self (by norm_num)
          _ = 2 ^ (2660 * Y) := by rw [← pow_mul, mul_comm]
    omega
  have hq : ∀ f y, ((P f).cans (ko f) (js f) y).cost ≤ MixedInput.cansB Lm := fun f y =>
    (P f).cans_cost (ko f) (js f) (hn0 f) y
  have hN : ∀ f, (po f).items.length ≤ Families.patterns K := fun f => by
    rw [(po f).length]; exact card_le_patterns f
  have hw : ∀ i b, Fits (bitLaw p i b) (Lm + 1) := fun i b => by
    cases b
    · have := Fits.one.sub (Fits.ofBits (hsp i))
      simpa [bitLaw] using this.mono (by omega)
    · simpa [bitLaw] using Fits.ofBits ((hsp i).trans (Nat.le_succ _))
  have hη : Fits (Families.rate ε) (scalarBits ε + 1) :=
    (Fits.ofBits le_rfl).div (Fits.nat (by norm_num : (2 : ℕ) ≤ 2 ^ 1))
  have hl : ∀ i : I, ((fun _ => mbools) i).tail.length + 1 ≤ 2 := fun _ => by simp [mbools]
  have hNY : Families.patterns K ≤ Y := by have := patterns_le P ko hBf; omega
  have hEY : E ≤ Y := by omega
  have hE1 : 1 ≤ E := Nat.ceil_pos.mpr (by positivity)
  have hLY : Lm + 1 ≤ Y := by omega
  have hsY : scalarBits ε + 1 ≤ Y := by omega
  have hvY : Fintype.card I ≤ Y := by omega
  have hmT := (listLength_le he (Families.patterns K) H).trans (fam_m_le (H := H) hY2 hNY hEY)
  have read (a : ℕ) : H + Y^a ≤ (H+1)*Y^a := by
    rw [Nat.add_mul, one_mul]
    exact Nat.add_le_add_right (Nat.le_mul_of_pos_right _ (Nat.one_le_pow _ _ (by omega))) _
  have hqT := (Nat.add_le_add_left (cansB_le hY2 (by omega : Lm ≤ Y)) H).trans (read 30)
  have ioY : io.items.length ≤ Y := by rw [io.length]; omega
  have prep (f : F) := ((P f).cprep_cost io (ko f) (js f) (hn0 f)).trans
    (MixedInput.root_poly hY2 ioY (show Lm ≤ Y by omega) le_rfl le_rfl).1
  have hbank : (preparedBank P io ko js fo q).cost ≤ H * (Y^256+1) := by
    change (Families.cfillD (Q := fun f => Option (MixedInput.Prepared I (K f) ((P f).Mk (ko f))))
      (fun f => do let z ← (P f).cprep io (ko f) (js f) q; pure (some z)) (fun _ => none) fo.items).cost ≤ _
    rw [show H = fo.items.length from fo.length.symm]
    refine Families.cfillD_cost _ _ _ ?_
    intro f
    simp only [bind_cost, pure_cost, add_zero]
    exact prep f
  have hD : A + 2000 * 2 ^ max d q ≤ famExpo O * 2 ^ max d q := by
    simp only [famExpo, hA]; ring_nf; omega
  have hA1 : 1 ≤ A := by
    have : 1 ≤ 2 ^ max d q := Nat.one_le_two_pow
    simp only [hA]; nlinarith
  obtain ⟨calls, arith⟩ := Families.arith_poly (fam_T (H := H) hY2 le_rfl).1
    (fam_T (H := H) hY2 le_rfl).2.2 ((fam_T hY2 hNY).2.1) ((fam_T hY2 hvY).2.1)
    ((fam_T hY2 hY2).2.1) hmT hqT ((fam_T hY2 hsY).2.1) (fam_e_le (H := H) hY2)
    ((fam_T hY2 hLY).2.1)
  have h := Families.clist_cost fo po (bitLaw p) (fun _ => mbools) io
    (cest := fun s x f => afterRead (Fintype.card F)
      (ctable P O io ko js po hp q (Families.tolerance_pos (I := I) he) s x f))
    (cout := fun f y => afterRead (Fintype.card F) ((P f).cans (ko f) (js f) y))
    (η := Families.rate ε) hη hw hν
    (fun s x f => (Nat.add_le_add_left (hc s x f) H).trans (read A))
    (fun f y => Nat.add_le_add_left (hq f y) H) hN hl
    (Families.listLength (Families.patterns K) (Fintype.card F) ε)
  rw [fo.length, io.length] at h
  rw [cfamilies_split]
  simp only [familyLoop, bind_cost, preparedBank_val, prepareLaw_val, law_projection, MixedInput.cansFrom_reference]
  have hlaw := MixedInput.law_price io hp hY2 ioY (show Lm ≤ Y by omega) hsp
  have setup : (preparedBank P io ko js fo q).cost + (prepareLaw io hp).cost ≤
      (H+1) * (Y^256+1) := by
    rw [Nat.succ_mul]
    exact Nat.add_le_add hbank (hlaw.trans (Nat.le_succ _))
  have prepCost : (FamilySetup.prepare fo ko io ε).cost ≤ (Y + H)^32 :=
    (FamilySetup.prepare_cost fo ko io (L := Lm + H) he (by omega) (by omega)
      (by omega)).trans (Nat.pow_le_pow_left (by have := patterns_le P ko hBf; omega) _)
  rw [← Nat.add_assoc (preparedBank P io ko js fo q).cost]
  exact fam_final hY2 Nat.one_le_two_pow hA1 hD (Nat.add_le_add prepCost (Nat.add_le_add setup
    (h.trans (Nat.add_le_add (Nat.mul_le_mul_right _ calls) arith))))

end FamilyCost

end ThresholdCounting.Mixed
