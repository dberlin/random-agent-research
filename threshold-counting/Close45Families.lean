module

public import ClockTheorem1
public import FamiliesCost
public import PatternRead

@[expose] public section

/-!
# Theorem 5: the closed bit-cost bound

`Families.family_cost` / `family_cost_poly` (FamiliesCost.lean) bound the cost of the algorithm
of Theorem 5 relative to an instrumented solver call `ccall` and an instrumented answer
evaluator `cans`.  Here both are built:

* `cans` evaluates the answers of one family on one word with the instrumented comparison
  `ProductPanel.ccompare` of the clocked Theorem 1;
* `ccall` runs the clocked Theorem 1 solver `ProductPanel.ctables` on the pinned law and reads
  off the empirical answer law, counting the matching words for every answer pattern.

`families_bit_cost` is the combined statement: the twin returns the list `Families.tableList`
of `Families.family_list` (whose conclusions are repeated), and its charge is at most
`(H+1)^60 · (L_max + B_max + ⌈1/ε⌉)^(188200 · 2^d)`.
-/

set_option exponentiation.threshold 4000

namespace ThresholdCounting.Close45
open Counted Finset ProductPanel Families

/-! ### Small arithmetic helpers -/

lemma sum_map_le_mul {P : Type} (k : ℕ) (l : List P) (F G : P → ℕ)
    (h : ∀ p ∈ l, F p ≤ k * G p) : (l.map F).sum ≤ k * (l.map G).sum := by
  induction l with
  | nil => simp
  | cons q qs ih =>
    have h1 := h q (by simp)
    have h2 := ih fun p hp => h p (List.mem_cons_of_mem _ hp)
    simp only [List.map_cons, List.sum_cons, Nat.mul_add]
    omega

lemma pow_add_pow_le' {X a b : ℕ} (hX : 2 ≤ X) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    X ^ a + X ^ b ≤ X ^ (a + b) := by
  rw [pow_add]
  have h1 : 2 ≤ X ^ a := hX.trans (Nat.le_self_pow (by omega) X)
  have h2 : 2 ≤ X ^ b := hX.trans (Nat.le_self_pow (by omega) X)
  nlinarith

lemma sum_ite_le_length' {α : Type} [DecidableEq α] (o : α) (l : List α) :
    (l.map fun b => if b = o then 1 else 0).sum ≤ l.length := by
  induction l with
  | nil => simp
  | cons b l ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    split_ifs <;> omega

set_option synthInstance.maxSize 100000 in
set_option synthInstance.maxHeartbeats 4000000 in
set_option maxHeartbeats 4000000 in
/-- The charge of the answer-law readout of one call. -/
lemma read_arith {X m : ℕ} (hX : 2 ≤ X) (hm : m ≤ X ^ 266) :
    X * (m * (patternReads m X + ThresholdCounting.opB m) + ThresholdCounting.opB m + 1) ≤ X ^ 1000 := by
  have : Fact (2 ≤ X) := ⟨hX⟩
  have : Fact (1 ≤ 1) := ⟨le_rfl⟩
  have : Pw X 1 m 266 0 := ⟨by simpa using hm⟩
  have : Pw X 1 X 1 0 := ⟨by simp⟩
  exact Pw.bound1 X _ hX (by decide)

set_option synthInstance.maxSize 100000 in
set_option synthInstance.maxHeartbeats 4000000 in
set_option maxHeartbeats 4000000 in
/-- The charge of evaluating one family's answers on one word. -/
lemma ans_arith {X kk nI V al lj : ℕ} (hX : 2 ≤ X) (hk : kk ≤ X) (hn : nI ≤ X)
    (hV : V ≤ 2 * X) (hal : al ≤ X) (hl : lj ≤ X) : kk * (cmpB nI al V lj + 1) ≤ X ^ 30 := by
  have : Fact (2 ≤ X) := ⟨hX⟩
  have : Fact (1 ≤ 1) := ⟨le_rfl⟩
  have : Pw X 1 kk 1 0 := ⟨by simpa using hk⟩
  have : Pw X 1 nI 1 0 := ⟨by simpa using hn⟩
  have : Pw X 1 al 1 0 := ⟨by simpa using hal⟩
  have : Pw X 1 lj 1 0 := ⟨by simpa using hl⟩
  have : Pw X 1 V 2 0 := ⟨by
    have h2 : 2 * X ≤ X ^ 2 := by nlinarith
    simpa using hV.trans h2⟩
  exact Pw.bound1 X _ hX (by decide)

set_option synthInstance.maxSize 100000 in
set_option synthInstance.maxHeartbeats 4000000 in
set_option maxHeartbeats 4000000 in
/-- The input of one pinned call is polynomial in the family's own `L + ⌈1/ε⌉ + B`. -/
lemma pin_arith {Z L v E B M : ℕ} (hZ : 2 ≤ Z) (hL : L ≤ Z) (hv : v ≤ L) (hE : E ≤ Z)
    (hB : B ≤ Z) (hM : M ≤ 128 * L) : M + 16 * (v + 1) * E + B ≤ Z ^ 10 := by
  have h1 : M + 16 * (v + 1) * E + B ≤ 128 * L + 16 * (L + 1) * E + B := by
    have : 16 * (v + 1) * E ≤ 16 * (L + 1) * E := by gcongr
    omega
  refine h1.trans ?_
  have : Fact (2 ≤ Z) := ⟨hZ⟩
  have : Fact (1 ≤ 1) := ⟨le_rfl⟩
  have : Pw Z 1 L 1 0 := ⟨by simpa using hL⟩
  have : Pw Z 1 E 1 0 := ⟨by simpa using hE⟩
  have : Pw Z 1 B 1 0 := ⟨by simpa using hB⟩
  exact Pw.bound1 Z _ hZ (by decide)

lemma T_bounds {H Y x : ℕ} (hY : 2 ≤ Y) (hx : x ≤ Y) :
    2 ≤ (H + 1) * Y ^ 30 ∧ x ≤ (H + 1) * Y ^ 30 ∧ H ≤ (H + 1) * Y ^ 30 := by
  have hY30 : 1 ≤ Y ^ 30 := Nat.one_le_pow _ _ (by omega)
  have hYY : Y ≤ Y ^ 30 := Nat.le_self_pow (by norm_num) Y
  have hYT : Y ^ 30 ≤ (H + 1) * Y ^ 30 := Nat.le_mul_of_pos_left _ (by omega)
  have hHT : H + 1 ≤ (H + 1) * Y ^ 30 := Nat.le_mul_of_pos_right _ hY30
  omega

lemma m_le_T {N H E Y : ℕ} (hY2 : 2 ≤ Y) (hN : N ≤ Y) (hE : E ≤ Y) :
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

lemma e_le_T {H Y : ℕ} (hY2 : 2 ≤ Y) : 2 * (2660 * Y + 1) ≤ (H + 1) * Y ^ 30 := by
  have a1 : 8192 ≤ Y ^ 29 := le_trans (by norm_num) (Nat.pow_le_pow_left hY2 29)
  have h1 : 8192 * Y ≤ Y ^ 30 := by
    calc 8192 * Y ≤ Y ^ 29 * Y := Nat.mul_le_mul_right _ a1
      _ = Y ^ 30 := by rw [← pow_succ]
  have h2 := (T_bounds (H := H) hY2 (le_refl Y)).2.1
  have hYT : Y ^ 30 ≤ (H + 1) * Y ^ 30 := Nat.le_mul_of_pos_left _ (by omega)
  omega

lemma final_arith {C H Y A k M : ℕ} (hY2 : 2 ≤ Y) (hk : 1 ≤ k) (hA : 1 ≤ A)
    (hM : A + 2000 * k ≤ M)
    (hC : C ≤ ((H + 1) * Y ^ 30) ^ 6 * Y ^ A + ((H + 1) * Y ^ 30) ^ 60) :
    C ≤ (H + 1) ^ 60 * Y ^ M := by
  have e6 : ((H + 1) * Y ^ 30) ^ 6 * Y ^ A = (H + 1) ^ 6 * Y ^ (180 + A) := by
    rw [mul_pow, ← pow_mul, pow_add]; ring
  have e60 : ((H + 1) * Y ^ 30) ^ 60 = (H + 1) ^ 60 * Y ^ 1800 := by rw [mul_pow, ← pow_mul]
  have hH6 : (H + 1) ^ 6 ≤ (H + 1) ^ 60 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have hfin : 180 + A + 1800 ≤ M := by
    have : 2000 ≤ 2000 * k := Nat.le_mul_of_pos_right _ hk
    omega
  calc _ ≤ _ := hC
    _ = (H + 1) ^ 6 * Y ^ (180 + A) + (H + 1) ^ 60 * Y ^ 1800 := by rw [e6, e60]
    _ ≤ (H + 1) ^ 60 * Y ^ (180 + A) + (H + 1) ^ 60 * Y ^ 1800 :=
        Nat.add_le_add_right (Nat.mul_le_mul_right _ hH6) _
    _ = (H + 1) ^ 60 * (Y ^ (180 + A) + Y ^ 1800) := by ring
    _ ≤ (H + 1) ^ 60 * Y ^ (180 + A + 1800) :=
        Nat.mul_le_mul_left _ (pow_add_pow_le' hY2 (by omega) (by norm_num))
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) hfin)

lemma listLength_le' {ε : ℚ} (he : 0 < ε) (N H : ℕ) :
    Families.listLength N H ε ≤ 8 * (N + H) * ⌈1 / ε⌉₊ ^ 2 := by
  unfold Families.listLength
  rw [Nat.ceil_le]
  have hclog : ((Nat.clog 2 H : ℕ) : ℚ) ≤ H := by
    exact_mod_cast Nat.clog_le_of_le_pow (Nat.lt_two_pow_self).le
  have hc : 1 / ε ≤ ((⌈1 / ε⌉₊ : ℕ) : ℚ) := Nat.le_ceil _
  have e : 8 * ((N : ℚ) + (Nat.clog 2 H : ℕ)) / ε ^ 2 =
      8 * ((N : ℚ) + (Nat.clog 2 H : ℕ)) * (1 / ε) ^ 2 := by field_simp
  rw [e]
  push_cast
  have h0 : 0 ≤ 1 / ε := by positivity
  gcongr

lemma scalarBits_pin {I : Type} {A : I → Type} [DecidableEq I] [∀ i, DecidableEq (A i)]
    (w : ∀ i, A i → ℚ) (s : Finset I) (x : Word A) (i : I) (b : A i) :
    scalarBits (Families.pin w s x i b) ≤ scalarBits (w i b) + 2 := by
  unfold Families.pin
  split_ifs
  · simp [scalarBits]
  · simp [scalarBits]
  · omega

/-! ### The instrumented call and answer evaluation -/

section Call
variable {I : Type} {A : I → Type} [DecidableEq I] [∀ i, DecidableEq (A i)]
    [Fintype I] [∀ i, Fintype (A i)]
    {F : Type} [Fintype F] [DecidableEq F] {K : F → Type} [∀ i, Fintype (K i)]
    [∀ i, DecidableEq (K i)] {J : ∀ i, K i → Type} [∀ i k, Fintype (J i k)] {d : ℕ}

variable (letters : ∀ i, Roster (A i)) (io : Order I) (ko : ∀ i, Order (K i))
    (js : ∀ i k, Order (J i k)) (po : ∀ i, Order (K i → Bool))
    (f : ∀ i k, J i k → RationalTable A d) (a : ∀ i, K i → ℚ)

/-- The answers of family `i` on one word, evaluated comparison by comparison with the
instrumented original comparison of the clocked Theorem 1. -/
def cans (i : F) (x : Word A) : Counted (K i → Bool) :=
  cfillD (fun k => ccompare letters io (js i) (f i) (a i) x k) (fun _ => false) (ko i).items

omit [(i : I) → DecidableEq (A i)] [Fintype I] [(i : I) → Fintype (A i)] [(i : F) → Fintype (K i)] in
omit [Fintype F] [DecidableEq F] in
lemma cans_val (i : F) (x : Word A) :
    (cans letters io ko js f a i x).val = Families.answers f a i x := by
  rw [cans, cfillD_val _ _ (ko i)]
  funext k
  exact ccompare_val letters io (js i) (f i) (a i) x k

omit [(i : I) → DecidableEq (A i)] in
omit [Fintype F] [DecidableEq F] in
lemma cans_cost {alpha lj : ℕ} (ha : ∀ i, (letters i).items.length ≤ alpha) (i : F)
    (hl : ∀ k, (js i k).items.length ≤ lj) (x : Word A) :
    (cans letters io ko js f a i x).cost ≤
      (ko i).items.length * (cmpB (Fintype.card I) alpha (tableBits (f i) (a i)) lj + 1) :=
  cfillD_cost _ _ _ fun k => ccompare_cost ha io (js i) hl (f i) (a i) x k

/-- **One Theorem 1 call with the answer-law readout.**  The clocked Theorem 1 solver
`ctables` returns the list of words together with all answers of family `i` on them; for every
answer pattern the matching words are counted (including row and bit reads) and the count
is divided by the length of the list. -/
def ccall {τ : ℚ} (hτ : 0 < τ) (μ : ∀ i, A i → ℚ) (i : F) : Counted ((K i → Bool) → ℚ) := do
  (ctables μ letters io (ko i) (js i) hτ (f i) (a i)).readout fun m R => do
    cfillD (Q := fun _ : K i → Bool => ℚ) (fun o => do
        let c ← csumN (fun j => do
          tick (patternReads m (Fintype.card (K i)))
          pure (if R.2 j = o then 1 else 0))
          (List.finRange m)
        cdiv (c : ℚ) ((m : ℕ) : ℚ)) (fun _ => 0) (po i).items

omit [Fintype F] [DecidableEq F] in
lemma ccall_val {τ : ℚ} (hτ : 0 < τ) (μ : ∀ i, A i → ℚ) (i : F) :
    (ccall letters io ko js po f a hτ μ i).val = callLaw letters io ko js f a hτ μ i := by
  have hv := (ctables_val μ letters io (ko i) (js i) hτ (f i) (a i)).2
  simp only [ccall, SizedRun.readout_eq, bind_val, cfillD_val, csumN_val, pure_val, cdiv_val]
  funext o
  exact pattern_read (solverCall letters io ko js f a hτ μ i).1 (Families.answers f a i)
    (ctables μ letters io (ko i) (js i) hτ (f i) (a i)).val.2 o (fun j => funext (hv j))

/-- The input charge of one call: the Theorem 1 input length, the reciprocal tolerance and the
product of the bit widths. -/
abbrev callSize (μ : ∀ i, A i → ℚ) (τ : ℚ) (i : F) : ℕ :=
  tableInputSize μ letters io (ko i) (js i) (f i) (a i) τ + ⌈1 / τ⌉₊ +
    PanelCost.size (widths (f i) (a i))

omit [Fintype F] [DecidableEq F] in
theorem ccall_cost {τ : ℚ} (hτ : 0 < τ) (μ : ∀ i, A i → ℚ) (i : F) :
    (ccall letters io ko js po f a hτ μ i).cost ≤
      callSize letters io ko js f a μ τ i ^ (18620 * 2 ^ d + 1000) := by
  set X := callSize letters io ko js f a μ τ i with hX
  have hL2 : 2 ≤ tableInputSize μ letters io (ko i) (js i) (f i) (a i) τ :=
    tis_two μ letters io (ko i) (js i) (f i) (a i) τ
  have hX2 : 2 ≤ X := by rw [hX]; unfold callSize; omega
  set m := outCount io (ko i) hτ (f i) (a i) with hm
  have hmX : m ≤ X ^ 266 := outCount_le μ letters io (ko i) (js i) hτ (f i) (a i)
  have hcard : Fintype.card (K i) ≤ X := by
    have h1 : (ko i).items.length ≤ tableInputSize μ letters io (ko i) (js i) (f i) (a i) τ :=
      tis_ko μ letters io (ko i) (js i) (f i) (a i) τ
    have h2 : Fintype.card (K i) = (ko i).items.length := (ko i).length.symm
    rw [hX]; unfold callSize; omega
  have hpo : (po i).items.length ≤ X := by
    rw [(po i).length]
    have := (panel_parameters (widths (f i) (a i))).1
    rw [hX]; unfold callSize PanelCost.size; omega
  -- the solver
  have c1 : (ctables μ letters io (ko i) (js i) hτ (f i) (a i)).cost ≤ X ^ (18620 * 2 ^ d) :=
    (tables_bit_cost μ letters io (ko i) (js i) hτ (f i) (a i)).2
  -- the readout
  have hone : ∀ (As : Fin m → K i → Bool) (o : K i → Bool),
      ((do
        let c ← csumN (fun j => do
          tick (patternReads m (Fintype.card (K i)))
          pure (if As j = o then 1 else 0)) (List.finRange m)
        cdiv (c : ℚ) ((m : ℕ) : ℚ)) : Counted ℚ).cost ≤
        m * (patternReads m X + ThresholdCounting.opB m) + ThresholdCounting.opB m := by
    intro As o
    have hsum : ((List.finRange m).map fun j => ((do
        tick (patternReads m (Fintype.card (K i)))
        pure (if As j = o then 1 else 0) : Counted ℕ)).val).sum ≤ m := by
      simp only [bind_val, pure_val]
      have h := sum_ite_le_length' o ((List.finRange m).map As)
      rw [List.map_map] at h
      simpa [Function.comp_def] using h
    have h1 := csumN_cost (fun j => (do
        tick (patternReads m (Fintype.card (K i)))
        pure (if As j = o then 1 else 0) : Counted ℕ)) (List.finRange m) (c := patternReads m X)
      (G := m) (fun _ _ => by
        simpa only [bind_cost, tick_cost, pure_cost, Nat.add_zero] using patternReads_le m hcard)
      (hsum.trans (le_two_pow_self m))
    have h2 : opCost (((csumN (fun j => (do
        tick (patternReads m (Fintype.card (K i)))
        pure (if As j = o then 1 else 0) : Counted ℕ)) (List.finRange m)).val : ℕ) : ℚ)
        ((m : ℕ) : ℚ) ≤ ThresholdCounting.opB m :=
      opCost_fits (Fits.natLe (by rw [csumN_val]; exact hsum)) (Fits.natSelf m)
    simp only [bind_cost, cdiv_cost]
    rw [List.length_finRange] at h1
    omega
  have c2 : ∀ As : Fin m → K i → Bool,
      (cfillD (Q := fun _ : K i → Bool => ℚ) (fun o => (do
        let c ← csumN (fun j => do
          tick (patternReads m (Fintype.card (K i)))
          pure (if As j = o then 1 else 0)) (List.finRange m)
        cdiv (c : ℚ) ((m : ℕ) : ℚ) : Counted ℚ)) (fun _ => 0) (po i).items).cost ≤
        X * (m * (patternReads m X + ThresholdCounting.opB m) + ThresholdCounting.opB m + 1) := fun As =>
    (cfillD_cost _ _ _ fun o => hone As o).trans (Nat.mul_le_mul_right _ hpo)
  have hread := read_arith hX2 hmX
  have total : (ccall letters io ko js po f a hτ μ i).cost ≤
      X ^ (18620 * 2 ^ d) + X ^ 1000 := by
    simp only [ccall, SizedRun.readout_eq, bind_cost]
    exact (Nat.add_le_add c1 ((c2 _).trans hread))
  refine total.trans (pow_add_pow_le' hX2 ?_ (by norm_num))
  have : 1 ≤ 2 ^ d := Nat.one_le_two_pow
  nlinarith

end Call

/-! ### Sizes of the pinned calls -/

section Sizes
variable {I : Type} {A : I → Type} [DecidableEq I] [∀ i, DecidableEq (A i)]
    [Fintype I] [∀ i, Fintype (A i)]
    {F : Type} [Fintype F] [DecidableEq F] {K : F → Type} [∀ i, Fintype (K i)]
    [∀ i, DecidableEq (K i)] {J : ∀ i, K i → Type} [∀ i k, Fintype (J i k)] {d : ℕ}

variable (w : ∀ i, A i → ℚ) (letters : ∀ i, Roster (A i)) (io : Order I)
    (ko : ∀ i, Order (K i)) (js : ∀ i k, Order (J i k))
    (f : ∀ i k, J i k → RationalTable A d) (a : ∀ i, K i → ℚ)

omit [Fintype I] [Fintype F] [DecidableEq F] [(i : F) → Fintype (K i)] [(i : F) → DecidableEq (K i)] [(i : F) → (k : K i) → Fintype (J i k)] in
/-- Pinning the law and lowering the tolerance multiplies the input length by at most three
and adds the encoding of the new tolerance. -/
lemma tis_pin (ε τ : ℚ) (s : Finset I) (x : Word A) (i : F) :
    tableInputSize (Families.pin w s x) letters io (ko i) (js i) (f i) (a i) τ ≤
      3 * tableInputSize w letters io (ko i) (js i) (f i) (a i) ε + scalarBits τ := by
  have key : ∀ i0 : I,
      ((letters i0).items.map fun b => 1 + scalarBits (Families.pin w s x i0 b)).sum ≤
        3 * ((letters i0).items.map fun b => 1 + scalarBits (w i0 b)).sum :=
    fun i0 => sum_map_le_mul 3 _ _ _ fun b _ => by
      have := scalarBits_pin w s x i0 b
      omega
  have outer :
      (io.items.map fun i0 =>
          ((letters i0).items.map fun b => 1 + scalarBits (Families.pin w s x i0 b)).sum).sum ≤
        3 * (io.items.map fun i0 =>
          ((letters i0).items.map fun b => 1 + scalarBits (w i0 b)).sum).sum :=
    sum_map_le_mul 3 _ _ _ fun i0 _ => key i0
  unfold tableInputSize
  omega

end Sizes

/-! ### The combined theorem -/

section Final
variable {I : Type} {A : I → Type} [DecidableEq I] [∀ i, DecidableEq (A i)]
    [Fintype I] [∀ i, Fintype (A i)]
    {F : Type} [Fintype F] [DecidableEq F] [Nonempty F] {K : F → Type} [∀ i, Fintype (K i)]
    [∀ i, DecidableEq (K i)] {J : ∀ i, K i → Type} [∀ i k, Fintype (J i k)] {d : ℕ}

variable (w : ∀ i, A i → ℚ) (letters : ∀ i, Roster (A i)) (io : Order I)
    (ko : ∀ i, Order (K i)) (js : ∀ i k, Order (J i k)) (po : ∀ i, Order (K i → Bool))
    (fo : Order F) (f : ∀ i k, J i k → RationalTable A d) (a : ∀ i, K i → ℚ)

/-- `L_max`: the largest Theorem 1 input length of a single family, including the common law
and the precision. -/
abbrev maxInput (ε : ℚ) : ℕ :=
  univ.sup fun i => tableInputSize w letters io (ko i) (js i) (f i) (a i) ε

/-- `B_max`: the largest product of bit widths inside a single family. -/
abbrev maxWidth : ℕ := univ.sup fun i : F => PanelCost.size (widths (f i) (a i))

omit [DecidableEq F] [(i : F) → DecidableEq (K i)] in
/-- The input of one pinned call is at most the tenth power of the family's own
`L_max + B_max + ⌈1/ε⌉`. -/
lemma pinned_callSize {ε : ℚ} (he : 0 < ε) (s : Finset I) (x : Word A) (i : F) :
    callSize letters io ko js f a (Families.pin w s x) (Families.tolerance I ε) i ≤
      (maxInput w letters io ko js f a ε + maxWidth f a + ⌈1 / ε⌉₊) ^ 10 := by
  classical
  obtain ⟨i0⟩ := ‹Nonempty F›
  set Lm := maxInput w letters io ko js f a ε with hLm
  set Bm := maxWidth f a with hBm
  set E := ⌈1 / ε⌉₊ with hE
  set Y := Lm + Bm + E with hY
  have hLf : ∀ j : F, tableInputSize w letters io (ko j) (js j) (f j) (a j) ε ≤ Lm := fun j =>
    le_sup (f := fun j => tableInputSize w letters io (ko j) (js j) (f j) (a j) ε) (mem_univ j)
  have hBf : ∀ j : F, PanelCost.size (widths (f j) (a j)) ≤ Bm := fun j =>
    le_sup (f := fun j : F => PanelCost.size (widths (f j) (a j))) (mem_univ j)
  have hL2 : 2 ≤ Lm := (tis_two w letters io (ko i0) (js i0) (f i0) (a i0) ε).trans (hLf i0)
  have hY2 : 2 ≤ Y := by omega
  have hv : Fintype.card I ≤ Lm :=
    (tis_io w letters io (ko i0) (js i0) (f i0) (a i0) ε).trans (hLf i0)
  have hsε : scalarBits ε ≤ Lm :=
    (tis_eps w letters io (ko i0) (js i0) (f i0) (a i0) ε).trans (hLf i0)
  have h16 : Fits (16 * ((Fintype.card I : ℚ) + 1)) (16 * (Fintype.card I + 1)) := by
    have := Fits.natSelf (16 * (Fintype.card I + 1))
    push_cast at this
    exact this
  have hsτ : scalarBits (Families.tolerance I ε) ≤
      2 * (scalarBits ε + 16 * (Fintype.card I + 1) + 1) :=
    ((Fits.ofBits (le_refl (scalarBits ε))).div h16).bits
  have hceil : ⌈1 / Families.tolerance I ε⌉₊ ≤ 16 * (Fintype.card I + 1) * E := by
    have hc : ε⁻¹ ≤ ((E : ℕ) : ℚ) := by rw [hE, ← one_div]; exact Nat.le_ceil _
    have e : Families.tolerance I ε =
        ε / (((16 : ℕ) : ℚ) * ((Fintype.card I + 1 : ℕ) : ℚ)) := by
      unfold Families.tolerance; push_cast; rfl
    rw [e]
    exact ceil_scaled_le (m := 16) (c := Fintype.card I + 1) (M := Fintype.card I + 1)
      le_rfl hc he
  have hpin := tis_pin w letters io ko js f a ε (Families.tolerance I ε) s x i
  have hLi := hLf i
  have hM : tableInputSize (Families.pin w s x) letters io (ko i) (js i) (f i) (a i)
      (Families.tolerance I ε) ≤ 128 * Lm := by omega
  have harith := pin_arith (Z := Y) (L := Lm) (v := Fintype.card I) (E := E)
    (B := PanelCost.size (widths (f i) (a i)))
    (M := tableInputSize (Families.pin w s x) letters io (ko i) (js i) (f i) (a i)
      (Families.tolerance I ε))
    hY2 (by omega) hv (by omega) (by have := hBf i; omega) hM
  unfold callSize
  omega

lemma mul_le_T {H Y c x : ℕ} (hY : 2 ≤ Y) (hc : c ≤ 2 ^ 29) (hx : x ≤ c * Y) :
    x ≤ (H + 1) * Y ^ 30 := by
  have h1 : c * Y ≤ Y ^ 29 * Y := Nat.mul_le_mul_right _ (hc.trans (Nat.pow_le_pow_left hY 29))
  have h2 : Y ^ 29 * Y = Y ^ 30 := by rw [← pow_succ]
  have h3 : Y ^ 30 ≤ (H + 1) * Y ^ 30 := Nat.le_mul_of_pos_left _ (by omega)
  omega

/-- The instrumented algorithm of Theorem 5: the list of `Families.clist` with every
conditional answer law supplied by one clocked Theorem 1 call on the pinned law, and the
answers evaluated by `cans`. -/
def cfamList {ε : ℚ} (he : 0 < ε) : Counted (List (Word A)) :=
  Families.clist fo po w letters io
    (fun s x i => ccall letters io ko js po f a (Families.tolerance_pos (I := I) he)
      (Families.pin w s x) i)
    (fun i y => cans letters io ko js f a i y) (Families.rate ε)
    (Families.listLength (Families.patterns K) (Fintype.card F) ε)

set_option maxHeartbeats 2000000 in
/-- **Theorem 5, closed.**  `H = |F| ≥ 1` families of rational-table comparisons of scope at
most `d` on one finite product space with rational product law `w`, and `0 < ε ≤ 1`.  The
deterministic list `Families.tableList` of `⌈8(K + ⌈log₂ H⌉)/ε²⌉` words consists of supported
words and approximates the answer law of *each* family within `ε` on every event; the
instrumented algorithm `cfamList` returns exactly that list (latest word first) and is charged at
most `(H+1)^60 · (L_max + B_max + ⌈1/ε⌉)^(198200 · 2^d)`, where `L_max` is the largest Theorem 1
input length of one family (including the common law and the precision) and `B_max` the largest
product of bit widths inside one family.  No product of widths across families is charged. -/
theorem families_bit_cost (hw : ∀ i b, 0 ≤ w i b) (total : ∀ i, ∑ b, w i b = 1) {ε : ℚ}
    (he : 0 < ε) (hr : ε ≤ 1) :
    ((∀ j, 0 < wordMass w (Families.tableList w letters io ko js f a he j)) ∧
      ∀ (i : F) (event : (K i → Bool) → Bool),
        |eventFrequency (Families.tableList w letters io ko js f a he)
            (event ∘ Families.answers f a i) -
          eventMass w (event ∘ Families.answers f a i)| ≤ ε) ∧
    (cfamList w letters io ko js po fo f a he).val =
      (List.ofFn (Families.tableList w letters io ko js f a he)).reverse ∧
    (cfamList w letters io ko js po fo f a he).cost ≤
      (Fintype.card F + 1) ^ 60 *
        (maxInput w letters io ko js f a ε + maxWidth f a + ⌈1 / ε⌉₊) ^ (198200 * 2 ^ d) := by
  classical
  obtain ⟨i0⟩ := ‹Nonempty F›
  set τ := Families.tolerance I ε with hτdef
  have hτ : 0 < τ := Families.tolerance_pos (I := I) he
  set Lm := maxInput w letters io ko js f a ε with hLm
  set Bm := maxWidth f a with hBm
  set E := ⌈1 / ε⌉₊ with hE
  set Y := Lm + Bm + E with hY
  have hLf : ∀ j : F, tableInputSize w letters io (ko j) (js j) (f j) (a j) ε ≤ Lm := fun j =>
    le_sup (f := fun j => tableInputSize w letters io (ko j) (js j) (f j) (a j) ε) (mem_univ j)
  have hBf : ∀ j : F, PanelCost.size (widths (f j) (a j)) ≤ Bm := fun j =>
    le_sup (f := fun j : F => PanelCost.size (widths (f j) (a j))) (mem_univ j)
  have hL2 : 2 ≤ Lm := (tis_two w letters io (ko i0) (js i0) (f i0) (a i0) ε).trans (hLf i0)
  have hY2 : 2 ≤ Y := by omega
  have hLY : Lm ≤ Y := by omega
  have hBY : Bm ≤ Y := by omega
  have hEY : E ≤ Y := by omega
  -- correctness
  have hcorrect := Families.family_list w letters io ko js f a he hw total hr
  -- the value of the twin
  have hval : (cfamList w letters io ko js po fo f a he).val =
      (List.ofFn (Families.tableList w letters io ko js f a he)).reverse := by
    rw [cfamList, Families.ofFn_tableList]
    exact Families.clist_val fo po w letters io
      (est := Families.tableEstimator letters io ko js f a hτ w)
      (fun s x i => ccall_val letters io ko js po f a hτ (Families.pin w s x) i)
      (fun i y => cans_val letters io ko js f a i y) (Families.rate ε) _
  refine ⟨hcorrect, hval, ?_⟩
  -- the charge of one call
  set AE := 10 * (18620 * 2 ^ d + 1000) with hA
  have hc : ∀ (s : Finset I) (x : Word A) (i : F),
      (ccall letters io ko js po f a hτ (Families.pin w s x) i).cost ≤ Y ^ AE := by
    intro s x i
    refine (ccall_cost letters io ko js po f a hτ (Families.pin w s x) i).trans ?_
    calc callSize letters io ko js f a (Families.pin w s x) τ i ^ (18620 * 2 ^ d + 1000)
        ≤ (Y ^ 10) ^ (18620 * 2 ^ d + 1000) :=
          Nat.pow_le_pow_left (pinned_callSize w letters io ko js f a he s x i) _
      _ = Y ^ AE := by rw [← pow_mul]
  -- the length of the returned lists
  have hlen : ∀ i : F, Families.callLength io ko f a hτ i ≤ Y ^ 2660 := by
    intro i
    have e : Families.callLength io ko f a hτ i = outCount io (ko i) hτ (f i) (a i) := rfl
    rw [e]
    calc outCount io (ko i) hτ (f i) (a i)
        ≤ callSize letters io ko js f a (Families.pin w ∅ (fun j => (letters j).head)) τ i ^ 266 :=
          outCount_le (Families.pin w ∅ fun j => (letters j).head) letters io (ko i) (js i) hτ
            (f i) (a i)
      _ ≤ (Y ^ 10) ^ 266 := Nat.pow_le_pow_left
          (pinned_callSize w letters io ko js f a he ∅ (fun j => (letters j).head) i) _
      _ = Y ^ 2660 := by rw [← pow_mul]
  -- bits of the estimated laws
  set e := 2 * (2660 * Y + 1) with hedef
  have hν : ∀ (s : Finset I) (x : Word A) (i : F) (o : K i → Bool),
      Fits ((ccall letters io ko js po f a hτ (Families.pin w s x) i).val o) e := by
    intro s x i o
    rw [ccall_val]
    refine (Families.callLaw_fits letters io ko js f a hτ (Families.pin w s x) i o).mono ?_
    have hlog : Nat.log 2 (Families.callLength io ko f a hτ i) ≤ 2660 * Y := by
      by_cases h0 : Families.callLength io ko f a hτ i = 0
      · simp [h0]
      · refine (Nat.log_lt_of_lt_pow h0 ?_).le
        calc Families.callLength io ko f a hτ i ≤ Y ^ 2660 := hlen i
          _ < (2 ^ Y) ^ 2660 := Nat.pow_lt_pow_left Nat.lt_two_pow_self (by norm_num)
          _ = 2 ^ (2660 * Y) := by rw [← pow_mul, mul_comm]
    omega
  -- the charge of evaluating one family's answers
  have hal : ∀ j : I, (letters j).items.length ≤ Lm := fun j =>
    (tis_letters w letters io (ko i0) (js i0) (f i0) (a i0) ε j).trans (hLf i0)
  have hq : ∀ (i : F) (y : Word A), (cans letters io ko js f a i y).cost ≤ Y ^ 30 := by
    intro i y
    refine (cans_cost letters io ko js f a (fun j => (hal j).trans hLY) i
      (fun k => ((tis_js w letters io (ko i) (js i) (f i) (a i) ε k).trans
        ((hLf i).trans hLY))) y).trans ?_
    refine ans_arith hY2 ?_ ?_ ?_ le_rfl le_rfl
    · have h1 : (ko i).items.length ≤ tableInputSize w letters io (ko i) (js i) (f i) (a i) ε :=
        tis_ko w letters io (ko i) (js i) (f i) (a i) ε
      have := hLf i
      omega
    · have h1 : Fintype.card I ≤ tableInputSize w letters io (ko i) (js i) (f i) (a i) ε :=
        tis_io w letters io (ko i) (js i) (f i) (a i) ε
      have := hLf i
      omega
    · have h1 := tis_bits w letters io (ko i) (js i) (f i) (a i) ε
      have := hLf i
      omega
  -- the remaining hypotheses of `Families.clist_cost`
  have hN : ∀ i : F, (po i).items.length ≤ Families.patterns K := fun i => by
    rw [(po i).length, Fintype.card_fun, Fintype.card_bool]
    exact le_sup (f := fun i => 2 ^ Fintype.card (K i)) (mem_univ i)
  have hlA : ∀ j : I, (letters j).tail.length + 1 ≤ Lm := fun j => by
    have h := hal j
    simpa [Roster.items] using h
  have hwF : ∀ (j : I) (b : A j), Fits (w j b) Lm := fun j b =>
    Fits.ofBits ((tis_weight w letters io (ko i0) (js i0) (f i0) (a i0) ε j b).trans (hLf i0))
  have h := Families.clist_cost fo po w letters io
    (cest := fun s x i => ccall letters io ko js po f a hτ (Families.pin w s x) i)
    (cout := fun i y => cans letters io ko js f a i y) (η := Families.rate ε)
    (Fits.of_bits _) hwF hν hc hq hN hlA
    (Families.listLength (Families.patterns K) (Fintype.card F) ε)
  rw [fo.length, io.length] at h
  -- all parameters are at most `T`
  set T := (Fintype.card F + 1) * Y ^ 30 with hT
  have hpat : Families.patterns K ≤ Bm := by
    refine Finset.sup_le fun i _ => ?_
    have h1 := (panel_parameters (widths (f i) (a i))).1
    rw [Fintype.card_fun, Fintype.card_bool] at h1
    exact h1.trans (hBf i)
  have hT2 := (T_bounds (H := Fintype.card F) hY2 (le_refl Y)).1
  have hHT := (T_bounds (H := Fintype.card F) hY2 (le_refl Y)).2.2
  have hNT : Families.patterns K ≤ T := (T_bounds (H := Fintype.card F) hY2 (by omega : Families.patterns K ≤ Y)).2.1
  have hvT : Fintype.card I ≤ T := by
    have h1 : Fintype.card I ≤ Lm :=
      (tis_io w letters io (ko i0) (js i0) (f i0) (a i0) ε).trans (hLf i0)
    exact (T_bounds (H := Fintype.card F) hY2 (by omega : Fintype.card I ≤ Y)).2.1
  have halT : Lm ≤ T := (T_bounds (H := Fintype.card F) hY2 hLY).2.1
  have hmT : Families.listLength (Families.patterns K) (Fintype.card F) ε ≤ T := by
    have h1 := listLength_le' he (Families.patterns K) (Fintype.card F)
    rw [← hE] at h1
    have h2 := m_le_T (H := Fintype.card F) hY2 (by omega : Families.patterns K ≤ Y) hEY
    omega
  have hqT : Y ^ 30 ≤ T := Nat.le_mul_of_pos_left _ (by omega)
  have hsT : scalarBits (Families.rate ε) ≤ T := by
    have hfit : Fits (Families.rate ε) (scalarBits ε + 1) := by
      have : Fits ((2 : ℕ) : ℚ) 1 := Fits.nat (by norm_num)
      have h2 : Fits (2 : ℚ) 1 := by simpa using this
      exact (Fits.of_bits ε).div h2
    have hb := hfit.bits
    have hsε : scalarBits ε ≤ Lm :=
      (tis_eps w letters io (ko i0) (js i0) (f i0) (a i0) ε).trans (hLf i0)
    exact mul_le_T (H := Fintype.card F) (c := 8) hY2 (by norm_num) (by omega)
  have heT : e ≤ T := e_le_T (H := Fintype.card F) hY2
  obtain ⟨calls, arith⟩ := Families.arith_poly hT2 hHT hNT hvT halT hmT hqT hsT heT halT
  have hfin : (cfamList w letters io ko js po fo f a he).cost ≤ T ^ 6 * Y ^ AE + T ^ 60 := by
    rw [cfamList]
    exact h.trans (Nat.add_le_add (Nat.mul_le_mul_right _ calls) arith)
  refine final_arith (k := 2 ^ d) hY2 Nat.one_le_two_pow ?_ ?_ hfin
  · rw [hA]
    have h1 : 1 ≤ 2 ^ d := Nat.one_le_two_pow
    generalize 2 ^ d = t at h1 ⊢
    omega
  · rw [hA]
    have h1 : 1 ≤ 2 ^ d := Nat.one_le_two_pow
    generalize 2 ^ d = t at h1 ⊢
    omega

end Final

end ThresholdCounting.Close45
