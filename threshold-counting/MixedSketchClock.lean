module

public import MixedSketchSize
public import SketchClock

@[expose] public section

/-!
# Parity recovery: the instrumented algorithm and its cost

One slice is the instrumented Theorem 6 list for the doubled instance (`cmixed`), followed by
the exact evaluation of its four answers on every returned word (`cans`) and the two
frequencies. The search and the binary elimination are the generic instrumented programs of
`SketchClock.lean`.
-/

set_option exponentiation.threshold 100000

namespace ThresholdCounting.Mixed
open Counted Finset ProductPanel Sketch

lemma sum_finRange {m : ℕ} (f : Fin m → ℕ) : ((List.finRange m).map f).sum = ∑ j, f j := by
  rw [← List.sum_toFinset _ (List.nodup_finRange m)]
  congr 1
  ext j
  simp

lemma eventFrequency_card {I : Type} {A : I → Type} {m : ℕ} (D : Fin m → Word A)
    (p : Word A → Bool) :
    eventFrequency D p = ((univ.filter fun j => p (D j) = true).card : ℚ) / m := by
  unfold eventFrequency
  rw [← sum_filter, sum_const, nsmul_eq_mul, div_eq_mul_inv]

/-- The last row uses the computed successor rather than a second comparison
with the lower endpoint. -/
def sliceThresholds (θ : ℚ) (l : ℕ) (high : ℚ) : Slot → ℚ
  | .left | .right => θ
  | .low => l
  | .high => high

lemma sliceThresholds_eq (θ : ℚ) (l : ℕ) :
    sliceThresholds θ l ((l : ℚ) + 1) = thresholds θ l := by
  funext s; cases s <;> rfl

/-- Materialize the two copied comparisons and the unary pair. For each
input cell both copies can scan all coordinate labels, including the two
sides of a dense parity mask. The two unary lists have `2*n` cells each;
each construction reads the prefix and writes its label, scope and two
entries. Four more records store the comparison headers and thresholds. -/
abbrev doubleReads (L n : ℕ) : ℕ :=
  2 * L * (4*n + 8) + 4*n * (n + 8) + 4 * (2*n + 8)

/-- Compute the tolerance and the strict upper endpoint of one integer slice. -/
def sliceNumbers (τ : ℚ) (j l : ℕ) : Counted (ℚ × ℚ) := do
  let sq ← cmul τ τ
  let twice ← cmul 2 j
  let width ← cadd twice 1
  let den ← cmul 16 width
  let eps ← cdiv sq den
  let high ← cadd l 1
  pure (eps, high)

lemma sliceNumbers_val (τ : ℚ) (j l : ℕ) :
    (sliceNumbers τ j l).val = (tol τ j, (l : ℚ) + 1) := by
  simp only [sliceNumbers, bind_val, cmul_val, cadd_val, cdiv_val, pure_val, tol, pow_two]

/-- The loop receives both computed rationals. The equalities transport
only proofs and the dependent type of the succinct comparison. -/
def withSlice {α : Type} {τ : ℚ} (hτ : 0 < τ) (θ : ℚ) (L n j l : ℕ)
    (k : ∀ ε : ℚ, 0 < ε → ∀ a : Slot → ℚ, a = thresholds θ l → Counted α) : Counted α :=
  let p := sliceNumbers τ j l
  let run := k p.val.1 (by unfold p; rw [sliceNumbers_val]; exact tol_pos hτ j)
    (sliceThresholds θ l p.val.2) (by unfold p; rw [sliceNumbers_val]; exact sliceThresholds_eq _ _)
  ⟨run.val, (doubleReads L n + p.cost) + run.cost⟩

lemma withSlice_eq {α : Type} {τ : ℚ} (hτ : 0 < τ) (θ : ℚ) (L n j l : ℕ)
    (k : ∀ ε : ℚ, 0 < ε → ∀ a : Slot → ℚ, a = thresholds θ l → Counted α) :
    let r := k (tol τ j) (tol_pos hτ j) (thresholds θ l) rfl
    withSlice hτ θ L n j l k = ⟨r.val, (doubleReads L n + (sliceNumbers τ j l).cost) + r.cost⟩ := by
  have e (v : ℚ) (hv : v = tol τ j) (a : Slot → ℚ) (ha : a = thresholds θ l) :
      k v (hv.symm ▸ tol_pos hτ j) a ha = k (tol τ j) (tol_pos hτ j) (thresholds θ l) rfl := by
    subst v a; rfl
  have ep := congrArg Prod.fst (sliceNumbers_val τ j l)
  have ea : sliceThresholds θ l (sliceNumbers τ j l).val.2 = thresholds θ l := by
    rw [sliceNumbers_val]; exact sliceThresholds_eq _ _
  simp only [withSlice, e _ ep _ ea]

set_option maxHeartbeats 1500000 in
set_option synthInstance.maxSize 100000 in
set_option synthInstance.maxHeartbeats 1000000 in
lemma slice_setup_le {X L n j l : ℕ} {τ : ℚ} (hx : 2 ≤ X) (hL : L ≤ X)
    (hn : n ≤ X) (hj : j ≤ n) (hl : l ≤ 2*n) (ht : scalarBits τ ≤ X) :
    doubleReads L n + (sliceNumbers τ j l).cost ≤ X^64 := by
  have h2 : Fits (2 : ℚ) 2 := by simpa using Fits.natSelf 2
  have h16 : Fits (16 : ℚ) 16 := by simpa using Fits.natSelf 16
  have h := Fits.ofBits ht
  have jfit := Fits.natLe (hj.trans hn)
  have lfit := Fits.natLe (hl.trans (Nat.mul_le_mul_left _ hn))
  have width := (h2.mul jfit).add Fits.one
  have : Fact (2 ≤ X) := ⟨hx⟩
  have : Fact (1 ≤ 1) := ⟨le_rfl⟩
  have : Pw X 1 X 1 0 := ⟨by simp⟩
  have : Pw X 1 n 1 0 := ⟨by simpa using hn⟩
  have : Pw X 1 L 1 0 := ⟨by simpa using hL⟩
  simp only [sliceNumbers, bind_cost, cmul_val, cadd_val, pure_cost, Nat.add_zero,
    cmul_cost, cadd_cost, cdiv_cost]
  refine (Nat.add_le_add (le_refl _) (Nat.add_le_add (opCost_le h h)
    (Nat.add_le_add (opCost_le h2 jfit) (Nat.add_le_add (opCost_le (h2.mul jfit) Fits.one)
      (Nat.add_le_add (opCost_le h16 width) (Nat.add_le_add
        (opCost_le (h.mul h) (h16.mul width)) (opCost_le lfit Fits.one))))))).trans ?_
  unfold doubleReads
  exact Pw.bound1 X _ hx (by decide)

/-- The summand orders of the doubled instance. -/
def dJS {Jt : Type} {n : ℕ} (jo : Order Jt) : ∀ s : Slot, Order (dJ Jt n s)
  | .left => jo
  | .right => jo
  | .low => dIO n
  | .high => dIO n

section Clock
variable {n d R : ℕ} {Jt : Type} [Fintype Jt]
  (P : MixedInput (Fin n) Unit (fun _ => Jt) d) (O : MeanOracle (2 * R)) (q : ℕ)
  (jo : Order Jt)

def sliceInput (lv : ℕ) (u : Fin n → Bool) (l : ℕ) (a : Slot → ℚ) :=
  { double P lv u l with thr := a }

omit [Fintype Jt] in
lemma sliceInput_eq (lv : ℕ) (u : Fin n → Bool) (l : ℕ) :
    sliceInput P lv u l (thresholds (P.thr ()) l) = double P lv u l := by
  have h : thresholds (P.thr ()) l = dThr P l := by funext s; cases s <;> rfl
  rw [sliceInput, h]; rfl

/-- Process one computed input as a unit, including the dependent word indices. -/
noncomputable def sliceRun (B : MixedInput (Pair n) Slot (dJ Jt n) (max 1 d))
    {ε : ℚ} (heps : 0 < ε) : Counted ℚ := do
    let D ← B.mixedBatch dOrder O (dIO n) (dJS jo) (half_bounds (I := Pair n)) q
      heps
    tick (D.2.1 * D.2.1)
    let As ← cmapM (fun j => B.cansFrom dOrder (dJS jo) D.1 (D.2.2 j))
      (List.finRange D.2.1)
    let cp ← csumN (fun a => do
      tick (0 + 32)
      pure (if plusEvent a then 1 else 0)) As
    let cm ← csumN (fun a => do
      tick (0 + 32)
      pure (if minusEvent a then 1 else 0)) As
    let fp ← cdiv (cp : ℚ)
      (D.2.1 : ℚ)
    let fm ← cdiv (cm : ℚ)
      (D.2.1 : ℚ)
    let g ← cneg fm
    cadd fp g

/-- One slice, instrumented: the Theorem 6 list for the doubled instance, the exact answers on
its words, and the two frequencies. -/
noncomputable def cSlice (τ : ℚ) (hτ : 0 < τ) (lv : ℕ) (u : Fin n → Bool) (l : ℕ) :
    Counted ℚ :=
  withSlice hτ (P.thr ()) (P.normSize q) n lv l fun _ heps a _ =>
    sliceRun O q jo (sliceInput P lv u l a) heps

theorem cSlice_val (τ : ℚ) (hτ : 0 < τ) (lv : ℕ) (u : Fin n → Bool) (l : ℕ) :
    (cSlice P O q jo τ hτ lv u l).val = mSliceEst P O q lv u l (tol_pos hτ lv) := by
  rw [mSliceEst, sliceList, eventFrequency_card, eventFrequency_card]
  set m := (double P lv u l).len (dIO n) dOrder (tol_pos hτ lv) with hm
  set D := (double P lv u l).mixedList O (dIO n) dOrder (half_bounds (I := Pair n)) q
    (tol_pos hτ lv) with hD
  have hcount : ∀ p : (Slot → Bool) → Bool,
      ((List.map (fun j => ((double P lv u l).cans dOrder (dJS jo) (D j)).val)
        (List.finRange m)).map fun a => (if p a then 1 else 0 : ℕ)).sum =
        (univ.filter fun j => p ((double P lv u l).answer (D j)) = true).card := by
    intro p
    rw [List.map_map]
    have e : ((fun a => (if p a then 1 else 0 : ℕ)) ∘
        fun j => ((double P lv u l).cans dOrder (dJS jo) (D j)).val) =
        fun j => (if p ((double P lv u l).answer (D j)) then 1 else 0 : ℕ) := by
      funext j
      simp only [Function.comp_apply, (double P lv u l).cans_val dOrder (dJS jo) (D j)]
    rw [e, sum_finRange]
    rw [← sum_filter, sum_const, smul_eq_mul, mul_one]
  simp only [cSlice, withSlice_eq, sliceInput_eq]
  unfold sliceRun
  rw [bind_val, MixedInput.mixedBatch_val]
  simp only [MixedInput.cansFrom_reference, bind_val, pure_val, cmapM_val, csumN_val, cdiv_val, cneg_val, cadd_val,
    (double P lv u l).cmixed_val dOrder O (dIO n) (dJS jo) (half_bounds (I := Pair n)) q
      (tol_pos hτ lv)]
  rw [← hD, hcount plusEvent, hcount minusEvent]
  simp only [Function.comp_apply]
  ring


/-! ### Polynomial bookkeeping -/

lemma pw_mul {X a b i j : ℕ} (ha : a ≤ X ^ i) (hb : b ≤ X ^ j) : a * b ≤ X ^ (i + j) := by
  rw [pow_add]
  exact Nat.mul_le_mul ha hb

lemma pw_add {X a b i j : ℕ} (hX : 2 ≤ X) (ha : a ≤ X ^ i) (hb : b ≤ X ^ j) :
    a + b ≤ X ^ (max i j + 1) := by
  have h1 : X ^ i ≤ X ^ max i j := Nat.pow_le_pow_right (by omega) (le_max_left _ _)
  have h2 : X ^ j ≤ X ^ max i j := Nat.pow_le_pow_right (by omega) (le_max_right _ _)
  have h3 : 2 * X ^ max i j ≤ X ^ (max i j + 1) := by
    rw [pow_succ, mul_comm]
    exact Nat.mul_le_mul_left _ hX
  omega

lemma pw_mono {X a i j : ℕ} (hX : 2 ≤ X) (ha : a ≤ X ^ i) (hij : i ≤ j) : a ≤ X ^ j :=
  ha.trans (Nat.pow_le_pow_right (by omega) hij)

lemma pw_const {X c k : ℕ} (hX : 2 ≤ X) (hc : c ≤ 2 ^ k) : c ≤ X ^ k :=
  hc.trans (Nat.pow_le_pow_left hX k)

lemma opB_le_pow {G X k : ℕ} (hX : 2 ≤ X) (hG : G ≤ X ^ k) : opB G ≤ X ^ (2 * k + 8) := by
  have h9 : 9 * X ^ k ≤ X ^ (k + 4) := by
    have h4 : (9 : ℕ) ≤ X ^ 4 := pw_const hX (by norm_num)
    calc 9 * X ^ k ≤ X ^ 4 * X ^ k := Nat.mul_le_mul_right _ h4
      _ = X ^ (k + 4) := by rw [← pow_add]; ring_nf
  have h1 : 4 * G + 5 ≤ 9 * X ^ k := by
    have : 1 ≤ X ^ k := Nat.one_le_pow _ _ (by omega)
    omega
  calc opB G = (4 * G + 5) ^ 2 := rfl
    _ ≤ (X ^ (k + 4)) ^ 2 := Nat.pow_le_pow_left (h1.trans h9) 2
    _ = X ^ (2 * k + 8) := by rw [← pow_mul]; ring_nf

lemma const_le_pow {X c k : ℕ} (hX : 2 ≤ X) (h : c ≤ 2 ^ k) : c ≤ X ^ k :=
  h.trans (Nat.pow_le_pow_left hX k)

/-- A scan visits the row and evaluates a four-slot predicate, including
four indexed bit lookups. `r` is the outer table length, or zero for a list. -/
lemma eventReads_le {X r : ℕ} (hX : 2 ≤ X) (hr : r ≤ X ^ 13300) :
    r + 32 + opB (X ^ 13300) ≤ X ^ 26610 := by
  have hx : 1 ≤ X := by omega
  have h1 := hr.trans (Nat.pow_le_pow_right hx (show 13300 ≤ 26608 by decide))
  have h2 : 32 ≤ X ^ 26608 := (Nat.pow_le_pow_left hX 5).trans
    (Nat.pow_le_pow_right hx (by decide))
  have h3 : opB (X ^ 13300) ≤ X ^ 26608 := opB_le_pow hX le_rfl
  calc
    _ ≤ 2 ^ 2 * X ^ 26608 := by omega
    _ ≤ X ^ 2 * X ^ 26608 := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hX 2)
    _ = _ := by rw [← pow_add]

lemma slice_arith {X A : ℕ} (hX : 2 ≤ X) (hA : 1 ≤ A) :
    X^64 + (X ^ A + (X ^ 26600 + (X ^ 14801 + (X ^ 39910 + (X ^ 39910 + (X ^ 26608 + (X ^ 26608 +
      (X ^ 26610 + X ^ 26610)))))))) ≤ X ^ (A + 50000) := by
  have hX1 : 1 ≤ X := by omega
  have hmono : ∀ k : ℕ, k ≤ 40000 → X ^ k ≤ X ^ 40000 := fun k hk =>
    Nat.pow_le_pow_right hX1 hk
  have eSetup := hmono 64 (by norm_num)
  have e0 := hmono 26600 (by norm_num)
  have e1 := hmono 14801 (by norm_num)
  have e2 := hmono 39910 (by norm_num)
  have e3 := hmono 26608 (by norm_num)
  have e4 := hmono 26610 (by norm_num)
  have h9 : (9 : ℕ) ≤ X ^ 4 := const_le_pow hX (by norm_num)
  have hsev : 9 * X ^ 40000 ≤ X ^ 40004 := by
    calc 9 * X ^ 40000 ≤ X ^ 4 * X ^ 40000 := Nat.mul_le_mul_right _ h9
      _ = X ^ 40004 := by rw [← pow_add]
  have hfin : X ^ A + X ^ 40004 ≤ X ^ (A + 50000) :=
    (pw_add hX (le_refl (X ^ A)) (le_refl (X ^ 40004))).trans
      (Nat.pow_le_pow_right hX1 (by omega))
  omega

lemma indicator_sum_le {α : Type} (l : List α) (p : α → Bool) :
    (l.map fun x => (if p x then 1 else 0 : ℕ)).sum ≤ l.length := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    split <;> omega

/-! ### Size of one slice -/

/-- `L + 1/τ`: the input charge of the comparison, including `τ`, plus the reciprocal
tolerance. -/
def msize (τ : ℚ) : ℕ := P.normSize q + scalarBits τ + ⌈1 / τ⌉₊

lemma msize_two (τ : ℚ) : 2 ≤ msize P q τ := by
  have := P.nL_two (q := q) (L := P.normSize q) le_rfl
  unfold msize
  omega

lemma scalarBits_half : scalarBits ((1 : ℚ) / 2) = 3 := by
  norm_num [scalarBits]

lemma tol_fits {τ : ℚ} (lv N : ℕ) (hlv : lv ≤ N) :
    Fits (tol τ lv) (2 * scalarBits τ + 16 * (2 * N + 1)) := by
  have h1 : Fits (τ ^ 2) (2 * scalarBits τ) := by
    rw [pow_two]
    exact ((Fits.of_bits τ).mul (Fits.of_bits τ)).mono (by omega)
  have h2 : Fits ((16 : ℚ) * ((2 * lv + 1 : ℕ) : ℚ)) (16 * (2 * N + 1)) := by
    have e : (16 : ℚ) * ((2 * lv + 1 : ℕ) : ℚ) = ((16 * (2 * lv + 1) : ℕ) : ℚ) := by push_cast; ring
    rw [e]
    exact Fits.natLe (by omega)
  have e : tol τ lv = τ ^ 2 / ((16 : ℚ) * ((2 * lv + 1 : ℕ) : ℚ)) := by
    unfold tol; push_cast; ring_nf
  rw [e]
  exact h1.div h2

lemma ceil_tol_le {τ : ℚ} (hτ : 0 < τ) (lv N : ℕ) (hlv : lv ≤ N) :
    ⌈1 / tol τ lv⌉₊ ≤ 16 * (2 * N + 1) * ⌈1 / τ⌉₊ ^ 2 := by
  have hc : (τ ^ 2)⁻¹ ≤ ((⌈1 / τ⌉₊ ^ 2 : ℕ) : ℚ) := by
    have h1 : τ⁻¹ ≤ ((⌈1 / τ⌉₊ : ℕ) : ℚ) := by rw [← one_div]; exact Nat.le_ceil _
    have h0 : (0 : ℚ) ≤ τ⁻¹ := by positivity
    push_cast
    rw [← inv_pow]
    nlinarith [h0, h1]
  have e : tol τ lv = τ ^ 2 / ((16 : ℚ) * ((2 * lv + 1 : ℕ) : ℚ)) := by
    unfold tol; push_cast; ring_nf
  rw [e]
  exact ceil_scaled_le (m := 16) (c := 2 * lv + 1) (M := 2 * N + 1) (by omega) hc (by positivity)

lemma size_arith {X L0 sτ E n : ℕ} (hX : 2 ≤ X) (hL : L0 ≤ X) (hs : sτ ≤ X) (hE : E ≤ X)
    (hn : n ≤ X) :
    60 * L0 + 2 * (2 * sτ + 16 * (2 * n + 1) + 1) + 2 * n * 3 +
      16 * (2 * n + 1) * E ^ 2 + (300 * L0 + 2) ^ 4 ≤ X ^ 50 := by
  have h1 : (2:ℕ) ^ 6 ≤ X ^ 6 := Nat.pow_le_pow_left hX 6
  have h2 : (2:ℕ) ^ 7 ≤ X ^ 7 := Nat.pow_le_pow_left hX 7
  have h3 : (2:ℕ) ^ 9 ≤ X ^ 9 := Nat.pow_le_pow_left hX 9
  have hX1 : 1 ≤ X := by omega
  have e6 : X ^ 6 * X = X ^ 7 := by rw [← pow_succ]
  have e7 : X ^ 7 * X = X ^ 8 := by rw [← pow_succ]
  have e9 : X ^ 9 * X = X ^ 10 := by rw [← pow_succ]
  have hA : 60 * L0 ≤ X ^ 7 := by
    calc 60 * L0 ≤ 64 * X := by omega
      _ ≤ X ^ 6 * X := Nat.mul_le_mul_right _ (by norm_num at h1 ⊢; omega)
      _ = X ^ 7 := e6
  have hB : 2 * (2 * sτ + 16 * (2 * n + 1) + 1) + 2 * n * 3 ≤ X ^ 8 := by
    calc 2 * (2 * sτ + 16 * (2 * n + 1) + 1) + 2 * n * 3 ≤ 128 * X := by omega
      _ ≤ X ^ 7 * X := Nat.mul_le_mul_right _ (by norm_num at h2 ⊢; omega)
      _ = X ^ 8 := e7
  have hC : 16 * (2 * n + 1) * E ^ 2 ≤ X ^ 10 := by
    have hE2 : E ^ 2 ≤ X ^ 2 := Nat.pow_le_pow_left hE 2
    calc 16 * (2 * n + 1) * E ^ 2 ≤ (64 * X) * X ^ 2 :=
          Nat.mul_le_mul (by omega) hE2
      _ ≤ (X ^ 6 * X) * X ^ 2 := Nat.mul_le_mul_right _
          (Nat.mul_le_mul_right _ (by norm_num at h1 ⊢; omega))
      _ = X ^ 9 := by rw [e6, ← pow_add]
      _ ≤ X ^ 10 := Nat.pow_le_pow_right hX1 (by norm_num)
  have hD : (300 * L0 + 2) ^ 4 ≤ X ^ 40 := by
    have h : 300 * L0 + 2 ≤ X ^ 10 := by
      calc 300 * L0 + 2 ≤ 512 * X := by omega
        _ ≤ X ^ 9 * X := Nat.mul_le_mul_right _ (by norm_num at h3 ⊢; omega)
        _ = X ^ 10 := e9
    calc (300 * L0 + 2) ^ 4 ≤ (X ^ 10) ^ 4 := Nat.pow_le_pow_left h 4
      _ = X ^ 40 := by rw [← pow_mul]
  have hsum : X ^ 7 + X ^ 8 + X ^ 10 + X ^ 40 ≤ X ^ 50 := by
    have m7 : X ^ 7 ≤ X ^ 40 := Nat.pow_le_pow_right hX1 (by norm_num)
    have m8 : X ^ 8 ≤ X ^ 40 := Nat.pow_le_pow_right hX1 (by norm_num)
    have m10 : X ^ 10 ≤ X ^ 40 := Nat.pow_le_pow_right hX1 (by norm_num)
    have hbig : 4 * X ^ 40 ≤ X ^ 50 := by
      calc 4 * X ^ 40 ≤ X ^ 2 * X ^ 40 := Nat.mul_le_mul_right _ (by nlinarith)
        _ = X ^ 42 := by rw [← pow_add]
        _ ≤ X ^ 50 := Nat.pow_le_pow_right hX1 (by norm_num)
    omega
  omega

/-- **The input of one slice is polynomial in `L + 1/τ`.** -/
theorem dSz_le {τ : ℚ} (hτ : 0 < τ) (lv : ℕ) (u : Fin n → Bool) (l : ℕ) (hl : l ≤ 2 * n)
    (hlv : lv ≤ n) :
    (double P lv u l).mixedSize (fun _ => 1 / 2) (tol τ lv) q + ⌈1 / tol τ lv⌉₊ +
      PanelCost.size ((double P lv u l).width dOrder) ≤ msize P q τ ^ 50 := by
  set X := msize P q τ with hX
  have hX2 : 2 ≤ X := msize_two P q τ
  have hL0 : P.normSize q ≤ X := by unfold msize at hX; omega
  have hsτ : scalarBits τ ≤ X := by unfold msize at hX; omega
  have hE : ⌈1 / τ⌉₊ ≤ X := by unfold msize at hX; omega
  have hn : n ≤ X := by
    have h := P.nL_card_I (q := q) (L := P.normSize q) le_rfl
    simp only [Fintype.card_fin] at h
    omega
  have hsize : (double P lv u l).mixedSize (fun _ => 1 / 2) (tol τ lv) q =
      (double P lv u l).normSize q + scalarBits (tol τ lv) + 2 * n * 3 := by
    unfold MixedInput.mixedSize
    rw [sum_const, card_univ, show Fintype.card (Pair n) = 2 * n by simp [Fintype.card_sum, two_mul],
      smul_eq_mul, scalarBits_half]
  have hnorm := dNormSize_le P lv u l q hl
  have hsb : scalarBits (tol τ lv) ≤ 2 * (2 * scalarBits τ + 16 * (2 * n + 1) + 1) :=
    (tol_fits lv n hlv).bits
  have hceil := ceil_tol_le hτ lv n hlv
  have hB := dSize_le P lv u l q hl
  have harith := size_arith (X := X) (L0 := P.normSize q) (sτ := scalarBits τ)
    (E := ⌈1 / τ⌉₊) (n := n) hX2 hL0 hsτ hE hn
  omega

/-! ### Cost of one slice -/

/-- The exponent of one Theorem 6 list for a slice. -/
abbrev sliceExpo {R : ℕ} (O : MeanOracle (2 * R)) (d q : ℕ) : ℕ :=
  50 * mixedExpo O * 2 ^ (max (max 1 d) q)

theorem cSlice_cost (hread : P.ReadBound ordUnit q R) {τ : ℚ} (hτ : 0 < τ) (hτ1 : τ ≤ 1)
    (lv : ℕ) (u : Fin n → Bool) (l : ℕ) (hl : l ≤ 2 * n) (hlv : lv ≤ n) :
    (cSlice P O q jo τ hτ lv u l).cost ≤
        msize P q τ ^ (sliceExpo O d q + 50000) ∧
      Fits (cSlice P O q jo τ hτ lv u l).val (msize P q τ ^ 13303) := by
  set X := msize P q τ with hXdef
  have hX2 : 2 ≤ X := msize_two P q τ
  have hte : 0 < tol τ lv := tol_pos hτ lv
  have hto : tol τ lv ≤ 1 := tol_le_one hτ hτ1 lv
  set DD := double P lv u l with hDD
  set Sz := DD.mixedSize (fun _ => 1 / 2) (tol τ lv) q + ⌈1 / tol τ lv⌉₊ +
    PanelCost.size (DD.width dOrder) with hSzdef
  have hSz : Sz ≤ X ^ 50 := dSz_le P q hτ lv u l hl hlv
  have hSz2 : 2 ≤ X ^ 50 := by
    calc (2 : ℕ) = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ 50 := Nat.pow_le_pow_right (by norm_num) (by norm_num)
      _ ≤ X ^ 50 := Nat.pow_le_pow_left hX2 50
  -- the Theorem 6 list
  have c1 : (DD.cmixed dOrder O (dIO n) (dJS jo) (half_bounds (I := Pair n)) q hte).cost ≤
      X ^ sliceExpo O d q := by
    have h := DD.cmixed_cost dOrder O (dIO n) (dJS jo) (half_bounds (I := Pair n)) q
      (double_readBound P lv u l q hread) hte hto
    refine h.trans ?_
    calc Sz ^ (mixedExpo O * 2 ^ max (max 1 d) q)
        ≤ (X ^ 50) ^ (mixedExpo O * 2 ^ max (max 1 d) q) := Nat.pow_le_pow_left hSz _
      _ = X ^ sliceExpo O d q := by rw [← pow_mul]; ring_nf
  -- the length of the list
  set m := DD.len (dIO n) dOrder hte with hmdef
  have hm : m ≤ X ^ 13300 := by
    have h := DD.len_le dOrder (dIO n) (dJS jo) (fun _ => 1 / 2) q hte
    calc m ≤ Sz ^ 266 := h
      _ ≤ (X ^ 50) ^ 266 := Nat.pow_le_pow_left hSz 266
      _ = X ^ 13300 := by rw [← pow_mul]
  -- the exact answers on the words
  have hnorm : DD.normSize q ≤ X ^ 50 := by
    have h1 := dNormSize_le P lv u l q hl
    rw [← hDD] at h1
    have h2 : P.normSize q ≤ X := by unfold msize at hXdef; omega
    have h3 : 60 * X ≤ X ^ 50 := by
      have h64 : (64 : ℕ) ≤ X ^ 6 := pw_const hX2 (by norm_num)
      calc 60 * X ≤ X ^ 6 * X := Nat.mul_le_mul_right _ (by omega)
        _ = X ^ 7 := by rw [← pow_succ]
        _ ≤ X ^ 50 := Nat.pow_le_pow_right (by omega) (by norm_num)
    omega
  have hcans : ∀ w, (DD.cans dOrder (dJS jo) w).cost ≤ X ^ 1500 := fun w => by
    have h := DD.cans_cost dOrder (dJS jo) hnorm w
    refine h.trans ?_
    calc MixedInput.cansB (X ^ 50) ≤ (X ^ 50) ^ 30 := cansB_le hSz2 le_rfl
      _ = X ^ 1500 := by rw [← pow_mul]
  have c2 : (cmapM (fun j => DD.cans dOrder (dJS jo)
      ((DD.cmixed dOrder O (dIO n) (dJS jo) (half_bounds (I := Pair n)) q hte).val j))
      (List.finRange m)).cost ≤ X ^ 14801 := by
    have h := cmapM_cost (fun j => DD.cans dOrder (dJS jo)
      ((DD.cmixed dOrder O (dIO n) (dJS jo) (half_bounds (I := Pair n)) q hte).val j))
      (List.finRange m) (c := X ^ 1500) (fun j _ => hcans _)
    refine h.trans ?_
    rw [List.length_finRange]
    have h1 : X ^ 1500 + 1 ≤ X ^ 1501 := by
      have hx : 1 ≤ X ^ 1500 := Nat.one_le_pow _ _ (by omega)
      calc X ^ 1500 + 1 ≤ 2 * X ^ 1500 := by omega
        _ ≤ X * X ^ 1500 := Nat.mul_le_mul_right _ hX2
        _ = X ^ 1501 := by rw [← pow_succ']
    exact (pw_mul hm h1).trans_eq (by norm_num)
  -- the indicator sums
  set As := List.map (fun x => (DD.cans dOrder (dJS jo)
    ((DD.cmixed dOrder O (dIO n) (dJS jo) (half_bounds (I := Pair n)) q hte).val x)).val)
    (List.finRange m) with hAs
  have hAslen : As.length = m := by rw [hAs, List.length_map, List.length_finRange]
  have hsum : ∀ p : (Slot → Bool) → Bool,
      (As.map fun x => (if p x then 1 else 0 : ℕ)).sum ≤ m := fun p => by
    rw [← hAslen]
    exact indicator_sum_le As p
  have hsum2 : ∀ p : (Slot → Bool) → Bool,
      (As.map fun x => (if p x then 1 else 0 : ℕ)).sum ≤ 2 ^ X ^ 13300 := fun p =>
    (hsum p).trans (hm.trans Nat.lt_two_pow_self.le)
  have hopB : opB (X ^ 13300) ≤ X ^ 26608 := opB_le_pow hX2 le_rfl
  have hX1 : 1 ≤ X := by omega
  have hb3 : ∀ p : (Slot → Bool) → Bool,
      (csumN (fun a => do
        tick (0 + 32)
        pure (if p a then 1 else 0)) As).cost ≤ X ^ 39910 := fun p => by
    have h := csumN_cost (fun a => do
      tick (0 + 32)
      pure (if p a then 1 else 0)) As (c := (0 + 32)) (G := X ^ 13300)
      (fun x _ => by simp) (hsum2 p)
    refine h.trans ?_
    rw [hAslen]
    have h1 := eventReads_le hX2 (Nat.zero_le _)
    exact (pw_mul hm h1).trans_eq (by norm_num)
  have hfitc : ∀ p : (Slot → Bool) → Bool,
      Fits (((As.map fun x => (if p x then 1 else 0 : ℕ)).sum : ℕ) : ℚ) (X ^ 13300) :=
    fun p => Fits.natLe ((hsum p).trans hm)
  have hfitm : Fits ((m : ℕ) : ℚ) (X ^ 13300) := Fits.natLe hm
  have hfitd : ∀ p : (Slot → Bool) → Bool,
      Fits ((((As.map fun x => (if p x then 1 else 0 : ℕ)).sum : ℕ) : ℚ) / ((m : ℕ) : ℚ))
        (X ^ 13301) := fun p =>
    ((hfitc p).div hfitm).mono (by
      calc X ^ 13300 + X ^ 13300 = 2 * X ^ 13300 := by ring
        _ ≤ X * X ^ 13300 := Nat.mul_le_mul_right _ hX2
        _ = X ^ 13301 := by rw [← pow_succ'])
  have hopB2 : opB (X ^ 13301) ≤ X ^ 26610 := opB_le_pow hX2 le_rfl
  refine ⟨?_, ?_⟩
  · simp only [cSlice, withSlice_eq, sliceInput_eq]
    unfold sliceRun
    rw [bind_cost, MixedInput.mixedBatch_cost, MixedInput.mixedBatch_val]
    simp only [MixedInput.cansFrom_reference, bind_cost, tick_cost, bind_val, cmapM_val, csumN_val, cdiv_val, cneg_val, pure_val,
      cadd_cost, cdiv_cost, cneg_cost]
    rw [← hDD, ← hAs]
    have b5 : ∀ p : (Slot → Bool) → Bool,
        opCost (((As.map fun x => (if p x then 1 else 0 : ℕ)).sum : ℕ) : ℚ) ((m : ℕ) : ℚ) ≤
          X ^ 26608 := fun p => (opCost_fits (hfitc p) hfitm).trans hopB
    have b7 : opCost ((((As.map fun x => (if minusEvent x then 1 else 0 : ℕ)).sum : ℕ) : ℚ) /
        ((m : ℕ) : ℚ)) 0 ≤ X ^ 26610 := by
      refine (opCost_zero_le (hfitd minusEvent)).trans (hopB2.trans' ?_)
      have : (2 * (X ^ 13301 + 1) + 3) ≤ 4 * X ^ 13301 + 5 := by omega
      exact Nat.pow_le_pow_left this 2
    have b8 : opCost ((((As.map fun x => (if plusEvent x then 1 else 0 : ℕ)).sum : ℕ) : ℚ) /
        ((m : ℕ) : ℚ))
        (-((((As.map fun x => (if minusEvent x then 1 else 0 : ℕ)).sum : ℕ) : ℚ) /
          ((m : ℕ) : ℚ))) ≤ X ^ 26610 :=
      (opCost_fits (hfitd plusEvent) ((hfitd minusEvent).neg)).trans hopB2
    have rows : m * m ≤ X ^ 26600 := (pw_mul hm hm).trans_eq (by norm_num)
    have hL : P.normSize q ≤ X := by unfold msize at hXdef; omega
    have hn : n ≤ X := by
      have h := P.nL_card_I hL
      simpa using h
    have hPrep := slice_setup_le hX2 hL hn hlv hl (τ := τ) (by unfold msize at hXdef; omega)
    refine le_trans (Nat.add_le_add hPrep (Nat.add_le_add c1 (Nat.add_le_add rows (Nat.add_le_add c2 (Nat.add_le_add (hb3 plusEvent)
      (Nat.add_le_add (hb3 minusEvent) (Nat.add_le_add (b5 plusEvent)
        (Nat.add_le_add (b5 minusEvent) (Nat.add_le_add b7 b8))))))))) ?_
    refine slice_arith hX2 ?_
    have h1 : 1 ≤ mixedExpo O := by unfold mixedExpo; omega
    have h2 : 1 ≤ 2 ^ max (max 1 d) q := Nat.one_le_two_pow
    show 1 ≤ 50 * mixedExpo O * 2 ^ max (max 1 d) q
    calc 1 = 1 * 1 := by norm_num
      _ ≤ 50 * mixedExpo O * 2 ^ max (max 1 d) q :=
        Nat.mul_le_mul (by omega) h2
  · simp only [cSlice, withSlice_eq, sliceInput_eq]
    unfold sliceRun
    rw [bind_val, MixedInput.mixedBatch_val]
    simp only [MixedInput.cansFrom_reference, bind_val, cmapM_val, csumN_val, cdiv_val, cneg_val, pure_val, cadd_val]
    rw [← hDD, ← hAs]
    refine (((hfitd plusEvent).add ((hfitd minusEvent).neg)).mono ?_)
    calc X ^ 13301 + X ^ 13301 + 1 ≤ 4 * X ^ 13301 := by
          have : 1 ≤ X ^ 13301 := Nat.one_le_pow _ _ hX1
          omega
      _ ≤ X ^ 2 * X ^ 13301 := Nat.mul_le_mul_right _ (const_le_pow hX2 (by norm_num))
      _ = X ^ 13303 := by rw [← pow_add]

/-! ### The instrumented algorithm -/

lemma sketch_arith {X E S nn R0 t setup : ℕ} (hX : 2 ≤ X) (hE : 1 ≤ E) (hn : nn ≤ X)
    (hR : R0 ≤ X ^ 3) (ht : t ≤ X ^ 5) (hS : S ≤ X ^ (E + 50000))
    (hsetup : setup ≤ X ^ 32) :
    setup + (nn + nn * (2 * nn * R0 + 1 + 2 * R0 *
        (sumB (2 * nn + 1) (S + (2 * (X ^ 13303 + 1) + 3) ^ 2) (X ^ 13303) +
          (2 * (t + 1) + 2 * ((X ^ 13303 + 1) * (2 * nn + 1) + 1) + 1) ^ 2 + 1)) +
      R0 * ((2 * nn + 1) * (nn + 2))) ≤ X ^ (E + 50020) := by
  have hX1 : 1 ≤ X := by omega
  have hp : ∀ k, 1 ≤ X ^ k := fun k => Nat.one_le_pow _ _ hX1
  have hmul : ∀ i j : ℕ, X ^ i * X ^ j = X ^ (i + j) := fun i j => (pow_add X i j).symm
  have hup : ∀ {i j : ℕ}, i ≤ j → X ^ i ≤ X ^ j := fun h => Nat.pow_le_pow_right hX1 h
  have h8 : (8 : ℕ) ≤ X ^ 3 := const_le_pow hX (by norm_num)
  have h3 : (3 : ℕ) ≤ X ^ 2 := const_le_pow hX (by norm_num)
  have h5 : (5 : ℕ) ≤ X ^ 3 := const_le_pow hX (by norm_num)
  -- the slice size
  have hs1 : X ^ 13303 + 1 ≤ X ^ 13304 := by
    have := hp 13303
    calc X ^ 13303 + 1 ≤ 2 * X ^ 13303 := by omega
      _ ≤ X * X ^ 13303 := Nat.mul_le_mul_right _ hX
      _ = X ^ 13304 := by rw [← pow_succ']
  have h2n : 2 * nn + 1 ≤ X ^ 4 := by
    have : 2 * nn + 1 ≤ 5 * X := by omega
    calc 2 * nn + 1 ≤ 5 * X := this
      _ ≤ X ^ 3 * X := Nat.mul_le_mul_right _ h5
      _ = X ^ 4 := by rw [← pow_succ]
  have hA : (2 * (X ^ 13303 + 1) + 3) ^ 2 ≤ X ^ 26612 := by
    have h : 2 * (X ^ 13303 + 1) + 3 ≤ X ^ 13306 := by
      have := hp 13303
      calc 2 * (X ^ 13303 + 1) + 3 ≤ 8 * X ^ 13303 := by omega
        _ ≤ X ^ 3 * X ^ 13303 := Nat.mul_le_mul_right _ h8
        _ = X ^ 13306 := hmul 3 13303
    calc (2 * (X ^ 13303 + 1) + 3) ^ 2 ≤ (X ^ 13306) ^ 2 := Nat.pow_le_pow_left h 2
      _ = X ^ 26612 := by rw [← pow_mul]
  have hB : (X ^ 13303 + 1) * (2 * nn + 1) + 1 ≤ X ^ 13309 := by
    have h1 : (X ^ 13303 + 1) * (2 * nn + 1) ≤ X ^ 13308 :=
      (Nat.mul_le_mul hs1 h2n).trans_eq (hmul 13304 4)
    have := hp 13308
    have h2 : X ^ 13308 + 1 ≤ X ^ 13309 := by
      calc X ^ 13308 + 1 ≤ 2 * X ^ 13308 := by omega
        _ ≤ X * X ^ 13308 := Nat.mul_le_mul_right _ hX
        _ = X ^ 13309 := by rw [← pow_succ']
    omega
  have hC : (2 * (t + 1) + 2 * ((X ^ 13303 + 1) * (2 * nn + 1) + 1) + 1) ^ 2 ≤ X ^ 26624 := by
    have h : 2 * (t + 1) + 2 * ((X ^ 13303 + 1) * (2 * nn + 1) + 1) + 1 ≤ X ^ 13312 := by
      have h1 : t ≤ X ^ 13309 := ht.trans (hup (by norm_num))
      have := hp 13309
      have h2 : 8 * X ^ 13309 ≤ X ^ 13312 :=
        (Nat.mul_le_mul_right _ h8).trans_eq (hmul 3 13309)
      omega
    calc (2 * (t + 1) + 2 * ((X ^ 13303 + 1) * (2 * nn + 1) + 1) + 1) ^ 2 ≤ (X ^ 13312) ^ 2 :=
          Nat.pow_le_pow_left h 2
      _ = X ^ 26624 := by rw [← pow_mul]
  -- the signed sum over the slices
  have hbig : ∀ k : ℕ, k ≤ 26624 → X ^ k ≤ X ^ (E + 50000) := fun k hk => hup (by omega)
  have hD : sumB (2 * nn + 1) (S + (2 * (X ^ 13303 + 1) + 3) ^ 2) (X ^ 13303) ≤
      X ^ (E + 50006) := by
    have hinner : S + (2 * (X ^ 13303 + 1) + 3) ^ 2 +
        (2 * (X ^ 13303 + 1) + 2 * ((X ^ 13303 + 1) * (2 * nn + 1) + 1) + 1) ^ 2 ≤
        X ^ (E + 50002) := by
      have hc2 : (2 * (X ^ 13303 + 1) + 2 * ((X ^ 13303 + 1) * (2 * nn + 1) + 1) + 1) ^ 2 ≤
          X ^ 26624 := by
        have h : 2 * (X ^ 13303 + 1) + 2 * ((X ^ 13303 + 1) * (2 * nn + 1) + 1) + 1 ≤
            X ^ 13312 := by
          have h1 : X ^ 13303 + 1 ≤ X ^ 13309 := hs1.trans (hup (by norm_num))
          have := hp 13309
          have h2 : 8 * X ^ 13309 ≤ X ^ 13312 :=
            (Nat.mul_le_mul_right _ h8).trans_eq (hmul 3 13309)
          omega
        calc (2 * (X ^ 13303 + 1) + 2 * ((X ^ 13303 + 1) * (2 * nn + 1) + 1) + 1) ^ 2 ≤
              (X ^ 13312) ^ 2 := Nat.pow_le_pow_left h 2
          _ = X ^ 26624 := by rw [← pow_mul]
      have ha := (hA.trans (hbig 26612 (by norm_num)))
      have hb := (hc2.trans (hbig 26624 le_rfl))
      have h3' : 3 * X ^ (E + 50000) ≤ X ^ (E + 50002) := by
        calc 3 * X ^ (E + 50000) ≤ X ^ 2 * X ^ (E + 50000) := Nat.mul_le_mul_right _ h3
          _ = X ^ (E + 50002) := by rw [hmul]; ring_nf
      omega
    calc sumB (2 * nn + 1) (S + (2 * (X ^ 13303 + 1) + 3) ^ 2) (X ^ 13303)
        ≤ X ^ 4 * X ^ (E + 50002) := Nat.mul_le_mul h2n hinner
      _ = X ^ (E + 50006) := by rw [hmul]; ring_nf
  -- the search
  have hinner2 : sumB (2 * nn + 1) (S + (2 * (X ^ 13303 + 1) + 3) ^ 2) (X ^ 13303) +
      (2 * (t + 1) + 2 * ((X ^ 13303 + 1) * (2 * nn + 1) + 1) + 1) ^ 2 + 1 ≤
      X ^ (E + 50008) := by
    have h1 : X ^ 26624 ≤ X ^ (E + 50006) := hup (by omega)
    have h2 : (1 : ℕ) ≤ X ^ (E + 50006) := hp _
    have h3' : 3 * X ^ (E + 50006) ≤ X ^ (E + 50008) := by
      calc 3 * X ^ (E + 50006) ≤ X ^ 2 * X ^ (E + 50006) := Nat.mul_le_mul_right _ h3
        _ = X ^ (E + 50008) := by rw [hmul]; ring_nf
    have := hC
    omega
  have hRi : 2 * R0 * (sumB (2 * nn + 1) (S + (2 * (X ^ 13303 + 1) + 3) ^ 2) (X ^ 13303) +
      (2 * (t + 1) + 2 * ((X ^ 13303 + 1) * (2 * nn + 1) + 1) + 1) ^ 2 + 1) ≤
      X ^ (E + 50012) := by
    have h1 : 2 * R0 ≤ X ^ 4 := by
      have := hp 3
      calc 2 * R0 ≤ 2 * X ^ 3 := by omega
        _ ≤ X * X ^ 3 := Nat.mul_le_mul_right _ hX
        _ = X ^ 4 := by rw [← pow_succ']
    calc 2 * R0 * _ ≤ X ^ 4 * X ^ (E + 50008) := Nat.mul_le_mul h1 hinner2
      _ = X ^ (E + 50012) := by rw [hmul]; ring_nf
  have hbr : 2 * nn * R0 + 1 + 2 * R0 *
      (sumB (2 * nn + 1) (S + (2 * (X ^ 13303 + 1) + 3) ^ 2) (X ^ 13303) +
        (2 * (t + 1) + 2 * ((X ^ 13303 + 1) * (2 * nn + 1) + 1) + 1) ^ 2 + 1) ≤
      X ^ (E + 50014) := by
    have h1 : 2 * nn * R0 ≤ X ^ 5 := by
      have : 2 * nn ≤ X ^ 2 := by
        have := const_le_pow hX (show (2:ℕ) ≤ 2 ^ 1 by norm_num)
        calc 2 * nn ≤ 2 * X := by omega
          _ ≤ X * X := Nat.mul_le_mul_right _ hX
          _ = X ^ 2 := by rw [pow_two]
      calc 2 * nn * R0 ≤ X ^ 2 * X ^ 3 := Nat.mul_le_mul this hR
        _ = X ^ 5 := hmul 2 3
    have h2 : X ^ 5 ≤ X ^ (E + 50012) := hup (by omega)
    have h3' : (1 : ℕ) ≤ X ^ (E + 50012) := hp _
    have h4 : 3 * X ^ (E + 50012) ≤ X ^ (E + 50014) := by
      calc 3 * X ^ (E + 50012) ≤ X ^ 2 * X ^ (E + 50012) := Nat.mul_le_mul_right _ h3
        _ = X ^ (E + 50014) := by rw [hmul]; ring_nf
    omega
  have hterm : nn * (2 * nn * R0 + 1 + 2 * R0 *
      (sumB (2 * nn + 1) (S + (2 * (X ^ 13303 + 1) + 3) ^ 2) (X ^ 13303) +
        (2 * (t + 1) + 2 * ((X ^ 13303 + 1) * (2 * nn + 1) + 1) + 1) ^ 2 + 1)) ≤
      X ^ (E + 50015) := by
    calc nn * _ ≤ X ^ 1 * X ^ (E + 50014) := Nat.mul_le_mul (by simpa using hn) hbr
      _ = X ^ (E + 50015) := by rw [hmul]; ring_nf
  have hlast : R0 * ((2 * nn + 1) * (nn + 2)) ≤ X ^ 9 := by
    have h1 : nn + 2 ≤ X ^ 2 := by
      have := const_le_pow hX (show (4:ℕ) ≤ 2 ^ 2 by norm_num)
      have h2 : X * 1 ≤ X * X := Nat.mul_le_mul_left _ hX1
      nlinarith [hn, hX]
    calc R0 * ((2 * nn + 1) * (nn + 2)) ≤ X ^ 3 * (X ^ 4 * X ^ 2) :=
          Nat.mul_le_mul hR (Nat.mul_le_mul h2n h1)
      _ = X ^ 9 := by rw [hmul, hmul]
  have hfx : X ^ 1 ≤ X ^ (E + 50015) := hup (by omega)
  have hf9 : X ^ 9 ≤ X ^ (E + 50015) := hup (by omega)
  have hf32 : X ^ 32 ≤ X ^ (E + 50015) := hup (by omega)
  have hfin : 4 * X ^ (E + 50015) ≤ X ^ (E + 50020) := by
    calc 4 * X ^ (E + 50015) ≤ X ^ 2 * X ^ (E + 50015) :=
          Nat.mul_le_mul_right _ (const_le_pow hX (by norm_num))
      _ = X ^ (E + 50017) := by rw [hmul]; ring_nf
      _ ≤ X ^ (E + 50020) := hup (by omega)
  have hnn : nn ≤ X ^ 1 := by simpa using hn
  omega

/-- The exponent of the whole parity recovery. -/
abbrev mSketchExpo {R : ℕ} (O : MeanOracle (2 * R)) (d q : ℕ) : ℕ :=
  (50 * mixedExpo O + 100020) * 2 ^ (max (max 1 d) q)

/-- **The instrumented algorithm for the sign of one mixed comparison.** -/
noncomputable def cmSketch (τ : ℚ) (hτ : 0 < τ) : Counted (List (Row n)) :=
  csketch (cSlice P O q jo τ hτ) τ

theorem cmSketch_val (τ : ℚ) (hτ : 0 < τ) :
    (cmSketch P O q jo τ hτ).val = mSketch P O q τ hτ := by
  have e : (fun lv u => (cmassEst (cSlice P O q jo τ hτ) lv u).val) = mMassEst P O q τ hτ := by
    funext lv u
    rw [cmassEst, csum_val, mMassEst, ← list_sum_range]
    congr 1
    refine List.map_congr_left fun l _ => ?_
    rw [neg_one_pow_mul, ← cSlice_val P O q jo τ hτ lv u l]
    simp only [bind_val]
    split <;> simp
  simp only [cmSketch, csketch, bind_val, searchThreshold_val, celimFrom_val, csearch_val, e]
  rfl

lemma floor_two_div_sq (τ : ℚ) (hτ : 0 < τ) : ⌊2 / τ ^ 2⌋₊ ≤ 2 * ⌈1 / τ⌉₊ ^ 2 := by
  have h1 : (1 : ℚ) / τ ≤ ((⌈1 / τ⌉₊ : ℕ) : ℚ) := Nat.le_ceil _
  have h0 : (0 : ℚ) ≤ 1 / τ := by positivity
  have h2 : (2 : ℚ) / τ ^ 2 ≤ ((2 * ⌈1 / τ⌉₊ ^ 2 : ℕ) : ℚ) := by
    have he : (2 : ℚ) / τ ^ 2 = 2 * (1 / τ) ^ 2 := by field_simp
    rw [he]
    push_cast
    nlinarith [h0, h1]
  calc ⌊2 / τ ^ 2⌋₊ ≤ ⌊((2 * ⌈1 / τ⌉₊ ^ 2 : ℕ) : ℚ)⌋₊ := Nat.floor_le_floor h2
    _ = 2 * ⌈1 / τ⌉₊ ^ 2 := Nat.floor_natCast _

lemma thr_bits (τ : ℚ) : scalarBits (3 * τ ^ 2 / 4) ≤ 4 * scalarBits τ + 10 := by
  have h3 : Fits (3 : ℚ) 2 := by
    have h : Fits ((3 : ℕ) : ℚ) 2 := Fits.nat (by norm_num)
    simpa using h
  have h4 : Fits (4 : ℚ) 2 := by
    have : Fits ((4 : ℕ) : ℚ) 2 := Fits.nat (by norm_num)
    simpa using this
  have hτ2 : Fits (τ ^ 2) (2 * scalarBits τ) := by
    rw [pow_two]
    exact ((Fits.of_bits τ).mul (Fits.of_bits τ)).mono (by omega)
  have h := (h3.mul hτ2).div h4
  have := h.bits
  omega

theorem cmSketch_cost (hread : P.ReadBound ordUnit q R) {τ : ℚ} (hτ : 0 < τ) (hτ1 : τ ≤ 1) :
    (cmSketch P O q jo τ hτ).cost ≤ msize P q τ ^ mSketchExpo O d q := by
  set X := msize P q τ with hXdef
  have hX2 : 2 ≤ X := msize_two P q τ
  have hX1 : 1 ≤ X := by omega
  have hL0 : P.normSize q ≤ X := by unfold msize at hXdef; omega
  have hsτ : scalarBits τ ≤ X := by unfold msize at hXdef; omega
  have hEc : ⌈1 / τ⌉₊ ≤ X := by unfold msize at hXdef; omega
  have hn : n ≤ X := by
    have h := P.nL_card_I (q := q) (L := P.normSize q) le_rfl
    simp only [Fintype.card_fin] at h
    omega
  set S := X ^ (sliceExpo O d q + 50000) with hSdef
  set s := X ^ 13303 with hsdef
  -- one slice
  have hslice : ∀ lv u l, lv ≤ n → l ≤ 2 * lv →
      (cSlice P O q jo τ hτ lv u l).cost ≤ S ∧
        Fits (cSlice P O q jo τ hτ lv u l).val s := fun lv u l hlv hl => by
    have h := cSlice_cost P O q jo hread hτ hτ1 lv u l (by omega) hlv
    exact ⟨h.1, h.2⟩
  -- the signed sum
  have hmass : ∀ lv u, lv ≤ n →
      (cmassEst (cSlice P O q jo τ hτ) lv u).cost ≤ sumB (2 * n + 1) (S + (2 * (s + 1) + 3) ^ 2) s ∧
        Fits (cmassEst (cSlice P O q jo τ hτ) lv u).val ((s + 1) * (2 * n + 1)) := by
    intro lv u hlv
    have hlen : (List.range (2 * lv + 1)).length ≤ 2 * n + 1 := by simp; omega
    have hfit : ∀ l ∈ List.range (2 * lv + 1), Fits ((do
        let v ← cSlice P O q jo τ hτ lv u l
        if l % 2 = 0 then pure v else cneg v : Counted ℚ)).val s := by
      intro l hl
      have hl' : l ≤ 2 * lv := by simpa [Nat.lt_succ_iff] using hl
      have hf := (hslice lv u l hlv hl').2
      simp only [bind_val]
      split
      · simpa using hf
      · simpa using hf.neg
    have hcost : ∀ l ∈ List.range (2 * lv + 1), ((do
        let v ← cSlice P O q jo τ hτ lv u l
        if l % 2 = 0 then pure v else cneg v : Counted ℚ)).cost ≤ S + (2 * (s + 1) + 3) ^ 2 := by
      intro l hl
      have hl' : l ≤ 2 * lv := by simpa [Nat.lt_succ_iff] using hl
      have hc := (hslice lv u l hlv hl').1
      have hf := (hslice lv u l hlv hl').2
      simp only [bind_cost]
      split
      · simp only [pure_cost]; omega
      · simp only [cneg_cost]
        have := opCost_zero_le hf
        omega
    exact ⟨csum_cost' _ _ hlen hcost hfit, csum_fits' _ _ hlen hfit⟩
  -- the search
  have e : (fun lv u => (cmassEst (cSlice P O q jo τ hτ) lv u).val) = mMassEst P O q τ hτ := by
    funext lv u
    rw [cmassEst, csum_val, mMassEst, ← list_sum_range]
    congr 1
    refine List.map_congr_left fun l _ => ?_
    rw [neg_one_pow_mul, ← cSlice_val P O q jo τ hτ lv u l]
    simp only [bind_val]
    split <;> simp
  have hRl : ∀ j, j ≤ n →
      (search (fun j u => (cmassEst (cSlice P O q jo τ hτ) j u).val) (3 * τ ^ 2 / 4) j).length ≤
        ⌊2 / τ ^ 2⌋₊ := by
    intro j hj
    rw [e]
    have h := mRetained_per_level P O q hread τ hτ hτ1 j hj
    apply Nat.le_floor
    have h2 : ((2 / τ ^ 2 : ℚ) : ℝ) = 2 / (τ : ℝ) ^ 2 := by push_cast; rfl
    rw [← h2] at h
    exact_mod_cast h
  have hsc := csearch_cost (cmassEst (cSlice P O q jo τ hτ)) (3 * τ ^ 2 / 4) hRl
    (fun j u hj => (hmass j u hj).1) (fun j u hj => (hmass j u hj).2) (Fits.of_bits _) n le_rfl
  have hLlen := hRl n le_rfl
  rw [← csearch_val] at hLlen
  have he := celimFrom_cost (csearch (cmassEst (cSlice P O q jo τ hτ)) (3 * τ ^ 2 / 4) n).val []
    ⟨by simp, by simp⟩
  have he' := he.trans (Nat.mul_le_mul_right _ hLlen)
  have htot : (cmSketch P O q jo τ hτ).cost ≤
      (searchThreshold τ).cost + (n + n * (2 * n * ⌊2 / τ ^ 2⌋₊ + 1 + 2 * ⌊2 / τ ^ 2⌋₊ *
        (sumB (2 * n + 1) (S + (2 * (s + 1) + 3) ^ 2) s +
          (2 * (scalarBits (3 * τ ^ 2 / 4) + 1) + 2 * ((s + 1) * (2 * n + 1) + 1) + 1) ^ 2 + 1)) +
        ⌊2 / τ ^ 2⌋₊ * ((2 * n + 1) * (n + 2))) := by
    simp only [cmSketch, csketch, bind_cost, searchThreshold_val]
    exact Nat.add_le_add (le_refl _) (Nat.add_le_add hsc he')
  refine htot.trans ?_
  have hR3 : ⌊2 / τ ^ 2⌋₊ ≤ X ^ 3 := by
    have h := floor_two_div_sq τ hτ
    have h2 : 2 * ⌈1 / τ⌉₊ ^ 2 ≤ 2 * X ^ 2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hEc 2)
    have h3 : 2 * X ^ 2 ≤ X ^ 3 := by
      calc 2 * X ^ 2 ≤ X * X ^ 2 := Nat.mul_le_mul_right _ hX2
        _ = X ^ 3 := by rw [← pow_succ']
    omega
  have ht5 : scalarBits (3 * τ ^ 2 / 4) ≤ X ^ 5 := by
    have h := thr_bits τ
    have h14 : (14 : ℕ) ≤ X ^ 4 := const_le_pow hX2 (by norm_num)
    have h2 : 14 * X ≤ X ^ 4 * X := Nat.mul_le_mul_right _ h14
    have h3 : X ^ 4 * X = X ^ 5 := by rw [← pow_succ]
    omega
  have hE1 : 1 ≤ sliceExpo O d q := by
    have h1 : 1 ≤ mixedExpo O := by unfold mixedExpo; omega
    have h2 : 1 ≤ 2 ^ max (max 1 d) q := Nat.one_le_two_pow
    show 1 ≤ 50 * mixedExpo O * 2 ^ max (max 1 d) q
    calc 1 = 1 * 1 := by norm_num
      _ ≤ 50 * mixedExpo O * 2 ^ max (max 1 d) q := Nat.mul_le_mul (by omega) h2
  have harith := sketch_arith (X := X) (E := sliceExpo O d q) (S := S)
    (nn := n) (R0 := ⌊2 / τ ^ 2⌋₊) (t := scalarBits (3 * τ ^ 2 / 4))
    hX2 hE1 hn hR3 ht5 (le_of_eq hSdef) (searchThreshold_cost hX2 hsτ)
  refine harith.trans (Nat.pow_le_pow_right hX1 ?_)
  have h2 : 1 ≤ 2 ^ max (max 1 d) q := Nat.one_le_two_pow
  show 50 * mixedExpo O * 2 ^ max (max 1 d) q + 50020 ≤
    (50 * mixedExpo O + 100020) * 2 ^ max (max 1 d) q
  have : 50020 * 1 ≤ 100020 * 2 ^ max (max 1 d) q := Nat.mul_le_mul (by omega) h2
  nlinarith [this, h2]

end Clock
end ThresholdCounting.Mixed
