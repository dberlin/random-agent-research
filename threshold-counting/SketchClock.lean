module

public import ClockList
public import SketchMain

@[expose] public section

/-!
# Theorem 4: parameters of the solver calls and the cost of everything else

The bit-cost model is the one of `ClockModel.lean` (`Counted`: every rational operation on
`x, y` is charged `(bits x + bits y + 1)²`, every visited or created cell at least `1`).

* `solverCall_*`: the parameters of each call of the Theorem 1 solver made by `sketch`
  (4 comparisons, `2n` fair bits, scope `max 1 d`, tolerance `τ²/(16(2j+1))`, bit widths of the
  four scores).
* `SliceClock`: the interface a clocked version of one solver call (run the solver, read two
  event frequencies off its list) has to meet.
* `csketch`: the instrumented twin of `sketch`; `csketch_val` shows it returns `sketch`, and
  `csketch_cost` bounds its charge by an explicit polynomial in `n`, `⌊2/τ²⌋`, the charge `S`
  of one clocked slice and the bit sizes. There are at most `n · 2⌊2/τ²⌋ · (2n+1)` slices.

No clocked Theorem 1 solver is constructed here.
-/

namespace ThresholdCounting.Sketch
open Finset ProductPanel Counted

variable {n d : ℕ} (c : Cube) (P : List (Monomial (Fin n))) (θ : ℚ)
  (hd : ∀ m ∈ P, (m.support c).card ≤ d)

/-! ### Parameters of one call -/

/-- Four comparisons. -/
lemma card_slot : Fintype.card Slot = 4 := rfl

/-- `2n` variables. -/
lemma card_pair : Fintype.card (Pair n) = 2 * n := by simp [two_mul]

/-- Tolerances are at least `τ²/(16(2n+1))`. -/
lemma tol_ge {τ : ℚ} {j : ℕ} (hj : j ≤ n) : τ ^ 2 / (16 * (2 * n + 1)) ≤ tol τ j := by
  unfold tol
  have : (j : ℚ) ≤ n := by exact_mod_cast hj
  have hj0 : (0 : ℚ) ≤ j := Nat.cast_nonneg j
  exact div_le_div_of_nonneg_left (sq_nonneg τ) (by positivity) (by linarith)

/-- Total coefficient length of the comparison, including its threshold. -/
def inputLength : ℕ := scalarBits θ + ∑ m : Fin P.length, scalarBits (P.get m).coeff

/-- The two copies of the original comparison keep its bit width. -/
theorem width_poly (j : ℕ) (u : Fin n → Bool) (l : ℕ) (q : Slot) (hq : q = .left ∨ q = .right) :
    inputBits (withThreshold (terms c P hd j u) (thresholds θ l)) q ≤ inputLength P θ := by
  let cost : Option (Fin P.length ⊕ Pair n) → ℕ := fun t =>
    t.elim (scalarBits θ) (Sum.elim (fun m => scalarBits (P.get m).coeff) fun _ => 0)
  have h := inputBits_le (withThreshold (terms c P hd j u) (thresholds θ l)) q cost (by
    rintro (_ | m | k)
    · rcases hq with rfl | rfl <;> exact scalarBits_bound θ
    · rcases hq with rfl | rfl <;> exact scalarBits_bound (P.get m).coeff
    · rcases hq with rfl | rfl <;> simp [withThreshold, terms, zeroFrac, cost])
  refine h.trans_eq ?_
  simp [cost, Fintype.sum_option, Fintype.sum_sum_type, inputLength]

/-- The two counting comparisons have bit width at most `bits(l+1) + 2n`. -/
theorem width_count (j : ℕ) (u : Fin n → Bool) (l : ℕ) (q : Slot) (hq : q = .low ∨ q = .high) :
    inputBits (withThreshold (terms c P hd j u) (thresholds θ l)) q ≤
      max (scalarBits l) (scalarBits (l + 1 : ℚ)) + 2 * n := by
  let cost : Option (Fin P.length ⊕ Pair n) → ℕ := fun t =>
    t.elim (max (scalarBits l) (scalarBits (l + 1 : ℚ))) (Sum.elim (fun _ => 0) fun _ => 1)
  have h := inputBits_le (withThreshold (terms c P hd j u) (thresholds θ l)) q cost (by
    rintro (_ | m | k)
    · rcases hq with rfl | rfl
      · exact (scalarBits_bound (l : ℚ)).trans
          (Nat.pow_le_pow_right (by decide) (le_max_left _ _))
      · exact (scalarBits_bound (l + 1 : ℚ)).trans
          (Nat.pow_le_pow_right (by decide) (le_max_right _ _))
    · rcases hq with rfl | rfl <;> simp [withThreshold, terms, zeroFrac, cost]
    · rcases hq with rfl | rfl <;> simp [withThreshold, terms, bitFrac, cost])
  refine h.trans_eq ?_
  simp [cost, Fintype.sum_option, Fintype.sum_sum_type, two_mul]

/-! ### Size of a slice estimate -/

lemma eventFrequency_eq_card {I : Type} {A : I → Type} {m : ℕ} (D : Fin m → Word A)
    (accept : Word A → Bool) :
    eventFrequency D accept = ((univ.filter fun j => accept (D j) = true).card : ℚ) / m := by
  unfold eventFrequency
  rw [div_eq_mul_inv, ← sum_filter, sum_const, nsmul_eq_mul]

/-- A slice estimate is a difference of two counts over the list length `m`. -/
lemma slice_fits {I : Type} {A : I → Type} {m s : ℕ} (hm : 0 < m) (hs : m ≤ 2 ^ s)
    (D : Fin m → Word A) (a b : Word A → Bool) :
    Fits (eventFrequency D a - eventFrequency D b) s := by
  rw [eventFrequency_eq_card, eventFrequency_eq_card, ← sub_div]
  have ha : (univ.filter fun j => a (D j) = true).card ≤ m := by
    simpa using card_le_univ (univ.filter fun j => a (D j) = true)
  have hb : (univ.filter fun j => b (D j) = true).card ≤ m := by
    simpa using card_le_univ (univ.filter fun j => b (D j) = true)
  refine ⟨((univ.filter fun j => a (D j) = true).card : ℤ) -
      (univ.filter fun j => b (D j) = true).card, m, by exact_mod_cast hm.ne', by push_cast; rfl,
    ?_, by simpa using hs⟩
  refine le_trans ?_ hs
  omega

lemma tolerance_pos {K : Type} [Fintype K] [DecidableEq K] (b : K → ℕ) {ε : ℚ} (he : 0 < ε) :
    0 < tolerance b ε := by
  have : (0 : ℝ) < ε := by exact_mod_cast he
  unfold tolerance
  positivity

/-- The slice estimate of one call fits in `s` bits as soon as the list returned by that call
has at most `2^s` words. -/
theorem sliceEst_fits (j : ℕ) (u : Fin n → Bool) (l : ℕ) (ε : ℚ) (he : 0 < ε) (hr : ε ≤ 1)
    {s : ℕ} (hs : trials (Pair n)
      (Tests (inputBits (withThreshold (terms c P hd j u) (thresholds θ l))) ε)
      (tolerance (inputBits (withThreshold (terms c P hd j u) (thresholds θ l))) ε) ≤ 2 ^ s) :
    Fits (sliceEst c P θ hd j u l ε he) s := by
  have hspec := solverCall_spec c P θ hd j u l ε he hr
  have hm := hspec.1
  have : Nonempty (Tests (inputBits (withThreshold (terms c P hd j u) (thresholds θ l))) ε) :=
    panel_nonempty _ (by exact_mod_cast he)
  have hpos : 0 < trials (Pair n)
      (Tests (inputBits (withThreshold (terms c P hd j u) (thresholds θ l))) ε)
      (tolerance (inputBits (withThreshold (terms c P hd j u) (thresholds θ l))) ε) :=
    trials_pos (tolerance_pos _ he)
  unfold sliceEst
  exact slice_fits (hm ▸ hpos) (hm ▸ hs) _ _ _

/-! ### The instrumented program -/

/-- Interface of a clocked slice: a counted program which returns the slice estimate of each
call made by the algorithm (levels `1 ≤ j ≤ n`, `l ≤ 2j`), with charge at most `S` and output
size at most `s`. -/
structure SliceClock (τ : ℚ) (hτ : 0 < τ) (S s : ℕ) where
  run : ℕ → (Fin n → Bool) → ℕ → Counted ℚ
  val : ∀ j u l, (run j u l).val = sliceEst c P θ hd j u l (tol τ j) (tol_pos hτ j)
  cost : ∀ j u l, j ≤ n → l ≤ 2 * j → (run j u l).cost ≤ S
  fits : ∀ j u l, j ≤ n → l ≤ 2 * j →
    Fits (sliceEst c P θ hd j u l (tol τ j) (tol_pos hτ j)) s

/-- The interface is inhabited (by the uncharged program, with a size bound taken over the
finitely many calls); it constrains a clocked solver, it does not assume one. -/
theorem sliceClock_nonempty (τ : ℚ) (hτ : 0 < τ) :
    ∃ s, Nonempty (SliceClock c P θ hd τ hτ 0 s) := by
  classical
  let T : Finset (ℕ × (Fin n → Bool) × ℕ) := range (n + 1) ×ˢ univ ×ˢ range (2 * n + 1)
  let g : ℕ × (Fin n → Bool) × ℕ → ℕ := fun t =>
    scalarBits (sliceEst c P θ hd t.1 t.2.1 t.2.2 (tol τ t.1) (tol_pos hτ t.1))
  refine ⟨T.sup g, ⟨⟨fun j u l => ⟨sliceEst c P θ hd j u l (tol τ j) (tol_pos hτ j), 0⟩,
    fun _ _ _ => rfl, fun _ _ _ _ _ => le_rfl, fun j u l hj hl => ?_⟩⟩⟩
  have hmem : (j, u, l) ∈ T := by
    simp only [T, mem_product, mem_range, mem_univ, true_and]
    omega
  have h : g (j, u, l) ≤ T.sup g := le_sup (f := g) hmem
  exact Fits.ofBits h

/-- Counted filter. -/
def cfilter {α : Type} (p : α → Counted Bool) : List α → Counted (List α)
  | [] => pure []
  | a :: l => do
    let b ← p a
    let r ← cfilter p l
    tick 1
    pure (if b then a :: r else r)

lemma cfilter_val {α : Type} (p : α → Counted Bool) (l : List α) :
    (cfilter p l).val = l.filter fun a => (p a).val := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [cfilter, bind_val, pure_val, ih, List.filter_cons]

lemma cfilter_cost {α : Type} (p : α → Counted Bool) (l : List α) {k : ℕ}
    (hk : ∀ a ∈ l, (p a).cost ≤ k) : (cfilter p l).cost ≤ l.length * (k + 1) := by
  induction l with
  | nil => simp [cfilter]
  | cons a l ih =>
    have h1 := hk a (by simp)
    have h2 := ih fun b hb => hk b (List.mem_cons_of_mem _ hb)
    simp only [cfilter, bind_cost, tick_cost, pure_cost, List.length_cons]
    rw [Nat.succ_mul]
    omega

/-- Signed sum of the `2j+1` slices. -/
def cmassEst (run : ℕ → (Fin n → Bool) → ℕ → Counted ℚ) (j : ℕ) (u : Fin n → Bool) :
    Counted ℚ :=
  csum (fun l => do
    let v ← run j u l
    if l % 2 = 0 then pure v else cneg v) (List.range (2 * j + 1))

/-- Counted prefix search: creating the two children of a prefix is charged `2n`. -/
def csearch (cest : ℕ → (Fin n → Bool) → Counted ℚ) (thr : ℚ) : ℕ → Counted (List (Fin n → Bool))
  | 0 => do
    tick n
    pure [zero]
  | j + 1 =>
    if h : j < n then do
      let L ← csearch cest thr j
      tick (2 * n * L.length + 1)
      cfilter (fun cand => do
        let v ← cest (j + 1) cand
        cle thr v) (L.flatMap (children ⟨j, h⟩))
    else csearch cest thr j

/-- Counted insertion. Reducing the new label reads one bit and adds one word per row
(`|B|(n+1)`), finding the pivot scans the word (`n`), and clearing the pivot elsewhere reads one
bit, adds one word and writes one cell per row (`|B|(n+2)+1`). -/
def cinsertRow (B : List (Row n)) (v : Fin n → Bool) : Counted (List (Row n)) := do
  tick ((2 * B.length + 1) * (n + 2))
  pure (insertRow B v)

/-- Counted elimination. -/
def celimFrom : List (Row n) → List (Fin n → Bool) → Counted (List (Row n))
  | B, [] => pure B
  | B, v :: L => do
    let B' ← cinsertRow B v
    celimFrom B' L

/-- Form the search threshold once, even when the search has zero levels. -/
def searchThreshold (τ : ℚ) : Counted ℚ := do
  let s ← cmul τ τ
  let a ← cmul 3 s
  cdiv a 4

lemma searchThreshold_val (τ : ℚ) : (searchThreshold τ).val = 3 * τ ^ 2 / 4 := by
  simp only [searchThreshold, bind_val, cmul_val, cdiv_val, pow_two]

set_option synthInstance.maxSize 100000 in
set_option synthInstance.maxHeartbeats 2000000 in
lemma searchThreshold_cost {X : ℕ} {τ : ℚ} (hx : 2 ≤ X) (ht : scalarBits τ ≤ X) :
    (searchThreshold τ).cost ≤ X^32 := by
  have h3 : Fits (3 : ℚ) 3 := by simpa using Fits.natSelf 3
  have h4 : Fits (4 : ℚ) 4 := by simpa using Fits.natSelf 4
  have h := Fits.ofBits ht
  have : Fact (2 ≤ X) := ⟨hx⟩
  have : Fact (1 ≤ 1) := ⟨le_rfl⟩
  have : Pw X 1 X 1 0 := ⟨by simp⟩
  simp only [searchThreshold, bind_cost, cmul_cost, cmul_val, cdiv_cost]
  exact (Nat.add_le_add (opCost_le h h) (Nat.add_le_add (opCost_le h3 (h.mul h))
    (opCost_le (h3.mul (h.mul h)) h4))).trans (Pw.bound1 X _ hx (by decide))

/-- **The instrumented algorithm of Theorem 4.** -/
def csketch (run : ℕ → (Fin n → Bool) → ℕ → Counted ℚ) (τ : ℚ) : Counted (List (Row n)) := do
  let thr ← searchThreshold τ
  let L ← csearch (cmassEst run) thr n
  celimFrom [] L

lemma neg_one_pow_mul (l : ℕ) (v : ℚ) : (-1) ^ l * v = if l % 2 = 0 then v else -v := by
  split_ifs with h
  · rw [(Nat.even_iff.mpr h).neg_one_pow, one_mul]
  · rw [(Nat.odd_iff.mpr (by omega)).neg_one_pow, neg_one_mul]

lemma list_sum_range (f : ℕ → ℚ) (k : ℕ) :
    ((List.range k).map f).sum = ∑ l ∈ range k, f l := by
  induction k with
  | zero => simp
  | succ k ih => rw [List.range_succ, List.map_append, List.sum_append, ih, sum_range_succ]; simp

variable {c P θ hd}

lemma cmassEst_val {τ : ℚ} {hτ : 0 < τ} {S s : ℕ} (K : SliceClock c P θ hd τ hτ S s) (j : ℕ)
    (u : Fin n → Bool) : (cmassEst K.run j u).val = massEst c P θ hd τ hτ j u := by
  rw [cmassEst, csum_val, massEst, ← list_sum_range]
  congr 1
  refine List.map_congr_left fun l _ => ?_
  rw [neg_one_pow_mul, ← K.val]
  simp only [bind_val]
  split <;> simp

lemma cmassEst_bounds {τ : ℚ} {hτ : 0 < τ} {S s : ℕ} (K : SliceClock c P θ hd τ hτ S s) (j : ℕ)
    (hj : j ≤ n) (u : Fin n → Bool) :
    (cmassEst K.run j u).cost ≤ sumB (2 * n + 1) (S + (2 * (s + 1) + 3) ^ 2) s ∧
      Fits (cmassEst K.run j u).val ((s + 1) * (2 * n + 1)) := by
  have hlen : (List.range (2 * j + 1)).length ≤ 2 * n + 1 := by simp; omega
  have hfit : ∀ l ∈ List.range (2 * j + 1), Fits ((do
      let v ← K.run j u l
      if l % 2 = 0 then pure v else cneg v : Counted ℚ)).val s := by
    intro l hl
    have hl' : l ≤ 2 * j := by simpa [Nat.lt_succ_iff] using hl
    have hf := K.fits j u l hj hl'
    rw [← K.val] at hf
    simp only [bind_val]
    split
    · simpa using hf
    · simpa using hf.neg
  have hcost : ∀ l ∈ List.range (2 * j + 1), ((do
      let v ← K.run j u l
      if l % 2 = 0 then pure v else cneg v : Counted ℚ)).cost ≤ S + (2 * (s + 1) + 3) ^ 2 := by
    intro l hl
    have hl' : l ≤ 2 * j := by simpa [Nat.lt_succ_iff] using hl
    have hc := K.cost j u l hj hl'
    have hf := K.fits j u l hj hl'
    rw [← K.val] at hf
    simp only [bind_cost]
    split
    · simp only [pure_cost]; omega
    · simp only [cneg_cost]
      have := opCost_zero_le hf
      omega
  exact ⟨csum_cost' _ _ hlen hcost hfit, csum_fits' _ _ hlen hfit⟩

lemma csearch_val (cest : ℕ → (Fin n → Bool) → Counted ℚ) (thr : ℚ) :
    ∀ j, (csearch cest thr j).val = search (fun j u => (cest j u).val) thr j
  | 0 => rfl
  | j + 1 => by
    by_cases h : j < n
    · simp only [csearch, search, h, ↓reduceDIte, bind_val, cfilter_val, csearch_val cest thr j,
        cle_val]
    · simp only [csearch, search, h, ↓reduceDIte, csearch_val cest thr j]

lemma length_flatMap_children (i : Fin n) (L : List (Fin n → Bool)) :
    (L.flatMap (children i)).length = 2 * L.length := by
  induction L with
  | nil => rfl
  | cons a L ih => simp only [List.flatMap_cons, List.length_append, ih, children,
      List.length_cons, List.length_nil]; omega

/-- Cost of the search given a bound `R` on the retained prefixes per level, a bound `E` on the
charge of one estimate and the sizes `sE`, `t` of the estimates and of the threshold. -/
lemma csearch_cost (cest : ℕ → (Fin n → Bool) → Counted ℚ) (thr : ℚ) {R E sE t : ℕ}
    (hR : ∀ j, j ≤ n → (search (fun j u => (cest j u).val) thr j).length ≤ R)
    (hE : ∀ j u, j ≤ n → (cest j u).cost ≤ E)
    (hF : ∀ j u, j ≤ n → Fits (cest j u).val sE) (ht : Fits thr t) :
    ∀ j, j ≤ n → (csearch cest thr j).cost ≤
      n + j * (2 * n * R + 1 + 2 * R * (E + (2 * (t + 1) + 2 * (sE + 1) + 1) ^ 2 + 1))
  | 0, _ => by simp [csearch]
  | j + 1, hj => by
    have h : j < n := hj
    have ih := csearch_cost cest thr hR hE hF ht j h.le
    have hL := hR j h.le
    rw [← csearch_val] at hL
    have hfil := cfilter_cost (fun cand => do
        let v ← cest (j + 1) cand
        cle thr v) ((csearch cest thr j).val.flatMap (children ⟨j, h⟩))
      (k := E + (2 * (t + 1) + 2 * (sE + 1) + 1) ^ 2) (fun a _ => by
        simp only [bind_cost, cle_cost]
        have h1 := hE (j + 1) a hj
        have h2 := opCost_le ht (hF (j + 1) a hj)
        omega)
    rw [length_flatMap_children] at hfil
    simp only [csearch, h, ↓reduceDIte, bind_cost, tick_cost]
    have h3 : 2 * (csearch cest thr j).val.length *
        (E + (2 * (t + 1) + 2 * (sE + 1) + 1) ^ 2 + 1) ≤
        2 * R * (E + (2 * (t + 1) + 2 * (sE + 1) + 1) ^ 2 + 1) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hL)
    have h4 : 2 * n * (csearch cest thr j).val.length ≤ 2 * n * R :=
      Nat.mul_le_mul_left _ hL
    have hsucc : (j + 1) * (2 * n * R + 1 + 2 * R * (E + (2 * (t + 1) + 2 * (sE + 1) + 1) ^ 2 + 1))
        = j * (2 * n * R + 1 + 2 * R * (E + (2 * (t + 1) + 2 * (sE + 1) + 1) ^ 2 + 1)) +
          (2 * n * R + 1 + 2 * R * (E + (2 * (t + 1) + 2 * (sE + 1) + 1) ^ 2 + 1)) := by ring
    rw [hsucc]
    omega

lemma celimFrom_val : ∀ (L : List (Fin n → Bool)) (B : List (Row n)),
    (celimFrom B L).val = L.foldl insertRow B
  | [], _ => rfl
  | v :: L, B => by
    simp only [celimFrom, bind_val, List.foldl_cons]
    exact celimFrom_val L _

lemma celimFrom_cost : ∀ (L : List (Fin n → Bool)) (B : List (Row n)), Reduced B →
    (celimFrom B L).cost ≤ L.length * ((2 * n + 1) * (n + 2))
  | [], _, _ => by simp [celimFrom]
  | v :: L, B, hB => by
    have ih := celimFrom_cost L (insertRow B v) (insertRow_reduced B v hB)
    have hlen : (2 * B.length + 1) * (n + 2) ≤ (2 * n + 1) * (n + 2) :=
      Nat.mul_le_mul_right _ (by have := hB.length_le; omega)
    simp only [celimFrom, cinsertRow, bind_cost, tick_cost, pure_cost, bind_val, pure_val,
      List.length_cons]
    have hsucc : (L.length + 1) * ((2 * n + 1) * (n + 2)) =
        L.length * ((2 * n + 1) * (n + 2)) + (2 * n + 1) * (n + 2) := by ring
    rw [hsucc]
    omega

section Final
variable {τ : ℚ} {hτ : 0 < τ} {S s : ℕ} (K : SliceClock c P θ hd τ hτ S s)

/-- The instrumented program computes `sketch`. -/
theorem csketch_val : (csketch K.run τ).val = sketch c P θ hd τ hτ := by
  have e : (fun j u => (cmassEst K.run j u).val) = massEst c P θ hd τ hτ :=
    funext fun j => funext fun u => cmassEst_val K j u
  simp only [csketch, bind_val, searchThreshold_val, celimFrom_val, csearch_val, e]
  rfl

/-- **Cost of Theorem 4 relative to one clocked solver slice.** With `R = ⌊2/τ²⌋` retained
prefixes per level, the algorithm runs at most `n · 2R · (2n+1)` slices, each charged at most
`S`; the remaining arithmetic, list handling and binary elimination are charged the explicit
polynomial below. -/
theorem csketch_cost (hτ1 : τ ≤ 1) :
    (csketch K.run τ).cost ≤
      (searchThreshold τ).cost + (n + n * (2 * n * ⌊2 / τ ^ 2⌋₊ + 1 + 2 * ⌊2 / τ ^ 2⌋₊ *
        (sumB (2 * n + 1) (S + (2 * (s + 1) + 3) ^ 2) s +
          (2 * (scalarBits (3 * τ ^ 2 / 4) + 1) + 2 * ((s + 1) * (2 * n + 1) + 1) + 1) ^ 2 + 1)) +
      ⌊2 / τ ^ 2⌋₊ * ((2 * n + 1) * (n + 2))) := by
  have e : (fun j u => (cmassEst K.run j u).val) = massEst c P θ hd τ hτ :=
    funext fun j => funext fun u => cmassEst_val K j u
  have hR : ∀ j, j ≤ n →
      (search (fun j u => (cmassEst K.run j u).val) (3 * τ ^ 2 / 4) j).length ≤ ⌊2 / τ ^ 2⌋₊ := by
    intro j hj
    rw [e]
    have h := retained_per_level (c := c) (P := P) (θ := θ) hd τ hτ hτ1 j hj
    apply Nat.le_floor
    have h2 : ((2 / τ ^ 2 : ℚ) : ℝ) = 2 / (τ : ℝ) ^ 2 := by push_cast; rfl
    rw [← h2] at h
    exact_mod_cast h
  have hs := csearch_cost (cmassEst K.run) (3 * τ ^ 2 / 4) hR
    (fun j u hj => (cmassEst_bounds K j hj u).1) (fun j u hj => (cmassEst_bounds K j hj u).2)
    (Fits.of_bits _) n le_rfl
  have hLlen := hR n le_rfl
  rw [← csearch_val] at hLlen
  have he := celimFrom_cost (csearch (cmassEst K.run) (3 * τ ^ 2 / 4) n).val []
    ⟨by simp, by simp⟩
  have he' := he.trans (Nat.mul_le_mul_right _ hLlen)
  simp only [csketch, bind_cost, searchThreshold_val]
  exact Nat.add_le_add (le_refl _) (Nat.add_le_add hs he')

end Final

/-- The number of solver calls made by `sketch`: at coordinate `j` each retained prefix has two
children, and the estimate of a child at level `j+1` uses one call for every `0 ≤ l ≤ 2(j+1)`. -/
def callCount (τ : ℚ) (hτ : 0 < τ) : ℕ :=
  ∑ j ∈ range n, 2 * (search (massEst c P θ hd τ hτ) (3 * τ ^ 2 / 4) j).length * (2 * (j + 1) + 1)

/-- At most `n · 2⌊2/τ²⌋ · (2n+1)` calls of the Theorem 1 solver. -/
theorem callCount_le (τ : ℚ) (hτ : 0 < τ) (hτ1 : τ ≤ 1) :
    callCount (c := c) (P := P) (θ := θ) (hd := hd) τ hτ ≤
      n * (2 * ⌊2 / τ ^ 2⌋₊ * (2 * n + 1)) := by
  unfold callCount
  calc _ ≤ ∑ _j ∈ range n, 2 * ⌊2 / τ ^ 2⌋₊ * (2 * n + 1) := by
        refine sum_le_sum fun j hj => ?_
        have hj' : j < n := mem_range.mp hj
        have h := retained_per_level (c := c) (P := P) (θ := θ) hd τ hτ hτ1 j hj'.le
        have h2 : ((2 / τ ^ 2 : ℚ) : ℝ) = 2 / (τ : ℝ) ^ 2 := by push_cast; rfl
        rw [← h2] at h
        have h3 : (search (massEst c P θ hd τ hτ) (3 * τ ^ 2 / 4) j).length ≤ ⌊2 / τ ^ 2⌋₊ :=
          Nat.le_floor (by exact_mod_cast h)
        exact Nat.mul_le_mul (Nat.mul_le_mul_left _ h3) (by omega)
    _ = _ := by rw [sum_const, card_range, smul_eq_mul]

end ThresholdCounting.Sketch
