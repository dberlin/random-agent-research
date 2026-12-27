module

public import GaussianExecute
public import ClockList

@[expose] public section

/-! Rational Gaussian scores: one positive clearing multiplier per comparison.
The charged computation constructs the two tables consumed by the Gaussian algorithm.
Neither the powers nor the sets of indices are changed. -/
namespace ThresholdCounting.Normal.Clear
open Counted ProductPanel Finset

variable {I K : Type} {J : K → Type} {d : ℕ}

def terms (m : K → ℚ) (f : ∀ k, J k → Monomial I) : ∀ k, J k → Monomial I :=
  fun k j => ⟨m k * (f k j).coeff, (f k j).powers⟩

def thresholds (m a : K → ℚ) : K → ℚ := fun k => m k * a k

/-- A certificate for a supplied multiplier. It need not itself be integral. -/
structure Valid (m : K → ℚ) (f : ∀ k, J k → Monomial I) (a : K → ℚ) : Prop where
  pos : ∀ k, 0 < m k
  coeff : ∀ k j, (terms m f k j).coeff.den = 1
  threshold : ∀ k, (thresholds m a k).den = 1

theorem powers (m : K → ℚ) (f : ∀ k, J k → Monomial I) (k : K) (j : J k) :
    (terms m f k j).powers = (f k j).powers := rfl

theorem degree (m : K → ℚ) {f : ∀ k, J k → Monomial I} (hd : ∀ k j, (f k j).degree ≤ d) :
    ∀ k j, (terms m f k j).degree ≤ d := hd

theorem degree_eq (m : K → ℚ) (f : ∀ k, J k → Monomial I) (k : K) (j : J k) :
    (terms m f k j).degree = (f k j).degree := rfl

section Semantics
variable [∀ k, Fintype (J k)] {f : ∀ k, J k → Monomial I} {m a : K → ℚ}

theorem comparisons (h : Valid m f a) (x : I → ℝ) (k : K) :
    ((thresholds m a k : ℝ) ≤ ∑ j, (terms m f k j).realValue x) ↔
    ((a k : ℝ) ≤ ∑ j, (f k j).realValue x) := by
  have hp : (0 : ℝ) < m k := by exact_mod_cast h.pos k
  have e : ∑ j, (terms m f k j).realValue x = (m k : ℝ) * ∑ j, (f k j).realValue x := by
    rw [mul_sum]
    refine sum_congr rfl fun j _ => ?_
    simp only [terms, Monomial.realValue, Rat.cast_mul, mul_assoc]
  rw [e, thresholds, Rat.cast_mul]
  exact mul_le_mul_iff_of_pos_left hp

theorem query (h : Valid m f a) (event : (K → Bool) → Bool) (x : I → ℝ) :
    Independent.query (terms m f) (thresholds m a) event x = Independent.query f a event x := by
  unfold Independent.query
  simp only [funext fun k => decide_eq_decide.mpr (comparisons h x k)]

end Semantics

/-! ### Original encoding and the default clearing factor -/

def termSize (t : Monomial I) : ℕ := 1 + scalarBits t.coeff + t.powers.length

def rowSize (js : ∀ k, Order (J k)) (f : ∀ k, J k → Monomial I) (a : K → ℚ) (k : K) : ℕ :=
  1 + scalarBits (a k) + ((js k).items.map fun j => termSize (f k j)).sum

/-- The Gaussian encoding, including tolerance and the two padding cells. -/
def size (io : Order I) (ko : Order K) (js : ∀ k, Order (J k))
    (f : ∀ k, J k → Monomial I) (a : K → ℚ) (ε : ℚ) : ℕ :=
  io.items.length + ko.items.length + (ko.items.map (rowSize js f a)).sum + scalarBits ε + 2

def inputSize (io : Order I) (ko : Order K) (js : ∀ k, Order (J k))
    (f : ∀ k, J k → Monomial I) (a : K → ℚ) (ε : ℚ) (m : K → ℚ) : ℕ :=
  size io ko js f a ε + (ko.items.map fun k => scalarBits (m k)).sum

private theorem part {α : Type} (l : List α) (b : α → ℕ) {x : α} (hx : x ∈ l) :
    b x ≤ (l.map b).sum := by
  induction l with
  | nil => simp at hx
  | cons y ys ih =>
    rw [List.map_cons, List.sum_cons]
    rcases List.mem_cons.mp hx with rfl | h
    · exact Nat.le_add_right ..
    · exact (ih h).trans (Nat.le_add_left ..)

private theorem count {α : Type} (g : α → Monomial I) (l : List α) :
    l.length ≤ (l.map fun j => termSize (g j)).sum := by
  induction l with
  | nil => simp
  | cons j l ih => simp only [List.length_cons, List.map_cons, List.sum_cons, termSize] at *; omega

def denProd {α : Type} (g : α → Monomial I) (l : List α) : ℕ :=
  (l.map fun j => (g j).coeff.den).prod

private theorem denProd_spec {α : Type} (g : α → Monomial I) (l : List α) :
    0 < denProd g l ∧ denProd g l ≤ 2 ^ (l.map fun j => termSize (g j)).sum ∧
    ∀ j ∈ l, (g j).coeff.den ∣ denProd g l := by
  induction l with
  | nil => simp [denProd]
  | cons i l ih =>
    change 0 < (g i).coeff.den * denProd g l ∧
      (g i).coeff.den * denProd g l ≤ 2 ^ ((i :: l).map fun j => termSize (g j)).sum ∧
      ∀ j ∈ i :: l, (g j).coeff.den ∣ (g i).coeff.den * denProd g l
    refine ⟨Nat.mul_pos (g i).coeff.den_pos ih.1, ?_, ?_⟩
    · rw [List.map_cons, List.sum_cons, pow_add]
      exact Nat.mul_le_mul ((Fits.ofBits (q := (g i).coeff) (n := termSize (g i))
        (by unfold termSize; omega)).reduced.2) ih.2.1
    · intro j hj
      rcases List.mem_cons.mp hj with rfl | h
      · exact dvd_mul_right ..
      · exact dvd_mul_of_dvd_right (ih.2.2 j h) _

/-- Multiply all coefficient denominators and the threshold denominator in this row only. -/
def product (js : ∀ k, Order (J k)) (f : ∀ k, J k → Monomial I) (a : K → ℚ) (k : K) : ℚ :=
  ((a k).den * denProd (f k) (js k).items : ℕ)

private theorem integral (q : ℚ) {n : ℕ} (h : q.den ∣ n) : ((n : ℚ) * q).den = 1 := by
  have e : ((q.num * (n / q.den : ℕ) : ℤ) : ℚ) = (n : ℚ) * q := by
    rw [Int.cast_mul, Int.cast_natCast, Nat.cast_div h (by positivity)]
    calc (q.num : ℚ) * (n / (q.den : ℚ)) = n * ((q.num : ℚ) / q.den) := by ring
      _ = _ := by rw [Rat.num_div_den]
  rw [← e, Rat.den_intCast]

theorem valid_of_dvd (f : ∀ k, J k → Monomial I) (a : K → ℚ) (n : K → ℕ)
    (hp : ∀ k, 0 < n k) (hc : ∀ k j, (f k j).coeff.den ∣ n k) (ha : ∀ k, (a k).den ∣ n k) :
    Valid (fun k => (n k : ℚ)) f a :=
  ⟨fun k => by exact_mod_cast hp k, fun k j => integral _ (hc k j), fun k => integral _ (ha k)⟩

theorem product_valid (js : ∀ k, Order (J k)) (f : ∀ k, J k → Monomial I) (a : K → ℚ) :
    Valid (product js f a) f a := by
  apply valid_of_dvd f a (fun k => (a k).den * denProd (f k) (js k).items)
  · exact fun k => Nat.mul_pos (a k).den_pos (denProd_spec _ _).1
  · exact fun k j => dvd_mul_of_dvd_right ((denProd_spec (f k) (js k).items).2.2 j ((js k).all j)) _
  · exact fun _ => dvd_mul_right ..

section Sizes
variable (io : Order I) (ko : Order K) (js : ∀ k, Order (J k))
  (f : ∀ k, J k → Monomial I) (a : K → ℚ) (ε : ℚ)

theorem two : 2 ≤ size io ko js f a ε := Nat.le_add_left ..

theorem rows : ko.items.length ≤ size io ko js f a ε := by unfold size; omega

theorem row_le (k : K) : rowSize js f a k ≤ size io ko js f a ε := by
  have := part ko.items (rowSize js f a) (ko.all k)
  unfold size; omega

theorem product_fits (k : K) : Fits (product js f a k) (size io ko js f a ε) := by
  refine Fits.mono ?_ (row_le io ko js f a ε k)
  apply Fits.nat
  rw [rowSize, pow_add]
  exact Nat.mul_le_mul ((Fits.of_bits (a k)).reduced.2.trans
    (Nat.pow_le_pow_right (by decide) (Nat.le_add_left ..))) (denProd_spec _ _).2.1

theorem supplied_fits (m : K → ℚ) (k : K) : Fits (m k) (inputSize io ko js f a ε m) := by
  apply Fits.ofBits
  exact (part ko.items (fun i => scalarBits (m i)) (ko.all k)).trans (Nat.le_add_left ..)

/-- The encoded scalars are exactly signed integers, with a linear digit bound
even when a row is empty or all its coefficients vanish. -/
def integerBits (q : ℚ) (L : ℕ) : Prop :=
  (q.num : ℚ) = q ∧ Nat.log 2 q.num.natAbs + 1 ≤ 2 * L + 1

private theorem integer_bound {m : K → ℚ} (h : Valid m f a) {L : ℕ}
    (hl : size io ko js f a ε ≤ L) (hm : ∀ k, Fits (m k) L) (k : K) :
    integerBits (thresholds m a k) L ∧ ∀ j, integerBits (terms m f k j).coeff L := by
  have hr := (row_le io ko js f a ε k).trans hl
  unfold rowSize at hr
  have aux (q : ℚ) (hq : scalarBits q ≤ L) (he : (m k * q).den = 1) :
      integerBits (m k * q) L := by
    refine ⟨(Rat.den_eq_one_iff _).mp he, ?_⟩
    have hn := ((hm k).mul (Fits.ofBits hq)).reduced.1
    have := (Nat.log_mono_right (b := 2) hn).trans_eq (Nat.log_pow (by decide) _)
    omega
  refine ⟨aux (a k) (by omega) (h.threshold k), fun j => aux (f k j).coeff ?_ (h.coeff k j)⟩
  have hj := part (js k).items (fun i => termSize (f k i)) ((js k).all j)
  unfold termSize at hj hr; omega

theorem supplied_integer_bits {m : K → ℚ} (h : Valid m f a) (k : K) :
    integerBits (thresholds m a k) (inputSize io ko js f a ε m) ∧
    ∀ j, integerBits (terms m f k j).coeff (inputSize io ko js f a ε m) :=
  integer_bound io ko js f a ε h (Nat.le_add_right ..) (supplied_fits io ko js f a ε m) k

theorem automatic_integer_bits (k : K) :
    integerBits (thresholds (product js f a) a k) (size io ko js f a ε) ∧
    ∀ j, integerBits (terms (product js f a) f k j).coeff (size io ko js f a ε) :=
  integer_bound io ko js f a ε (product_valid js f a) le_rfl (product_fits io ko js f a ε) k

private theorem sum_scale {α : Type} (l : List α) (u v : α → ℕ) (M : ℕ)
    (h : ∀ i, u i ≤ M * v i) : (l.map u).sum ≤ M * (l.map v).sum := by
  induction l with
  | nil => simp
  | cons i l ih =>
    rw [List.map_cons, List.map_cons, List.sum_cons, List.sum_cons, mul_add]
    exact Nat.add_le_add (h i) ih

private theorem size_bound (m : K → ℚ) {L : ℕ} (hL : size io ko js f a ε ≤ L)
    (hm : ∀ k, Fits (m k) L) : size io ko js (terms m f) (thresholds m a) ε ≤ L ^ 10 := by
  have hl := (two io ko js f a ε).trans hL
  let M := 2 * L + 3
  have hb (k : K) (q : ℚ) : 1 + scalarBits (m k * q) ≤ M * (1 + scalarBits q) := by
    have := ((hm k).mul (Fits.of_bits q)).bits
    unfold M; nlinarith
  have keep (n : ℕ) : n ≤ M * n := Nat.le_mul_of_pos_left _ (by unfold M; omega)
  have hr (k : K) : rowSize js (terms m f) (thresholds m a) k ≤ M * rowSize js f a k := by
    rw [rowSize, rowSize, mul_add]
    refine Nat.add_le_add (hb k (a k)) (sum_scale _ _ _ _ fun j => ?_)
    rw [termSize, termSize, mul_add]
    exact Nat.add_le_add (hb k (f k j).coeff) (keep _)
  refine le_trans ?_ ((Nat.mul_le_mul_left M hL).trans ?_)
  · unfold size
    rw [mul_add, mul_add, mul_add]
    exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (keep _) (sum_scale _ _ _ _ hr))
      (keep _)) (keep _)
  · have : Fact (2 ≤ L) := ⟨hl⟩
    have : Fact (1 ≤ 1) := ⟨le_rfl⟩
    have : Pw L 1 L 1 0 := ⟨by simp⟩
    unfold M
    exact Pw.bound1 L _ hl (by decide)

theorem supplied_size (m : K → ℚ) : size io ko js (terms m f) (thresholds m a) ε ≤
    inputSize io ko js f a ε m ^ 10 :=
  size_bound io ko js f a ε m (Nat.le_add_right ..) (supplied_fits io ko js f a ε m)

theorem automatic_size : size io ko js (terms (product js f a) f) (thresholds (product js f a) a) ε ≤
    size io ko js f a ε ^ 10 :=
  size_bound io ko js f a ε _ le_rfl (product_fits io ko js f a ε)

end Sizes

/-! ### Charged, dependent table construction, including the empty order -/

def build {α : Type} [DecidableEq α] {β : α → Type} (z : ∀ i, β i)
    (v : ∀ i, Counted (β i)) : List α → Counted (∀ i, β i)
  | [] => pure z
  | i :: l => do
    let x ← v i
    let t ← build z v l
    tick 2
    pure (Function.update t i x)

theorem build_val {α : Type} [DecidableEq α] {β : α → Type} (z : ∀ i, β i)
    (v : ∀ i, Counted (β i)) (o : Order α) : (build z v o.items).val = fun i => (v i).val := by
  funext i
  suffices ∀ l : List α, i ∈ l → (build z v l).val i = (v i).val from this _ (o.all i)
  intro l
  induction l with
  | nil => simp
  | cons j l ih =>
    intro hi
    simp only [build, bind_val, pure_val]
    by_cases h : i = j
    · subst j; rw [Function.update_self]
    · rw [Function.update_of_ne h]; exact ih ((List.mem_cons.mp hi).resolve_left h)

theorem build_cost {α : Type} [DecidableEq α] {β : α → Type} (z : ∀ i, β i)
    (v : ∀ i, Counted (β i)) (l : List α) {c : ℕ} (h : ∀ i, (v i).cost ≤ c) :
    (build z v l).cost ≤ l.length * (c + 2) := by
  induction l with
  | nil => simp [build]
  | cons i l ih =>
    simp only [build, bind_cost, tick_cost, pure_cost, List.length_cons]
    rw [Nat.succ_mul]; have := h i; omega

def cden {α : Type} (g : α → Monomial I) (n : ℕ) : List α → Counted ℚ
  | [] => pure 1
  | j :: l => do
    tick (n + 1)
    let r ← cden g n l
    cmul (g j).coeff.den r

private theorem cden_val {α : Type} (g : α → Monomial I) (n : ℕ) (l : List α) :
    (cden g n l).val = (denProd g l : ℚ) := by
  induction l with
  | nil => simp [cden, denProd]
  | cons i l ih => simp [cden, ih, denProd]

def cproduct (js : ∀ k, Order (J k)) (f : ∀ k, J k → Monomial I) (a : K → ℚ) (k : K) :
    Counted ℚ := do
  let r ← cden (f k) (js k).items.length (js k).items
  cmul (a k).den r

private theorem cproduct_val (js : ∀ k, Order (J k)) (f : ∀ k, J k → Monomial I)
    (a : K → ℚ) (k : K) : (cproduct js f a k).val = product js f a k := by
  simp [cproduct, cden_val, product]

private abbrev op (L : ℕ) := (4 * L + 5) ^ 2

private theorem cden_cost {α : Type} (g : α → Monomial I) (n : ℕ) (l : List α)
    {L : ℕ} (hn : n ≤ L) (hl : (l.map fun j => termSize (g j)).sum ≤ L) :
    (cden g n l).cost ≤ l.length * (L + 1 + op L) := by
  induction l with
  | nil => simp [cden]
  | cons j l ih =>
    rw [List.map_cons, List.sum_cons] at hl
    have ht : (l.map fun i => termSize (g i)).sum ≤ L := by omega
    have hx : Fits ((g j).coeff.den : ℚ) L := Fits.nat (Fits.ofBits
      (q := (g j).coeff) (n := L) (by unfold termSize at hl; omega)).reduced.2
    have hy : Fits (cden g n l).val L := by
      rw [cden_val]; exact (Fits.nat (denProd_spec _ _).2.1).mono ht
    have hc : opCost (g j).coeff.den (cden g n l).val ≤ op L := opCost_le' hx hy le_rfl le_rfl
    have := ih ht
    simp only [cden, bind_cost, tick_cost, cmul_cost, List.length_cons]
    rw [Nat.succ_mul]; omega

private abbrev factorCost (L : ℕ) := L * (L + 1 + op L) + op L + L

private theorem cproduct_cost (js : ∀ k, Order (J k)) (f : ∀ k, J k → Monomial I)
    (a : K → ℚ) (k : K) {L : ℕ} (hr : rowSize js f a k ≤ L) :
    (cproduct js f a k).cost ≤ factorCost L := by
  unfold rowSize at hr
  have ht : ((js k).items.map fun j => termSize (f k j)).sum ≤ L := by omega
  have hn := (count (f k) (js k).items).trans ht
  have hc := (cden_cost (f k) _ _ hn ht).trans (Nat.mul_le_mul_right _ hn)
  have hx : Fits ((a k).den : ℚ) L := Fits.nat (Fits.ofBits (q := a k) (n := L) (by omega)).reduced.2
  have hy : Fits (cden (f k) (js k).items.length (js k).items).val L := by
    rw [cden_val]; exact (Fits.nat (denProd_spec _ _).2.1).mono ht
  simp only [cproduct, bind_cost, cmul_cost]
  exact (Nat.add_le_add hc (opCost_le' hx hy le_rfl le_rfl)).trans (Nat.le_add_right ..)

section Algorithm
variable [DecidableEq K] [∀ k, DecidableEq (J k)]

def cterm {α : Type} (g : α → Monomial I) (n : ℕ) (r : ℚ) (j : α) : Counted (Monomial I) := do
  tick n
  let c ← cmul r (g j).coeff
  pure ⟨c, (g j).powers⟩

def crow (ko : Order K) (js : ∀ k, Order (J k)) (f : ∀ k, J k → Monomial I)
    (a : K → ℚ) (s : K → Counted ℚ) (k : K) : Counted ((J k → Monomial I) × ℚ) := do
  tick (3 * ko.items.length)
  let r ← s k
  let b ← cmul r (a k)
  let t ← build (fun _ => (⟨0, []⟩ : Monomial I)) (cterm (f k) (js k).items.length r) (js k).items
  pure (t, b)

def run (ko : Order K) (js : ∀ k, Order (J k)) (f : ∀ k, J k → Monomial I)
    (a : K → ℚ) (s : K → Counted ℚ) : Counted ((∀ k, J k → Monomial I) × (K → ℚ)) := do
  let t ← build (β := fun k => (J k → Monomial I) × ℚ) (fun _ => (fun _ => ⟨0, []⟩, 0))
    (crow ko js f a s) ko.items
  pure (fun k => (t k).1, fun k => (t k).2)

/-- A lookup of each supplied factor and one multiplication for each output scalar. -/
def supplied (ko : Order K) (js : ∀ k, Order (J k)) (f : ∀ k, J k → Monomial I)
    (a m : K → ℚ) : Counted ((∀ k, J k → Monomial I) × (K → ℚ)) :=
  run ko js f a (fun k => ⟨m k, ko.items.length⟩)

/-- Construct and use the product internally; no multiplier is part of this input. -/
def automatic (ko : Order K) (js : ∀ k, Order (J k)) (f : ∀ k, J k → Monomial I)
    (a : K → ℚ) : Counted ((∀ k, J k → Monomial I) × (K → ℚ)) :=
  run ko js f a (cproduct js f a)

variable (ko : Order K) (js : ∀ k, Order (J k)) (f : ∀ k, J k → Monomial I) (a : K → ℚ)

private theorem run_val (s : K → Counted ℚ) : (run ko js f a s).val =
    (terms (fun k => (s k).val) f, thresholds (fun k => (s k).val) a) := by
  simp only [run, bind_val, pure_val, build_val, crow, cmul_val, cterm]
  rfl

theorem supplied_val (m : K → ℚ) : (supplied ko js f a m).val = (terms m f, thresholds m a) :=
  run_val ko js f a (fun k => ⟨m k, ko.items.length⟩)

theorem automatic_val : (automatic ko js f a).val =
    (terms (product js f a) f, thresholds (product js f a) a) := by
  simp only [automatic, run_val, cproduct_val]

private abbrev rowCost (L : ℕ) := 3 * L + (factorCost L + (op L + (L * (L + op L + 2) + 0)))

omit [DecidableEq K] in
private theorem crow_cost (s : K → Counted ℚ) (k : K) {L : ℕ} (hk : ko.items.length ≤ L)
    (hr : rowSize js f a k ≤ L) (hs : Fits (s k).val L) (hc : (s k).cost ≤ factorCost L) :
    (crow ko js f a s k).cost ≤ rowCost L := by
  unfold rowSize at hr
  have ht : ((js k).items.map fun j => termSize (f k j)).sum ≤ L := by omega
  have hn := (count (f k) (js k).items).trans ht
  have ha : opCost (s k).val (a k) ≤ op L :=
    opCost_le' hs (Fits.of_bits _) le_rfl (by omega)
  have hj (j : J k) : (cterm (f k) (js k).items.length (s k).val j).cost ≤ L + op L := by
    have hj := (part (js k).items (fun i => termSize (f k i)) ((js k).all j)).trans ht
    unfold termSize at hj
    simp only [cterm, bind_cost, tick_cost, cmul_cost, pure_cost, add_zero]
    exact Nat.add_le_add hn (opCost_le' hs (Fits.of_bits _) le_rfl (by omega))
  simp only [crow, bind_cost, tick_cost, cmul_cost, pure_cost, rowCost]
  exact Nat.add_le_add (Nat.mul_le_mul_left _ hk) (Nat.add_le_add hc (Nat.add_le_add ha
    (Nat.add_le_add ((build_cost _ _ _ hj).trans (Nat.mul_le_mul_right _ hn)) le_rfl)))

private theorem poly {L : ℕ} (hl : 2 ≤ L) : L * (rowCost L + 2) ≤ L ^ 20 := by
  have : Fact (2 ≤ L) := ⟨hl⟩
  have : Fact (1 ≤ 1) := ⟨le_rfl⟩
  have : Pw L 1 L 1 0 := ⟨by simp⟩
  unfold rowCost factorCost op
  exact Pw.bound1 L _ hl (by decide)

private theorem run_cost (io : Order I) (ε : ℚ) (s : K → Counted ℚ) {L : ℕ}
    (hL : size io ko js f a ε ≤ L) (hs : ∀ k, Fits (s k).val L)
    (hc : ∀ k, (s k).cost ≤ factorCost L) : (run ko js f a s).cost ≤ L ^ 20 := by
  have hk := (rows io ko js f a ε).trans hL
  have h (k : K) := crow_cost ko js f a s k hk ((row_le io ko js f a ε k).trans hL) (hs k) (hc k)
  simp only [run, bind_cost, pure_cost, add_zero]
  exact (build_cost _ _ _ h).trans ((Nat.mul_le_mul_right _ hk).trans
    (poly ((two io ko js f a ε).trans hL)))

end Algorithm

variable [DecidableEq K] [∀ k, DecidableEq (J k)]
  (io : Order I) (ko : Order K) (js : ∀ k, Order (J k)) (f : ∀ k, J k → Monomial I)
  (a : K → ℚ) (ε : ℚ)

theorem supplied_cost (m : K → ℚ) : (supplied ko js f a m).cost ≤ inputSize io ko js f a ε m ^ 20 := by
  refine run_cost ko js f a io ε (fun k => ⟨m k, ko.items.length⟩) (Nat.le_add_right ..)
    (supplied_fits io ko js f a ε m) (fun _ => ?_)
  have hk : ko.items.length ≤ inputSize io ko js f a ε m :=
    (rows io ko js f a ε).trans (Nat.le_add_right ..)
  exact hk.trans (Nat.le_add_left ..)

theorem automatic_cost : (automatic ko js f a).cost ≤ size io ko js f a ε ^ 20 := by
  refine run_cost ko js f a io ε (cproduct js f a) le_rfl (fun k => ?_) (fun k => ?_)
  · rw [cproduct_val]; exact product_fits io ko js f a ε k
  · exact cproduct_cost js f a k (row_le io ko js f a ε k)

theorem supplied_output_size (m : K → ℚ) :
    size io ko js (supplied ko js f a m).val.1 (supplied ko js f a m).val.2 ε ≤
      inputSize io ko js f a ε m ^ 10 := by
  rw [supplied_val]; exact supplied_size io ko js f a ε m

theorem automatic_output_size :
    size io ko js (automatic ko js f a).val.1 (automatic ko js f a).val.2 ε ≤
      size io ko js f a ε ^ 10 := by
  rw [automatic_val]; exact automatic_size io ko js f a ε

#print axioms query
#print axioms degree_eq
#print axioms valid_of_dvd
#print axioms product_valid
#print axioms product_fits
#print axioms supplied_integer_bits
#print axioms automatic_integer_bits
#print axioms supplied_val
#print axioms supplied_size
#print axioms supplied_output_size
#print axioms supplied_cost
#print axioms automatic_val
#print axioms automatic_size
#print axioms automatic_output_size
#print axioms automatic_cost

end ThresholdCounting.Normal.Clear
