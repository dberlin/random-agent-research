module

public import ClockSampler

@[expose] public section

/-! Generic instrumented building blocks used to replace declared tallies by twins:
operations on natural numbers (charged as rational operations on the actual operands), counted
list maps and folds, deduplication, the binary logarithm by halving, floor and ceiling of a
rational (one integer division of the actual numerator by the actual denominator). -/
namespace ThresholdCounting
open Counted Finset

/-! ### Natural-number operations -/

def naddc (x y : ℕ) : Counted ℕ := ⟨x + y, opCost x y⟩
def nmulc (x y : ℕ) : Counted ℕ := ⟨x * y, opCost x y⟩
def ndivc (x y : ℕ) : Counted ℕ := ⟨x / y, opCost x y⟩
def nsubc (x y : ℕ) : Counted ℕ := ⟨x - y, opCost x y⟩
def nmaxc (x y : ℕ) : Counted ℕ := ⟨max x y, opCost x y⟩
def neqc (x y : ℕ) : Counted Bool := ⟨decide (x = y), opCost x y⟩
/-- Integer product. -/
def imulc (x y : ℤ) : Counted ℤ := ⟨x * y, opCost x y⟩
/-- Reduction modulo a positive `m`, returned as an element of `Fin m`. -/
def cmodFin {m : ℕ} (hm : 0 < m) (s : ℕ) : Counted (Fin m) := ⟨⟨s % m, Nat.mod_lt _ hm⟩, opCost s m⟩
/-- Inverse of a rational: one division `1 / x`. -/
def cinv (x : ℚ) : Counted ℚ := ⟨x⁻¹, opCost 1 x⟩

@[simp] lemma naddc_val (x y : ℕ) : (naddc x y).val = x + y := rfl
@[simp] lemma nmulc_val (x y : ℕ) : (nmulc x y).val = x * y := rfl
@[simp] lemma ndivc_val (x y : ℕ) : (ndivc x y).val = x / y := rfl
@[simp] lemma nsubc_val (x y : ℕ) : (nsubc x y).val = x - y := rfl
@[simp] lemma nmaxc_val (x y : ℕ) : (nmaxc x y).val = max x y := rfl
@[simp] lemma neqc_val (x y : ℕ) : (neqc x y).val = decide (x = y) := rfl
@[simp] lemma imulc_val (x y : ℤ) : (imulc x y).val = x * y := rfl
@[simp] lemma cinv_val (x : ℚ) : (cinv x).val = x⁻¹ := rfl
@[simp] lemma naddc_cost (x y : ℕ) : (naddc x y).cost = opCost x y := rfl
@[simp] lemma nmulc_cost (x y : ℕ) : (nmulc x y).cost = opCost x y := rfl
@[simp] lemma ndivc_cost (x y : ℕ) : (ndivc x y).cost = opCost x y := rfl
@[simp] lemma nsubc_cost (x y : ℕ) : (nsubc x y).cost = opCost x y := rfl
@[simp] lemma nmaxc_cost (x y : ℕ) : (nmaxc x y).cost = opCost x y := rfl
@[simp] lemma neqc_cost (x y : ℕ) : (neqc x y).cost = opCost x y := rfl
@[simp] lemma imulc_cost (x y : ℤ) : (imulc x y).cost = opCost x y := rfl
@[simp] lemma cinv_cost (x : ℚ) : (cinv x).cost = opCost 1 x := rfl

lemma opCost_nat {x y G : ℕ} (hx : x ≤ 2^G) (hy : y ≤ 2^G) : opCost x y ≤ opB G :=
  opCost_le' (Fits.nat hx) (Fits.nat hy) le_rfl le_rfl

lemma opCost_fits {x y : ℚ} {G : ℕ} (hx : Fits x G) (hy : Fits y G) : opCost x y ≤ opB G :=
  opCost_le' hx hy le_rfl le_rfl

lemma pow_le_pow_of {a b : ℕ} (h : a ≤ b) : 2^a ≤ 2^b := Nat.pow_le_pow_right (by decide) h

lemma le_two_pow_self (n : ℕ) : n ≤ 2^n := Nat.lt_two_pow_self.le

lemma fitsInt {z : ℤ} {n : ℕ} (h : z.natAbs ≤ 2^n) : Fits (z : ℚ) n :=
  ⟨z, 1, one_ne_zero, by simp, h, by simpa using Nat.one_le_two_pow⟩

/-! ### Floor, ceiling, fractional part -/

/-- Floor of a rational: one integer division of its numerator by its denominator. -/
def cfloor (x : ℚ) : Counted ℤ := ⟨x.num / (x.den : ℤ), opCost x.num x.den⟩

lemma cfloor_val (x : ℚ) : (cfloor x).val = ⌊x⌋ := Rat.floor_def'.symm

/-- Pay for signed numerator negation, floor division, quotient negation
and clipping. The absolute ceiling cannot exceed the absolute input
numerator, since the denominator is a positive integer. -/
def cceil (x : ℚ) : Counted ℕ := ⟨(-((-x).num / ((-x).den : ℤ))).toNat, 4 * opCost x.num x.den⟩

lemma cceil_val (x : ℚ) : (cceil x).val = ⌈x⌉₊ := by
  have h : -((-x).num / ((-x).den : ℤ)) = ⌈x⌉ := by
    rw [← Rat.floor_def', Int.floor_neg, neg_neg]
  simp only [cceil, h]
  rfl

lemma opCost_numden_le (x : ℚ) : opCost x.num x.den ≤ (4 * scalarBits x + 5) ^ 2 := by
  have h1 := (fitsInt (z := x.num) (rat_num_le' x)).bits
  have h2 := (Fits.nat (n := scalarBits x) (rat_den_le' x)).bits
  unfold opCost; exact Nat.pow_le_pow_left (by omega) 2
where
  rat_num_le' (q : ℚ) : q.num.natAbs ≤ 2 ^ scalarBits q :=
    ((Nat.le_succ _).trans (Nat.le_mul_of_pos_left _ q.den_pos)).trans (scalarBits_bound q)
  rat_den_le' (q : ℚ) : q.den ≤ 2 ^ scalarBits q :=
    (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)).trans (scalarBits_bound q)

lemma cceil_cost_le {x : ℚ} {G : ℕ} (hx : Fits x G) : (cceil x).cost ≤ (8 * G + 13) ^ 2 := by
  have h := opCost_le' (fitsInt hx.reduced.1) (Fits.nat hx.reduced.2) (G := G) le_rfl le_rfl
  refine (Nat.mul_le_mul_left 4 h).trans ?_
  rw [show 4 * (4 * G + 5)^2 = (2 * (4 * G + 5))^2 by ring]
  exact Nat.pow_le_pow_left (by omega) 2

lemma cfloor_cost_le {x : ℚ} {G : ℕ} (hx : Fits x G) : (cfloor x).cost ≤ (8 * G + 13) ^ 2 := by
  have h := opCost_numden_le x
  have hb := hx.bits
  exact h.trans (Nat.pow_le_pow_left (by omega) 2)

/-! ### Binary logarithm by repeated halving -/

/-- Stop before dividing a one-bit input. Each recursive level pays for
    the comparison, the halving and the increment of the returned logarithm. -/
def clog2 : ℕ → ℕ → Counted ℕ
  | 0, _ => pure 0
  | f+1, n => do
      tick (opCost n 1)
      if n ≤ 1 then pure 0 else do
        let h ← ndivc n 2
        let r ← clog2 f h
        naddc r 1

lemma clog2_val (f n : ℕ) (hn : n ≤ f) : (clog2 f n).val = Nat.log 2 n := by
  induction f generalizing n with
  | zero => simp [show n = 0 by omega, clog2]
  | succ f ih =>
    by_cases h : n ≤ 1
    · simp [clog2, h, Nat.log_of_lt (show n < 2 by omega)]
    · simp only [clog2, bind_val, h, ite_false, ndivc_val, naddc_val]
      rw [ih (n / 2) (by omega), Nat.log_of_one_lt_of_le (by decide) (show 2 ≤ n by omega)]

private lemma clog2_le_input (f n : ℕ) : (clog2 f n).val ≤ n := by
  induction f generalizing n with
  | zero => simp [clog2]
  | succ f ih =>
    by_cases h : n ≤ 1
    · simp [clog2, h]
    · simp only [clog2, bind_val, h, ite_false, ndivc_val, naddc_val]
      have := ih (n / 2)
      omega

lemma clog2_cost (f n : ℕ) {G : ℕ} (hn : n ≤ 2^G) :
    (clog2 f n).cost ≤ (Nat.log 2 n + 1) * (3 * opB G) := by
  induction f generalizing n with
  | zero => simp [clog2]
  | succ f ih =>
    have c1 : opCost n 1 ≤ opB G := opCost_fits (Fits.nat hn) (Fits.one.mono (Nat.zero_le _))
    by_cases h : n ≤ 1
    · simp only [clog2, bind_cost, tick_cost, h, ite_true, pure_cost, Nat.add_zero]
      exact c1.trans (by nlinarith)
    · have hn2 : 2 ≤ n := by omega
      have c2 := opCost_nat hn (hn2.trans hn)
      have half := (Nat.div_le_self n 2).trans hn
      have c3 := ih (n / 2) half
      have c4 := opCost_nat ((clog2_le_input f (n / 2)).trans half) (Nat.one_le_two_pow (n := G))
      simp only [clog2, bind_cost, tick_cost, h, ite_false, ndivc_cost, ndivc_val, naddc_cost]
      rw [Nat.log_of_one_lt_of_le (by decide) hn2]
      push_cast at c2 c4 ⊢
      nlinarith

/-! ### Counted maps and folds over lists -/

variable {α β : Type}

/-- Map with one charged cell per element. -/
def cmapM (f : α → Counted β) : List α → Counted (List β)
  | [] => pure []
  | x :: xs => do
    let u ← f x
    let r ← cmapM f xs
    tick 1
    pure (u :: r)

@[simp] lemma cmapM_val (f : α → Counted β) (l : List α) :
    (cmapM f l).val = l.map fun x => (f x).val := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp [cmapM, ih]

lemma cmapM_cost (f : α → Counted β) (l : List α) {c : ℕ} (h : ∀ x ∈ l, (f x).cost ≤ c) :
    (cmapM f l).cost ≤ l.length * (c + 1) := by
  induction l with
  | nil => simp [cmapM]
  | cons x xs ih =>
    have h1 := h x (by simp)
    have h2 := ih fun y hy => h y (List.mem_cons_of_mem _ hy)
    simp only [cmapM, bind_cost, tick_cost, pure_cost, List.length_cons]
    rw [Nat.succ_mul]; omega

/-- Flat map; every produced cell is charged once for the concatenation. -/
def cflatMapM (f : α → Counted (List β)) : List α → Counted (List β)
  | [] => pure []
  | x :: xs => do
    let u ← f x
    let r ← cflatMapM f xs
    tick u.length
    pure (u ++ r)

@[simp] lemma cflatMapM_val (f : α → Counted (List β)) (l : List α) :
    (cflatMapM f l).val = l.flatMap fun x => (f x).val := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp [cflatMapM, ih]

lemma cflatMapM_cost (f : α → Counted (List β)) (l : List α) {c : ℕ}
    (h : ∀ x ∈ l, (f x).cost + (f x).val.length ≤ c) : (cflatMapM f l).cost ≤ l.length * c := by
  induction l with
  | nil => simp [cflatMapM]
  | cons x xs ih =>
    have h1 := h x (by simp)
    have h2 := ih fun y hy => h y (List.mem_cons_of_mem _ hy)
    simp only [cflatMapM, bind_cost, tick_cost, pure_cost, List.length_cons]
    rw [Nat.succ_mul]; omega

/-- Product of counted natural numbers (right fold), each product charged. -/
def cprodM (f : α → Counted ℕ) : List α → Counted ℕ
  | [] => pure 1
  | x :: xs => do
    let v ← f x
    let r ← cprodM f xs
    nmulc v r

@[simp] lemma cprodM_val (f : α → Counted ℕ) (l : List α) :
    (cprodM f l).val = (l.map fun x => (f x).val).prod := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp [cprodM, ih]

lemma cprodM_cost (f : α → Counted ℕ) (l : List α) {c G : ℕ} (h : ∀ x ∈ l, (f x).cost ≤ c)
    (hp : ∀ x ∈ l, 1 ≤ (f x).val) (hv : ∀ x ∈ l, (f x).val ≤ 2^G)
    (ht : (l.map fun x => (f x).val).prod ≤ 2^G) : (cprodM f l).cost ≤ l.length * (c + opB G) := by
  induction l with
  | nil => simp [cprodM]
  | cons x xs ih =>
    have h1 := h x (by simp)
    have hx1 := hp x (by simp)
    have hsub : (xs.map fun x => (f x).val).prod ≤ ((x :: xs).map fun x => (f x).val).prod := by
      simp only [List.map_cons, List.prod_cons]; exact Nat.le_mul_of_pos_left _ hx1
    have h2 := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
      (fun y hy => hp y (List.mem_cons_of_mem _ hy)) (fun y hy => hv y (List.mem_cons_of_mem _ hy))
      (hsub.trans ht)
    have h3 : opCost ((f x).val : ℚ) ((cprodM f xs).val : ℚ) ≤ opB G :=
      opCost_nat (hv x (by simp)) (by rw [cprodM_val]; exact hsub.trans ht)
    simp only [cprodM, bind_cost, nmulc_cost, List.length_cons]
    rw [Nat.succ_mul]; omega

/-- Sum of counted natural numbers (right fold), each addition charged. -/
def csumN (f : α → Counted ℕ) : List α → Counted ℕ
  | [] => pure 0
  | x :: xs => do
    let v ← f x
    let r ← csumN f xs
    naddc v r

@[simp] lemma csumN_val (f : α → Counted ℕ) (l : List α) :
    (csumN f l).val = (l.map fun x => (f x).val).sum := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp [csumN, ih]

lemma csumN_cost (f : α → Counted ℕ) (l : List α) {c G : ℕ} (h : ∀ x ∈ l, (f x).cost ≤ c)
    (ht : (l.map fun x => (f x).val).sum ≤ 2^G) : (csumN f l).cost ≤ l.length * (c + opB G) := by
  induction l with
  | nil => simp [csumN]
  | cons x xs ih =>
    have h1 := h x (by simp)
    have hs : (f x).val + (xs.map fun x => (f x).val).sum ≤ 2^G := by
      simpa using ht
    have h2 := ih (fun y hy => h y (List.mem_cons_of_mem _ hy)) (by omega)
    have h3 : opCost ((f x).val : ℚ) ((csumN f xs).val : ℚ) ≤ opB G :=
      opCost_nat (by omega) (by rw [csumN_val]; omega)
    simp only [csumN, bind_cost, naddc_cost, List.length_cons]
    rw [Nat.succ_mul]; omega

/-- Maximum of counted natural numbers (right fold from `0`), each comparison charged. -/
def cmaxM (f : α → Counted ℕ) : List α → Counted ℕ
  | [] => pure 0
  | x :: xs => do
    let v ← f x
    let r ← cmaxM f xs
    nmaxc v r

@[simp] lemma cmaxM_val (f : α → Counted ℕ) (l : List α) :
    (cmaxM f l).val = (l.map fun x => (f x).val).foldr max 0 := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp [cmaxM, ih]

lemma foldr_max_le {l : List ℕ} {B : ℕ} (h : ∀ x ∈ l, x ≤ B) : l.foldr max 0 ≤ B := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldr_cons]
    exact max_le (h x (by simp)) (ih fun y hy => h y (List.mem_cons_of_mem _ hy))

lemma cmaxM_cost (f : α → Counted ℕ) (l : List α) {c G : ℕ} (h : ∀ x ∈ l, (f x).cost ≤ c)
    (hv : ∀ x ∈ l, (f x).val ≤ 2^G) : (cmaxM f l).cost ≤ l.length * (c + opB G) := by
  induction l with
  | nil => simp [cmaxM]
  | cons x xs ih =>
    have h1 := h x (by simp)
    have h2 := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
      (fun y hy => hv y (List.mem_cons_of_mem _ hy))
    have h3 : opCost ((f x).val : ℚ) ((cmaxM f xs).val : ℚ) ≤ opB G := by
      refine opCost_nat (hv x (by simp)) ?_
      rw [cmaxM_val]
      refine foldr_max_le fun y hy => ?_
      obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hy
      exact hv z (List.mem_cons_of_mem _ hz)
    simp only [cmaxM, bind_cost, nmaxc_cost, List.length_cons]
    rw [Nat.succ_mul]; omega

lemma foldr_max_eq_sup {T : Type} [DecidableEq T] (g : T → ℕ) (l : List T) :
    (l.map g).foldr max 0 = l.toFinset.sup g := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, List.foldr_cons, ih, List.toFinset_cons, Finset.sup_insert]

/-! ### Deduplication -/

/-- Membership test, one counted comparison per listed element. -/
def cmem (ceq : α → α → Counted Bool) (x : α) : List α → Counted Bool
  | [] => pure false
  | y :: ys => do
    tick 1
    let t ← ceq x y
    let r ← cmem ceq x ys
    pure (t || r)

lemma cmem_val [DecidableEq α] (ceq : α → α → Counted Bool)
    (hc : ∀ x y, (ceq x y).val = decide (x = y)) (x : α) (l : List α) :
    (cmem ceq x l).val = decide (x ∈ l) := by
  induction l with
  | nil => simp [cmem]
  | cons y ys ih => simp [cmem, ih, hc]

lemma cmem_cost (ceq : α → α → Counted Bool) (x : α) (l : List α) {c : ℕ}
    (h : ∀ y ∈ l, (ceq x y).cost ≤ c) : (cmem ceq x l).cost ≤ l.length * (c + 1) := by
  induction l with
  | nil => simp [cmem]
  | cons y ys ih =>
    have h1 := h y (by simp)
    have h2 := ih fun z hz => h z (List.mem_cons_of_mem _ hz)
    simp only [cmem, bind_cost, tick_cost, pure_cost, List.length_cons]
    rw [Nat.succ_mul]; omega

/-- Instrumented `List.dedup` (keeps the last occurrence, as `List.dedup` does). -/
def cdedup (ceq : α → α → Counted Bool) : List α → Counted (List α)
  | [] => pure []
  | x :: xs => do
    let r ← cdedup ceq xs
    let m ← cmem ceq x r
    tick 2
    pure (if m then r else x :: r)

lemma cdedup_val [DecidableEq α] (ceq : α → α → Counted Bool)
    (hc : ∀ x y, (ceq x y).val = decide (x = y)) (l : List α) :
    (cdedup ceq l).val = l.dedup := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [cdedup, bind_val, pure_val, cmem_val ceq hc, ih]
    by_cases h : x ∈ xs.dedup
    · rw [List.dedup_cons_of_mem (List.mem_dedup.mp h)]; simp [h]
    · rw [List.dedup_cons_of_notMem (fun e => h (List.mem_dedup.mpr e))]; simp [h]

lemma cdedup_sub [DecidableEq α] (ceq : α → α → Counted Bool)
    (hc : ∀ x y, (ceq x y).val = decide (x = y)) (l : List α) :
    ∀ y ∈ (cdedup ceq l).val, y ∈ l := by
  rw [cdedup_val ceq hc]; exact fun y hy => List.mem_dedup.mp hy

lemma cdedup_cost [DecidableEq α] (ceq : α → α → Counted Bool)
    (hc : ∀ x y, (ceq x y).val = decide (x = y)) (l : List α) {c : ℕ}
    (h : ∀ x ∈ l, ∀ y ∈ l, (ceq x y).cost ≤ c) :
    (cdedup ceq l).cost ≤ l.length * (l.length * (c + 1) + 2) := by
  induction l with
  | nil => simp [cdedup]
  | cons x xs ih =>
    have h2 := ih fun y hy z hz => h y (List.mem_cons_of_mem _ hy) z (List.mem_cons_of_mem _ hz)
    have hl : (cdedup ceq xs).val.length ≤ xs.length := by
      rw [cdedup_val ceq hc]; exact (List.dedup_sublist xs).length_le
    have h3 := cmem_cost ceq x (cdedup ceq xs).val (c := c) fun y hy =>
      h x (by simp) y (List.mem_cons_of_mem _ (cdedup_sub ceq hc xs y hy))
    have h4 : (cdedup ceq xs).val.length * (c + 1) ≤ (xs.length + 1) * (c + 1) := Nat.mul_le_mul_right _ (by omega)
    have h5 : xs.length * (xs.length * (c + 1) + 2) ≤ xs.length * ((xs.length + 1) * (c + 1) + 2) := by
      gcongr; omega
    simp only [cdedup, bind_cost, tick_cost, pure_cost, List.length_cons]
    rw [Nat.succ_mul]; omega

/-! ### Powers of two -/

/-- The list `[x, 2x, 4x, ..., 2^(n-1) x]` by repeated doubling. -/
def cpowAux : ℕ → ℕ → Counted (List ℕ)
  | 0, _ => pure []
  | n+1, x => do
    let y ← nmulc 2 x
    let r ← cpowAux n y
    tick 1
    pure (x :: r)

lemma cpowAux_val (n x : ℕ) : (cpowAux n x).val = (List.range n).map (fun k => x * 2 ^ k) := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    simp only [cpowAux, bind_val, pure_val, nmulc_val, ih, List.range_succ_eq_map, List.map_cons,
      List.map_map]
    congr 1
    · simp
    · refine List.map_congr_left fun k _ => ?_
      simp [pow_succ]; ring

lemma cpowAux_cost (n x : ℕ) {G : ℕ} (hx : x * 2^n ≤ 2^G) (h1 : 1 ≤ G) :
    (cpowAux n x).cost ≤ n * (opB G + 1) := by
  induction n generalizing x with
  | zero => simp [cpowAux]
  | succ n ih =>
    have h2 : (2:ℕ) ≤ 2^G := by calc (2:ℕ) = 2^1 := rfl
      _ ≤ 2^G := pow_le_pow_of h1
    have hx' : x ≤ 2^G := le_trans (Nat.le_mul_of_pos_right _ (by positivity)) hx
    have c1 : opCost ((2:ℕ) : ℚ) (x : ℚ) ≤ opB G := opCost_nat h2 hx'
    have c2 := ih (2 * x) (by rw [pow_succ] at hx; linarith)
    simp only [cpowAux, bind_cost, tick_cost, pure_cost, nmulc_cost]
    have e : (nmulc 2 x).val = 2 * x := rfl
    rw [e]
    simp only [Nat.cast_ofNat] at c1 ⊢
    rw [Nat.succ_mul n]; omega

def cpowList (n : ℕ) : Counted (List ℕ) := cpowAux n 1

lemma cpowList_val (n : ℕ) : (cpowList n).val = (List.range n).map (2 ^ ·) := by
  simp [cpowList, cpowAux_val]

lemma cpowList_cost (n : ℕ) : (cpowList n).cost ≤ n * (opB (n+1) + 1) :=
  cpowAux_cost n 1 (by simpa using pow_le_pow_of (Nat.le_succ n)) (by omega)

/-! ### Orders -/

namespace ProductPanel

lemma Order.prod_eq {T M : Type} [Fintype T] [CommMonoid M] (o : Order T) (F : T → M) :
    (o.items.map F).prod = ∏ t, F t := by
  classical
  rw [← List.prod_toFinset _ o.unique]
  congr 1
  ext t; simp [o.all t]

lemma Order.sum_eq' {T M : Type} [Fintype T] [AddCommMonoid M] (o : Order T) (F : T → M) :
    (o.items.map F).sum = ∑ t, F t := by
  classical
  rw [← List.sum_toFinset _ o.unique]
  congr 1
  ext t; simp [o.all t]

lemma Order.toFinset_eq {T : Type} [Fintype T] [DecidableEq T] (o : Order T) :
    o.items.toFinset = univ := by
  ext t; simp [o.all t]

end ProductPanel

end ThresholdCounting
