import Mathlib
import BlockFn

/-!
# A depth-four upper bound for the block function

This file defines strictly layered depth-four circuits of nonzero `MOD_m` gates, with wires
counted with multiplicity and constant pins included, and builds an explicit depth-four nonzero
`MOD_6` circuit for the two-party block function.

* `upper_exact`: for all `g` and `b`, the block function with `h = 2`, `k = 4 g` blocks and block
  length `b` has such a circuit with at most `79 k b + 24 k + 63 (g + 1) 3 ^ g + 9` wires.
* `upper_bound`: for all large `N`, the function `blockFnN 2 N` on `N` variables has such a
  circuit with at most `27 N` wires.

The construction.  Write `e i` for the mismatch bit of block `i` (the parity of the row `x i`
differs from the parity of the coordinatewise conjunction of the two parties' rows).

* Layer 1 relays the switch, computes each row parity (three wires from each row variable), and
  for every place computes `u`, `v` and `u ∨ v`.  Since `u ⊕ v ⊕ (u ∨ v) = u ∧ v`, the parity of
  the `1 + 3 b` gates belonging to block `i` is `e i`.
* Layer 2 relays the switch, and for every group of four blocks and every subset `T` of the
  group has a gate with three wires from each layer-one gate of each block in `T`; it computes the
  parity of `e` over `T`.  In a group the number of firing gates is `8` if some `e` is one and `0`
  otherwise.
* Layer 3 relays the switch and has one gate for each vector `λ` over `ZMod 3` indexed by the
  groups, nonzero and with first nonzero coordinate one.  The gate takes `4` or `2` wires from
  every layer-two gate of a group according to whether `λ` is `1` or `2` there, so it fires iff
  `λ · z ≠ 0` in `ZMod 3`, where `z` is the indicator of the groups containing a mismatch.
* The number of firing layer-three gates is odd iff `z ≠ 0`.  The output gate takes three wires
  from each of them, three from the relay and three constant pins.
-/

namespace DepthThree

open Finset

/-! ## The strictly layered depth-four model -/

/-- A layer of nonzero `MOD_m` gates.  Gate `g` receives `mult g a` parallel wires from source
`a` and `pins g` wires from the constant one; it outputs one iff the number of wires carrying a
one is not divisible by `m`. -/
structure ModLayer (m : ℕ) (α β : Type) [Fintype α] [Fintype β] where
  mult : β → α → ℕ
  pins : β → ℕ

/-- The values computed by a layer on the source values `v`. -/
def ModLayer.eval {m : ℕ} {α β : Type} [Fintype α] [Fintype β] (L : ModLayer m α β)
    (v : α → Bool) (g : β) : Bool :=
  decide (((∑ a, if v a = true then L.mult g a else 0) + L.pins g) % m ≠ 0)

/-- Number of wires of a layer, with multiplicity, constant pins included. -/
def ModLayer.wires {m : ℕ} {α β : Type} [Fintype α] [Fintype β] (L : ModLayer m α β) : ℕ :=
  ∑ g, ((∑ a, L.mult g a) + L.pins g)

/-- A strictly layered circuit of four layers of nonzero `MOD_m` gates on inputs indexed by `ι`;
the fourth layer is the single output gate. -/
structure Circuit4 (m : ℕ) (ι : Type) [Fintype ι] where
  β₁ : Type
  β₂ : Type
  β₃ : Type
  [f₁ : Fintype β₁]
  [f₂ : Fintype β₂]
  [f₃ : Fintype β₃]
  L₁ : ModLayer m ι β₁
  L₂ : ModLayer m β₁ β₂
  L₃ : ModLayer m β₂ β₃
  L₄ : ModLayer m β₃ Unit

attribute [instance] Circuit4.f₁ Circuit4.f₂ Circuit4.f₃

/-- The output of the circuit on the input `y`. -/
def Circuit4.out {m : ℕ} {ι : Type} [Fintype ι] (C : Circuit4 m ι) (y : ι → Bool) : Bool :=
  C.L₄.eval (C.L₃.eval (C.L₂.eval (C.L₁.eval y))) ()

/-- Total number of wires, with multiplicity, constant pins included. -/
def Circuit4.wires {m : ℕ} {ι : Type} [Fintype ι] (C : Circuit4 m ι) : ℕ :=
  C.L₁.wires + C.L₂.wires + C.L₃.wires + C.L₄.wires

namespace Upper

/-! ## Generalities -/

theorem eval_eq {m : ℕ} {α β : Type} [Fintype α] [Fintype β] (L : ModLayer m α β)
    (v : α → Bool) (g : β) (S : ℕ)
    (h : (∑ a, if v a = true then L.mult g a else 0) = S) :
    L.eval v g = decide ((S + L.pins g) % m ≠ 0) := by
  rw [ModLayer.eval, h]

/-- Fan-in of a gate, with multiplicity, constant pins included. -/
def fanin {m : ℕ} {α β : Type} [Fintype α] [Fintype β] (L : ModLayer m α β) (g : β) : ℕ :=
  (∑ a, L.mult g a) + L.pins g

theorem wires_eq {m : ℕ} {α β : Type} [Fintype α] [Fintype β] (L : ModLayer m α β) :
    L.wires = ∑ g, fanin L g := rfl

theorem three_mul_mod_six (c : ℕ) : (3 * c) % 6 ≠ 0 ↔ Odd c := by
  rw [Nat.odd_iff]; omega

theorem sum_ite_const {α : Type} [Fintype α] (p : α → Bool) (c : ℕ) :
    (∑ a, if p a = true then c else 0) = c * (univ.filter (fun a => p a = true)).card := by
  rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_comm]

theorem sum_unit (f : Unit → ℕ) : ∑ x : Unit, f x = f () := Fintype.sum_unique f

theorem sum_row {κ β : Type} [Fintype κ] [Fintype β] [DecidableEq κ] (I : κ)
    (p : κ × β → Bool) (c : ℕ) :
    (∑ x : κ × β, if p x = true then (if x.1 = I then c else 0) else 0) =
      c * (univ.filter (fun j : β => p (I, j) = true)).card := by
  rw [Fintype.sum_prod_type, Fintype.sum_eq_single I]
  · rw [← sum_ite_const]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp
  · intro i hi
    simp [hi]

theorem sum_pair {κ : Type} [Fintype κ] [DecidableEq κ] (P : κ) (p : Fin 2 × κ → Bool)
    (f : Fin 2 → ℕ) :
    (∑ x : Fin 2 × κ, if p x = true then (if x.2 = P then f x.1 else 0) else 0) =
      (if p (0, P) = true then f 0 else 0) + (if p (1, P) = true then f 1 else 0) := by
  rw [Fintype.sum_prod_type, Fin.sum_univ_two]
  congr 1
  · rw [Fintype.sum_eq_single P]
    · simp
    · intro a ha
      simp [ha]
  · rw [Fintype.sum_eq_single P]
    · simp
    · intro a ha
      simp [ha]

theorem sum_fst_eq {κ β : Type} [Fintype κ] [Fintype β] [DecidableEq κ] (I : κ) (c : ℕ) :
    (∑ x : κ × β, if x.1 = I then c else 0) = Fintype.card β * c := by
  rw [Fintype.sum_prod_type, Fintype.sum_eq_single I]
  · simp
  · intro i hi
    simp [hi]

theorem sum_snd_eq {κ : Type} [Fintype κ] [DecidableEq κ] (P : κ) (f : Fin 2 → ℕ) :
    (∑ x : Fin 2 × κ, if x.2 = P then f x.1 else 0) = f 0 + f 1 := by
  rw [Fintype.sum_prod_type, Fin.sum_univ_two]
  simp

/-! ## Layer 1 -/

/-- The layer-one gates of one block: the row parity, and three gates for each place. -/
abbrev G1 (b : ℕ) : Type := Unit ⊕ (Fin b × Fin 3)

/-- Layer-one gates: the relay of the switch, and the gates of block `(blk, c)`. -/
abbrev B1 (g b : ℕ) : Type := Unit ⊕ (Fin g × Fin 4 × G1 b)

/-- The wires of the three gates of a place: gate `0` reads party `0`, gate `1` reads party `1`,
gate `2` reads both. -/
def pairCoef (t : Fin 3) (l : Fin 2) : ℕ :=
  if t = 2 then 1 else if t.val = l.val then 1 else 0

/-- The value of the three gates of a place: `u`, `v` and `u ∨ v`. -/
def pairVal (t : Fin 3) (u v : Bool) : Bool :=
  if t = 0 then u else if t = 1 then v else (u || v)

def mult1 (g b : ℕ) : B1 g b → BVar 2 (g * 4) b → ℕ
  | Sum.inl _, Sum.inl _ => 1
  | Sum.inl _, Sum.inr _ => 0
  | Sum.inr (_, _, Sum.inl _), Sum.inl _ => 0
  | Sum.inr (blk, c, Sum.inl _), Sum.inr (Sum.inl x) =>
      if x.1 = finProdFinEquiv (blk, c) then 3 else 0
  | Sum.inr (_, _, Sum.inl _), Sum.inr (Sum.inr _) => 0
  | Sum.inr (_, _, Sum.inr _), Sum.inl _ => 0
  | Sum.inr (_, _, Sum.inr _), Sum.inr (Sum.inl _) => 0
  | Sum.inr (blk, c, Sum.inr (j, t)), Sum.inr (Sum.inr x) =>
      if x.2 = (finProdFinEquiv (blk, c), j) then pairCoef t x.1 else 0

def L1 (g b : ℕ) : ModLayer 6 (BVar 2 (g * 4) b) (B1 g b) := ⟨mult1 g b, fun _ => 0⟩

/-- The values of the layer-one gates. -/
def val1 {g b : ℕ} (y : BVar 2 (g * 4) b → Bool) : B1 g b → Bool
  | Sum.inl _ => y (Sum.inl ())
  | Sum.inr (blk, c, Sum.inl _) =>
      parity (fun j : Fin b => y (Sum.inr (Sum.inl (finProdFinEquiv (blk, c), j))))
  | Sum.inr (blk, c, Sum.inr (j, t)) =>
      pairVal t (y (Sum.inr (Sum.inr (0, finProdFinEquiv (blk, c), j))))
        (y (Sum.inr (Sum.inr (1, finProdFinEquiv (blk, c), j))))

theorem pair_gate : ∀ (t : Fin 3) (u v : Bool),
    decide (((if u = true then pairCoef t 0 else 0) + (if v = true then pairCoef t 1 else 0)) % 6
      ≠ 0) = pairVal t u v := by decide

theorem eval1 (g b : ℕ) (y : BVar 2 (g * 4) b → Bool) : (L1 g b).eval y = val1 y := by
  funext γ
  rcases γ with u | ⟨blk, c, u | ⟨j, t⟩⟩
  · rw [eval_eq _ _ _ (if y (Sum.inl ()) = true then 1 else 0)]
    · cases h : y (Sum.inl ()) <;> simp [L1, val1, h]
    · simp only [L1, mult1, Fintype.sum_sum_type, sum_unit, ite_self, Finset.sum_const_zero,
        add_zero]
  · rw [eval_eq _ _ _ (3 * (univ.filter (fun j : Fin b =>
      y (Sum.inr (Sum.inl (finProdFinEquiv (blk, c), j))) = true)).card)]
    · simp only [L1, val1, add_zero]
      exact decide_eq_decide.mpr (three_mul_mod_six _)
    · simp only [L1, Fintype.sum_sum_type, mult1]
      rw [sum_row]
      simp
  · rw [eval_eq _ _ _
      ((if y (Sum.inr (Sum.inr (0, finProdFinEquiv (blk, c), j))) = true then pairCoef t 0 else 0) +
        (if y (Sum.inr (Sum.inr (1, finProdFinEquiv (blk, c), j))) = true then pairCoef t 1
          else 0))]
    · simp only [L1, val1, add_zero]
      exact pair_gate _ _ _
    · simp only [L1, Fintype.sum_sum_type, mult1]
      rw [sum_pair]
      simp

theorem fan1_relay (g b : ℕ) (u : Unit) : fanin (L1 g b) (Sum.inl u) = 1 := by
  simp [fanin, L1, mult1, Fintype.sum_sum_type]

theorem fan1_row (g b : ℕ) (blk : Fin g) (c : Fin 4) (u : Unit) :
    fanin (L1 g b) (Sum.inr (blk, c, Sum.inl u)) = 3 * b := by
  simp only [fanin, L1, Fintype.sum_sum_type, mult1]
  rw [sum_fst_eq]
  simp [mul_comm]

theorem fan1_pair (g b : ℕ) (blk : Fin g) (c : Fin 4) (j : Fin b) (t : Fin 3) :
    fanin (L1 g b) (Sum.inr (blk, c, Sum.inr (j, t))) = pairCoef t 0 + pairCoef t 1 := by
  simp only [fanin, L1, Fintype.sum_sum_type, mult1]
  rw [sum_snd_eq]
  simp

theorem pairCoef_sum : ∑ t : Fin 3, (pairCoef t 0 + pairCoef t 1) = 4 := by decide

theorem wires1 (g b : ℕ) : (L1 g b).wires = 7 * (g * 4) * b + 1 := by
  rw [wires_eq]
  simp only [Fintype.sum_sum_type, Fintype.sum_prod_type, fan1_relay, fan1_row, fan1_pair,
    pairCoef_sum]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, Fintype.card_unit,
    smul_eq_mul]
  ring

/-! ## The mismatch bits -/

/-- Number of firing layer-one gates of block `(blk, c)`. -/
def nfire {g b : ℕ} (y : BVar 2 (g * 4) b → Bool) (blk : Fin g) (c : Fin 4) : ℕ :=
  (univ.filter (fun γ : G1 b => val1 y (Sum.inr (blk, c, γ)) = true)).card

/-- The mismatch bit of block `(blk, c)`. -/
def ebit {g b : ℕ} (y : BVar 2 (g * 4) b → Bool) (blk : Fin g) (c : Fin 4) : Bool :=
  xor (parity (fun j : Fin b => y (Sum.inr (Sum.inl (finProdFinEquiv (blk, c), j)))))
    (parity (fun j : Fin b => y (Sum.inr (Sum.inr (0, finProdFinEquiv (blk, c), j))) &&
      y (Sum.inr (Sum.inr (1, finProdFinEquiv (blk, c), j)))))

theorem pairVal_sum : ∀ u v : Bool, (∑ t : Fin 3, if pairVal t u v = true then 1 else 0) =
    (if (u && v) = true then 1 else 0) + 2 * (if (u || v) = true then 1 else 0) := by decide

theorem parity_arith (rp : Bool) (A B : ℕ) :
    ((if rp = true then 1 else 0) + (A + 2 * B)) % 2 =
      if xor rp (decide (Odd A)) = true then 1 else 0 := by
  rcases Nat.mod_two_eq_zero_or_one A with h | h
  · have hd : decide (Odd A) = false := decide_eq_false (by rw [Nat.odd_iff]; omega)
    rw [hd]
    cases rp
    · show (0 + (A + 2 * B)) % 2 = 0
      omega
    · show (1 + (A + 2 * B)) % 2 = 1
      omega
  · have hd : decide (Odd A) = true := decide_eq_true (by rw [Nat.odd_iff]; omega)
    rw [hd]
    cases rp
    · show (0 + (A + 2 * B)) % 2 = 1
      omega
    · show (1 + (A + 2 * B)) % 2 = 0
      omega

theorem nfire_mod {g b : ℕ} (y : BVar 2 (g * 4) b → Bool) (blk : Fin g) (c : Fin 4) :
    nfire y blk c % 2 = if ebit y blk c = true then 1 else 0 := by
  have h : nfire y blk c =
      (if parity (fun j : Fin b => y (Sum.inr (Sum.inl (finProdFinEquiv (blk, c), j)))) = true
        then 1 else 0) +
      ((univ.filter (fun j : Fin b => (y (Sum.inr (Sum.inr (0, finProdFinEquiv (blk, c), j))) &&
        y (Sum.inr (Sum.inr (1, finProdFinEquiv (blk, c), j)))) = true)).card +
       2 * (univ.filter (fun j : Fin b => (y (Sum.inr (Sum.inr (0, finProdFinEquiv (blk, c), j))) ||
        y (Sum.inr (Sum.inr (1, finProdFinEquiv (blk, c), j)))) = true)).card) := by
    have hn : nfire y blk c =
        ∑ γ : G1 b, if val1 y (Sum.inr (blk, c, γ)) = true then 1 else 0 := by
      rw [sum_ite_const, one_mul]
      rfl
    have hin : ∀ j : Fin b,
        (∑ t : Fin 3, if val1 y (Sum.inr (blk, c, Sum.inr (j, t))) = true then 1 else 0) =
          (if (y (Sum.inr (Sum.inr (0, finProdFinEquiv (blk, c), j))) &&
            y (Sum.inr (Sum.inr (1, finProdFinEquiv (blk, c), j)))) = true then 1 else 0) +
          2 * (if (y (Sum.inr (Sum.inr (0, finProdFinEquiv (blk, c), j))) ||
            y (Sum.inr (Sum.inr (1, finProdFinEquiv (blk, c), j)))) = true then 1 else 0) :=
      fun j => pairVal_sum _ _
    rw [hn, Fintype.sum_sum_type, Fintype.sum_prod_type, sum_unit,
      Finset.sum_congr rfl (fun j _ => hin j), Finset.sum_add_distrib, ← Finset.mul_sum,
      sum_ite_const, sum_ite_const, one_mul, one_mul]
    rfl
  rw [h]
  exact parity_arith _ _ _

/-! ## Layer 2 -/

/-- Subsets of a group of four blocks. -/
abbrev T4 : Type := Bool × Bool × Bool × Bool

/-- Membership in a subset of a group. -/
def tb (T : T4) (c : Fin 4) : Bool := ![T.1, T.2.1, T.2.2.1, T.2.2.2] c

/-- Layer-two gates: the relay, and one gate for each group and each subset of it. -/
abbrev B2 (g : ℕ) : Type := Unit ⊕ (Fin g × T4)

def mult2 (g b : ℕ) : B2 g → B1 g b → ℕ
  | Sum.inl _, Sum.inl _ => 1
  | Sum.inl _, Sum.inr _ => 0
  | Sum.inr _, Sum.inl _ => 0
  | Sum.inr (blk, T), Sum.inr x => if x.1 = blk then (if tb T x.2.1 = true then 3 else 0) else 0

def L2 (g b : ℕ) : ModLayer 6 (B1 g b) (B2 g) := ⟨mult2 g b, fun _ => 0⟩

/-- The values of the layer-two gates. -/
def val2 {g b : ℕ} (y : BVar 2 (g * 4) b → Bool) : B2 g → Bool
  | Sum.inl _ => y (Sum.inl ())
  | Sum.inr (blk, T) => decide (Odd (∑ c : Fin 4, if tb T c = true then nfire y blk c else 0))

theorem sum2 {g b : ℕ} (y : BVar 2 (g * 4) b → Bool) (blk : Fin g) (T : T4) :
    (∑ a, if val1 y a = true then (L2 g b).mult (Sum.inr (blk, T)) a else 0) =
      3 * ∑ c : Fin 4, if tb T c = true then nfire y blk c else 0 := by
  simp only [L2]
  rw [Fintype.sum_sum_type]
  simp only [mult2]
  have h0 : (∑ x : Unit, if val1 y (Sum.inl x) = true then 0 else 0) = 0 := by simp
  rw [h0, zero_add, Fintype.sum_prod_type, Fintype.sum_eq_single blk]
  · rw [Fintype.sum_prod_type, Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    by_cases hT : tb T c = true
    · rw [ite_eq_left hT, nfire, ← sum_ite_const]
      refine Finset.sum_congr rfl fun γ _ => ?_
      simp [hT]
    · rw [ite_eq_right hT]
      simp [hT]
  · intro i hi
    simp [hi]

theorem eval2 (g b : ℕ) (y : BVar 2 (g * 4) b → Bool) : (L2 g b).eval (val1 y) = val2 y := by
  funext γ
  rcases γ with u | ⟨blk, T⟩
  · rw [eval_eq _ _ _ (if y (Sum.inl ()) = true then 1 else 0)]
    · cases h : y (Sum.inl ()) <;> simp [L2, val2, h]
    · simp only [L2, mult2, Fintype.sum_sum_type, sum_unit, ite_self, Finset.sum_const_zero,
        add_zero]
      rfl
  · rw [eval_eq _ _ _ _ (sum2 y blk T)]
    simp only [L2, val2, add_zero]
    exact decide_eq_decide.mpr (three_mul_mod_six _)

theorem fan2_relay (g b : ℕ) (u : Unit) : fanin (L2 g b) (Sum.inl u) = 1 := by
  simp [fanin, L2, mult2, Fintype.sum_sum_type]

theorem tb_sum : ∑ T : T4, ∑ c : Fin 4, (if tb T c = true then 3 else 0) = 96 := by decide

theorem fan2_gate (g b : ℕ) (blk : Fin g) (T : T4) :
    fanin (L2 g b) (Sum.inr (blk, T)) =
      (1 + b * 3) * ∑ c : Fin 4, (if tb T c = true then 3 else 0) := by
  simp only [fanin, L2, add_zero]
  rw [Fintype.sum_sum_type]
  simp only [mult2, Finset.sum_const_zero, zero_add]
  rw [Fintype.sum_prod_type, Fintype.sum_eq_single blk]
  · rw [Fintype.sum_prod_type, Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    by_cases hT : tb T c = true
    · simp [hT]
    · simp [hT]
  · intro i hi
    simp [hi]

theorem wires2 (g b : ℕ) : (L2 g b).wires = 24 * (g * 4) * (1 + 3 * b) + 1 := by
  rw [wires_eq, Fintype.sum_sum_type, Fintype.sum_prod_type]
  simp only [fan2_relay, fan2_gate, ← Finset.mul_sum, tb_sum, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, Fintype.card_unit, smul_eq_mul]
  ring

/-- Whether group `blk` contains a mismatch. -/
def zbit {g b : ℕ} (y : BVar 2 (g * 4) b → Bool) (blk : Fin g) : Bool :=
  ebit y blk 0 || ebit y blk 1 || ebit y blk 2 || ebit y blk 3

theorem block16 : ∀ e0 e1 e2 e3 : Bool,
    (univ.filter (fun T : T4 =>
      ((if (T.1 && e0) = true then 1 else 0) + (if (T.2.1 && e1) = true then 1 else 0) +
        (if (T.2.2.1 && e2) = true then 1 else 0) +
        (if (T.2.2.2 && e3) = true then 1 else 0)) % 2 = 1)).card =
      if (e0 || e1 || e2 || e3) = true then 8 else 0 := by decide

theorem val2_gate {g b : ℕ} (y : BVar 2 (g * 4) b → Bool) (blk : Fin g) (T : T4) :
    val2 y (Sum.inr (blk, T)) = true ↔
      ((if (T.1 && ebit y blk 0) = true then 1 else 0) +
        (if (T.2.1 && ebit y blk 1) = true then 1 else 0) +
        (if (T.2.2.1 && ebit y blk 2) = true then 1 else 0) +
        (if (T.2.2.2 && ebit y blk 3) = true then 1 else 0)) % 2 = 1 := by
  have h : ∀ c, (if tb T c = true then nfire y blk c else 0) % 2 =
      if (tb T c && ebit y blk c) = true then 1 else 0 := by
    intro c
    cases hT : tb T c
    · simp
    · simp [nfire_mod]
  simp only [val2]
  rw [decide_eq_true_eq, Nat.odd_iff, Finset.sum_nat_mod]
  simp only [h]
  rw [Fin.sum_univ_four]
  exact Iff.rfl

theorem block_count {g b : ℕ} (y : BVar 2 (g * 4) b → Bool) (blk : Fin g) :
    (univ.filter (fun T : T4 => val2 y (Sum.inr (blk, T)) = true)).card =
      if zbit y blk = true then 8 else 0 := by
  unfold zbit
  rw [← block16]
  exact congrArg Finset.card (Finset.filter_congr fun T _ => val2_gate y blk T)

/-! ## Layer 3 -/

/-- Prepend a coordinate. -/
def cons3 {g : ℕ} (a : ZMod 3) (μ : Fin g → ZMod 3) : Fin (g + 1) → ZMod 3 := Fin.cons a μ

theorem cons3_inj {g : ℕ} (a : ZMod 3) : Function.Injective (cons3 (g := g) a) :=
  fun _ _ h => Fin.cons_right_injective (α := fun _ => ZMod 3) a h

theorem cons3_zero {g : ℕ} (a : ZMod 3) (μ : Fin g → ZMod 3) : cons3 a μ 0 = a := rfl

theorem cons3_succ {g : ℕ} (a : ZMod 3) (μ : Fin g → ZMod 3) (i : Fin g) :
    cons3 a μ i.succ = μ i := by
  simp [cons3]

/-- The nonzero vectors over `ZMod 3` whose first nonzero coordinate is one. -/
def lamSet : (g : ℕ) → Finset (Fin g → ZMod 3)
  | 0 => ∅
  | g + 1 => (univ.image (cons3 1)) ∪ ((lamSet g).image (cons3 0))

theorem lamSet_card : ∀ g : ℕ, 2 * (lamSet g).card + 1 ≤ 3 ^ g
  | 0 => by simp [lamSet]
  | g + 1 => by
    have ih := lamSet_card g
    have h1 : (lamSet (g + 1)).card ≤ 3 ^ g + (lamSet g).card := by
      rw [lamSet]
      refine (Finset.card_union_le _ _).trans (add_le_add ?_ Finset.card_image_le)
      refine Finset.card_image_le.trans ?_
      rw [Finset.card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin]
    rw [pow_succ]
    omega

theorem even_count_of_shift {α : Type} [Fintype α] [DecidableEq α] [AddGroup α]
    (f : α → ZMod 3) (d : α) (h : ∀ a, f (a + d) = f a + 1) :
    Even (univ.filter (fun a => f a ≠ 0)).card := by
  have hsplit : univ.filter (fun a => f a ≠ 0) =
      univ.filter (fun a => f a = 1) ∪ univ.filter (fun a => f a = 2) := by
    ext a
    simp only [mem_filter, mem_univ, true_and, mem_union]
    have h3 : ∀ x : ZMod 3, x ≠ 0 ↔ x = 1 ∨ x = 2 := by decide
    exact h3 _
  have hdisj : Disjoint (univ.filter (fun a => f a = 1)) (univ.filter (fun a => f a = 2)) := by
    rw [Finset.disjoint_filter]
    intro a _ h1 h2
    rw [h1] at h2
    exact absurd h2 (by decide)
  have hcard : (univ.filter (fun a => f a = 1)).card = (univ.filter (fun a => f a = 2)).card := by
    refine Finset.card_bij (fun a _ => a + d) ?_ ?_ ?_
    · intro a ha
      simp only [mem_filter, mem_univ, true_and] at ha ⊢
      rw [h, ha]
      decide
    · intro a _ b _ hab
      exact add_right_cancel hab
    · intro b hb
      simp only [mem_filter, mem_univ, true_and] at hb
      refine ⟨b - d, ?_, sub_add_cancel b d⟩
      simp only [mem_filter, mem_univ, true_and]
      have h1 := h (b - d)
      rw [sub_add_cancel, hb] at h1
      have h3 : ∀ x : ZMod 3, 2 = x + 1 → x = 1 := by decide
      exact h3 _ h1
  rw [hsplit, Finset.card_union_of_disjoint hdisj, hcard]
  exact ⟨_, rfl⟩

theorem count_all (g : ℕ) (w : Fin g → Bool) (c : ZMod 3) :
    Odd ((univ : Finset (Fin g → ZMod 3)).filter
      (fun μ => c + ∑ i, μ i * (if w i = true then (1 : ZMod 3) else 0) ≠ 0)).card ↔
      (c ≠ 0 ∧ ∀ i, w i = false) := by
  by_cases hw : ∀ i, w i = false
  · have h0 : ∀ μ : Fin g → ZMod 3,
        ∑ i, μ i * (if w i = true then (1 : ZMod 3) else 0) = 0 := by
      intro μ
      refine Finset.sum_eq_zero fun i _ => ?_
      simp [hw i]
    by_cases hc : c = 0
    · have he : (univ : Finset (Fin g → ZMod 3)).filter
          (fun μ => c + ∑ i, μ i * (if w i = true then (1 : ZMod 3) else 0) ≠ 0) = ∅ := by
        refine Finset.filter_eq_empty_iff.mpr fun μ _ => ?_
        rw [h0, hc, add_zero]
        exact fun hh => hh rfl
      rw [he]
      simp [hc]
    · have he : (univ : Finset (Fin g → ZMod 3)).filter
          (fun μ => c + ∑ i, μ i * (if w i = true then (1 : ZMod 3) else 0) ≠ 0) = univ := by
        refine Finset.filter_eq_self.mpr fun μ _ => ?_
        rw [h0, add_zero]
        exact hc
      rw [he, Finset.card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin]
      exact iff_of_true (Odd.pow (by decide)) ⟨hc, hw⟩
  · have hw' := hw
    push Not at hw'
    obtain ⟨j, hj⟩ := hw'
    have hj' : w j = true := by simpa using hj
    have hshift : ∀ μ : Fin g → ZMod 3,
        (fun μ : Fin g → ZMod 3 => c + ∑ i, μ i * (if w i = true then (1 : ZMod 3) else 0))
          (μ + Pi.single j 1) =
        (fun μ : Fin g → ZMod 3 => c + ∑ i, μ i * (if w i = true then (1 : ZMod 3) else 0)) μ
          + 1 := by
      intro μ
      have h1 : ∑ i, (Pi.single j (1 : ZMod 3) : Fin g → ZMod 3) i *
          (if w i = true then (1 : ZMod 3) else 0) = 1 := by
        rw [Fintype.sum_eq_single j]
        · simp [hj']
        · intro i hi
          simp [Pi.single_eq_of_ne hi]
      simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib, h1]
      ring
    have hev := even_count_of_shift
      (fun μ : Fin g → ZMod 3 => c + ∑ i, μ i * (if w i = true then (1 : ZMod 3) else 0))
      (Pi.single j 1) hshift
    refine iff_of_false (Nat.not_odd_iff_even.mpr hev) ?_
    rintro ⟨_, h⟩
    exact hw h

theorem lam_parity : ∀ (g : ℕ) (z : Fin g → Bool),
    Odd ((lamSet g).filter
      (fun l => ∑ i, l i * (if z i = true then (1 : ZMod 3) else 0) ≠ 0)).card ↔
      ∃ i, z i = true
  | 0, z => by simp
  | g + 1, z => by
    have ih : Odd ((lamSet g).filter
        (fun l => ∑ i, l i * (if z i.succ = true then (1 : ZMod 3) else 0) ≠ 0)).card ↔
        ∃ i : Fin g, z i.succ = true := lam_parity g (fun i => z i.succ)
    have hA : Odd ((univ : Finset (Fin g → ZMod 3)).filter
        (fun μ => (if z 0 = true then (1 : ZMod 3) else 0) +
          ∑ i, μ i * (if z i.succ = true then (1 : ZMod 3) else 0) ≠ 0)).card ↔
        ((if z 0 = true then (1 : ZMod 3) else 0) ≠ 0 ∧ ∀ i : Fin g, z i.succ = false) :=
      count_all g (fun i => z i.succ) _
    have hdisj : Disjoint ((univ : Finset (Fin g → ZMod 3)).image (cons3 1))
        ((lamSet g).image (cons3 0)) := by
      rw [Finset.disjoint_left]
      intro x hx hy
      obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨b, _, hb⟩ := Finset.mem_image.mp hy
      have h0 := congrFun hb 0
      rw [cons3_zero, cons3_zero] at h0
      exact absurd h0 (by decide)
    have hf1 : (((univ : Finset (Fin g → ZMod 3)).image (cons3 1)).filter
        (fun l => ∑ i, l i * (if z i = true then (1 : ZMod 3) else 0) ≠ 0)).card =
        ((univ : Finset (Fin g → ZMod 3)).filter
          (fun μ => (if z 0 = true then (1 : ZMod 3) else 0) +
            ∑ i, μ i * (if z i.succ = true then (1 : ZMod 3) else 0) ≠ 0)).card := by
      rw [Finset.filter_image, Finset.card_image_of_injective _ (cons3_inj 1)]
      refine congrArg Finset.card (Finset.filter_congr fun μ _ => ?_)
      simp only [Fin.sum_univ_succ, cons3_zero, cons3_succ, one_mul]
    have hf2 : (((lamSet g).image (cons3 0)).filter
        (fun l => ∑ i, l i * (if z i = true then (1 : ZMod 3) else 0) ≠ 0)).card =
        ((lamSet g).filter
          (fun l => ∑ i, l i * (if z i.succ = true then (1 : ZMod 3) else 0) ≠ 0)).card := by
      rw [Finset.filter_image, Finset.card_image_of_injective _ (cons3_inj 0)]
      refine congrArg Finset.card (Finset.filter_congr fun μ _ => ?_)
      simp only [Fin.sum_univ_succ, cons3_zero, cons3_succ, zero_mul, zero_add]
    have h01 : ((if z 0 = true then (1 : ZMod 3) else 0) ≠ 0) ↔ z 0 = true := by
      by_cases h : z 0 = true
      · rw [ite_eq_left h]
        exact iff_of_true (by decide) h
      · rw [ite_eq_right h]
        exact iff_of_false (fun hh => hh rfl) h
    have hall : (∀ i : Fin g, z i.succ = false) ↔ ¬ ∃ i : Fin g, z i.succ = true := by simp
    rw [lamSet, Finset.filter_union,
      Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hdisj), hf1, hf2,
      Nat.odd_add, hA, ← Nat.not_odd_iff_even, ih, Fin.exists_fin_succ, h01, hall]
    tauto

/-- Layer-three gates: the relay, and one gate for each vector of `lamSet g`. -/
abbrev B3 (g : ℕ) : Type := Unit ⊕ ↥(lamSet g)

/-- Wires from each layer-two gate of a group, according to the coordinate of the vector. -/
def m3 (l : ZMod 3) : ℕ := if l = 0 then 0 else if l = 1 then 4 else 2

def mult3 (g : ℕ) : B3 g → B2 g → ℕ
  | Sum.inl _, Sum.inl _ => 1
  | Sum.inl _, Sum.inr _ => 0
  | Sum.inr _, Sum.inl _ => 0
  | Sum.inr l, Sum.inr x => m3 (l.1 x.1)

def L3 (g : ℕ) : ModLayer 6 (B2 g) (B3 g) := ⟨mult3 g, fun _ => 0⟩

/-- The values of the layer-three gates. -/
def val3 {g b : ℕ} (y : BVar 2 (g * 4) b → Bool) : B3 g → Bool
  | Sum.inl _ => y (Sum.inl ())
  | Sum.inr l =>
      decide (∑ blk, l.1 blk * (if zbit y blk = true then (1 : ZMod 3) else 0) ≠ 0)

theorem m3_cast : ∀ x : ZMod 3, ((m3 x : ℕ) : ZMod 3) * 8 = 2 * x := by decide

theorem two_mul_zmod3 : ∀ x : ZMod 3, 2 * x = 0 ↔ x = 0 := by decide

theorem m3_even : ∀ x : ZMod 3, 2 ∣ m3 x := by decide

theorem m3_le : ∀ x : ZMod 3, m3 x ≤ 4 := by decide

theorem lam_gate (g : ℕ) (l : Fin g → ZMod 3) (z : Fin g → Bool) :
    (∑ blk, m3 (l blk) * (if z blk = true then 8 else 0)) % 6 ≠ 0 ↔
      ∑ blk, l blk * (if z blk = true then (1 : ZMod 3) else 0) ≠ 0 := by
  have h2 : 2 ∣ ∑ blk, m3 (l blk) * (if z blk = true then 8 else 0) :=
    Finset.dvd_sum fun blk _ => Dvd.dvd.mul_right (m3_even _) _
  have h3 : ((∑ blk, m3 (l blk) * (if z blk = true then 8 else 0) : ℕ) : ZMod 3) =
      2 * ∑ blk, l blk * (if z blk = true then (1 : ZMod 3) else 0) := by
    rw [Nat.cast_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun blk _ => ?_
    by_cases hz : z blk = true
    · rw [ite_eq_left hz, ite_eq_left hz, mul_one]
      push_cast
      exact m3_cast _
    · rw [ite_eq_right hz, ite_eq_right hz]
      simp
  have h6 : (∑ blk, m3 (l blk) * (if z blk = true then 8 else 0)) % 6 ≠ 0 ↔
      ¬ (3 ∣ ∑ blk, m3 (l blk) * (if z blk = true then 8 else 0)) := by
    obtain ⟨t, ht⟩ := h2
    rw [ht]
    omega
  rw [h6, ← ZMod.natCast_eq_zero_iff, h3, two_mul_zmod3]

theorem sum3 {g b : ℕ} (y : BVar 2 (g * 4) b → Bool) (l : ↥(lamSet g)) :
    (∑ a, if val2 y a = true then (L3 g).mult (Sum.inr l) a else 0) =
      ∑ blk : Fin g, m3 (l.1 blk) * (if zbit y blk = true then 8 else 0) := by
  simp only [L3]
  rw [Fintype.sum_sum_type]
  simp only [mult3]
  have h0 : (∑ x : Unit, if val2 y (Sum.inl x) = true then 0 else 0) = 0 := by simp
  rw [h0, zero_add, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun blk _ => ?_
  rw [← block_count]
  exact sum_ite_const (fun T => val2 y (Sum.inr (blk, T))) (m3 (l.1 blk))

theorem eval3 (g b : ℕ) (y : BVar 2 (g * 4) b → Bool) : (L3 g).eval (val2 y) = val3 y := by
  funext γ
  rcases γ with u | l
  · rw [eval_eq _ _ _ (if y (Sum.inl ()) = true then 1 else 0)]
    · cases h : y (Sum.inl ()) <;> simp [L3, val3, h]
    · simp only [L3, mult3, Fintype.sum_sum_type, sum_unit, ite_self, Finset.sum_const_zero,
        add_zero]
      rfl
  · rw [eval_eq _ _ _ _ (sum3 y l)]
    simp only [L3, val3, add_zero]
    exact decide_eq_decide.mpr (lam_gate g l.1 (zbit y))

theorem fan3_relay (g : ℕ) (u : Unit) : fanin (L3 g) (Sum.inl u) = 1 := by
  simp [fanin, L3, mult3, Fintype.sum_sum_type]

theorem fan3_gate (g : ℕ) (l : ↥(lamSet g)) : fanin (L3 g) (Sum.inr l) ≤ 64 * g := by
  simp only [fanin, L3, add_zero]
  rw [Fintype.sum_sum_type]
  simp only [mult3, Finset.sum_const_zero, zero_add]
  refine (Finset.sum_le_card_nsmul _ _ 4 (fun x _ => m3_le _)).trans ?_
  simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool,
    smul_eq_mul]
  omega

theorem wires3 (g : ℕ) : (L3 g).wires ≤ 1 + (lamSet g).card * (64 * g) := by
  rw [wires_eq, Fintype.sum_sum_type]
  simp only [fan3_relay]
  refine add_le_add (by simp) ?_
  refine (Finset.sum_le_card_nsmul _ _ (64 * g) (fun l _ => fan3_gate g l)).trans ?_
  simp

/-! ## Layer 4 and the circuit -/

def L4 (g : ℕ) : ModLayer 6 (B3 g) Unit := ⟨fun _ _ => 3, fun _ => 3⟩

theorem wires4 (g : ℕ) : (L4 g).wires = 3 * (lamSet g).card + 6 := by
  simp only [ModLayer.wires, L4, Finset.sum_const, Finset.card_univ, Fintype.card_sum,
    Fintype.card_unit, Fintype.card_coe, smul_eq_mul]
  omega

theorem out_eq (g b : ℕ) (y : BVar 2 (g * 4) b → Bool) :
    (L4 g).eval (val3 y) () =
      decide (Odd ((if y (Sum.inl ()) = true then 1 else 0) +
        ((lamSet g).filter (fun l =>
          ∑ blk, l blk * (if zbit y blk = true then (1 : ZMod 3) else 0) ≠ 0)).card + 1)) := by
  have hsub : (∑ l : ↥(lamSet g), if val3 y (Sum.inr l) = true then 1 else 0) =
      ((lamSet g).filter (fun l =>
        ∑ blk, l blk * (if zbit y blk = true then (1 : ZMod 3) else 0) ≠ 0)).card := by
    rw [Finset.card_filter, ← Finset.sum_coe_sort (lamSet g)]
    refine Finset.sum_congr rfl fun l _ => ?_
    simp [val3]
  rw [eval_eq _ _ _ (3 * ((if y (Sum.inl ()) = true then 1 else 0) +
    ((lamSet g).filter (fun l =>
      ∑ blk, l blk * (if zbit y blk = true then (1 : ZMod 3) else 0) ≠ 0)).card))]
  · refine decide_eq_decide.mpr ?_
    have hx : ∀ X : ℕ, (3 * X + 3) % 6 ≠ 0 ↔ Odd (X + 1) := fun X => by
      rw [Nat.odd_iff]
      omega
    exact hx _
  · have hsum : (∑ a : B3 g, if val3 y a = true then 3 else 0) =
        3 * ∑ a : B3 g, if val3 y a = true then 1 else 0 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      split_ifs <;> rfl
    show (∑ a : B3 g, if val3 y a = true then 3 else 0) = _
    rw [hsum, Fintype.sum_sum_type, sum_unit, hsub]
    rfl

/-- The circuit. -/
def circuit (g b : ℕ) : Circuit4 6 (BVar 2 (g * 4) b) where
  β₁ := B1 g b
  β₂ := B2 g
  β₃ := B3 g
  L₁ := L1 g b
  L₂ := L2 g b
  L₃ := L3 g
  L₄ := L4 g

theorem final_arith (s : Bool) (N : ℕ) (Z P : Prop) [Decidable P] (hN : Odd N ↔ Z)
    (hP : P ↔ ¬ Z) :
    decide (Odd ((if s = true then 1 else 0) + N + 1)) = xor s (decide P) := by
  by_cases hZ : Z
  · have h1 : N % 2 = 1 := Nat.odd_iff.mp (hN.mpr hZ)
    have h2 : decide P = false := decide_eq_false (fun h => hP.mp h hZ)
    rw [h2]
    cases s
    · show decide (Odd (0 + N + 1)) = false
      exact decide_eq_false (by rw [Nat.odd_iff]; omega)
    · show decide (Odd (1 + N + 1)) = true
      exact decide_eq_true (by rw [Nat.odd_iff]; omega)
  · have h1 : N % 2 = 0 := by
      have h := mt hN.mp hZ
      rw [Nat.odd_iff] at h
      omega
    have h2 : decide P = true := decide_eq_true (hP.mpr hZ)
    rw [h2]
    cases s
    · show decide (Odd (0 + N + 1)) = true
      exact decide_eq_true (by rw [Nat.odd_iff]; omega)
    · show decide (Odd (1 + N + 1)) = false
      exact decide_eq_false (by rw [Nat.odd_iff]; omega)

theorem zbit_iff {g b : ℕ} (y : BVar 2 (g * 4) b → Bool) (blk : Fin g) :
    zbit y blk = true ↔ ∃ c, ebit y blk c = true := by
  constructor
  · intro h
    simp only [zbit, Bool.or_eq_true] at h
    rcases h with ((h | h) | h) | h
    exacts [⟨0, h⟩, ⟨1, h⟩, ⟨2, h⟩, ⟨3, h⟩]
  · rintro ⟨c, hc⟩
    have h4 : ∀ c : Fin 4, c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 := by decide
    rcases h4 c with rfl | rfl | rfl | rfl <;> simp [zbit, hc]

theorem correct (g b : ℕ) (y : BVar 2 (g * 4) b → Bool) :
    (circuit g b).out y = blockFn 2 (g * 4) b y := by
  have hout : (circuit g b).out y =
      (L4 g).eval ((L3 g).eval ((L2 g b).eval ((L1 g b).eval y))) () := rfl
  rw [hout, eval1, eval2, eval3, out_eq]
  have hN := lam_parity g (zbit y)
  have hand : ∀ i : Fin (g * 4),
      parity (fun j : Fin b => decide (∀ l : Fin 2, y (Sum.inr (Sum.inr (l, i, j))) = true)) =
        parity (fun j : Fin b => y (Sum.inr (Sum.inr (0, i, j))) &&
          y (Sum.inr (Sum.inr (1, i, j)))) := by
    intro i
    congr 1
    funext j
    simp [Fin.forall_fin_two]
  have hx : ∀ a b : Bool, xor a b = true ↔ a ≠ b := by decide
  have hZ : (∀ i : Fin (g * 4),
      parity (fun j : Fin b => y (Sum.inr (Sum.inl (i, j)))) =
        parity (fun j : Fin b => decide (∀ l : Fin 2, y (Sum.inr (Sum.inr (l, i, j))) = true)))
      ↔ ¬ ∃ blk, zbit y blk = true := by
    constructor
    · rintro h ⟨blk, hb⟩
      obtain ⟨c, hc⟩ := (zbit_iff y blk).mp hb
      have h1 := h (finProdFinEquiv (blk, c))
      rw [hand] at h1
      unfold ebit at hc
      exact (hx _ _).mp hc h1
    · intro h i
      rw [hand]
      by_contra hne
      refine h ⟨(finProdFinEquiv.symm i).1, (zbit_iff y _).mpr ⟨(finProdFinEquiv.symm i).2, ?_⟩⟩
      unfold ebit
      rw [Prod.mk.eta, Equiv.apply_symm_apply]
      exact (hx _ _).mpr hne
  unfold blockFn
  exact final_arith _ _ _ _ hN hZ

theorem wires_le (g b : ℕ) :
    (circuit g b).wires ≤ 79 * (g * 4) * b + 24 * (g * 4) + 63 * (g + 1) * 3 ^ g + 9 := by
  have hw : (circuit g b).wires =
      (L1 g b).wires + (L2 g b).wires + (L3 g).wires + (L4 g).wires := rfl
  rw [hw, wires1, wires2, wires4]
  have h3 := wires3 g
  have hc := lamSet_card g
  have e1 : (64 * g + 3) * (2 * (lamSet g).card) ≤ (64 * g + 3) * 3 ^ g :=
    Nat.mul_le_mul_left _ (by omega)
  have e2 : (64 * g + 3) * 3 ^ g ≤ (126 * (g + 1)) * 3 ^ g :=
    Nat.mul_le_mul_right _ (by omega)
  nlinarith [h3, e1, e2]

/-! ## Transfer to `Fin N` -/

/-- Pull a layer back along a map of its sources. -/
def pull {m : ℕ} {α α' β : Type} [Fintype α] [Fintype α'] [Fintype β] [DecidableEq α']
    (L : ModLayer m α β) (f : α → α') : ModLayer m α' β :=
  ⟨fun g p => ∑ v, if f v = p then L.mult g v else 0, L.pins⟩

theorem pull_eval {m : ℕ} {α α' β : Type} [Fintype α] [Fintype α'] [Fintype β] [DecidableEq α']
    (L : ModLayer m α β) (f : α → α') (y : α' → Bool) :
    (pull L f).eval y = L.eval (fun v => y (f v)) := by
  funext g
  unfold ModLayer.eval
  have h : (∑ p, if y p = true then (pull L f).mult g p else 0) =
      ∑ v, if y (f v) = true then L.mult g v else 0 := by
    have h1 : ∀ p, (if y p = true then (pull L f).mult g p else 0) =
        ∑ v, if f v = p then (if y p = true then L.mult g v else 0) else 0 := by
      intro p
      by_cases hp : y p = true
      · simp [hp, pull]
      · simp [hp]
    simp only [h1]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [Fintype.sum_ite_eq]
  rw [h]
  rfl

theorem pull_wires {m : ℕ} {α α' β : Type} [Fintype α] [Fintype α'] [Fintype β]
    [DecidableEq α'] (L : ModLayer m α β) (f : α → α') : (pull L f).wires = L.wires := by
  unfold ModLayer.wires
  refine Finset.sum_congr rfl fun g _ => ?_
  congr 1
  show (∑ p, ∑ v, if f v = p then L.mult g v else 0) = _
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [Fintype.sum_ite_eq]

/-- Reindex the inputs of a circuit. -/
def reindex {m : ℕ} {ι ι' : Type} [Fintype ι] [Fintype ι'] [DecidableEq ι']
    (C : Circuit4 m ι) (f : ι → ι') : Circuit4 m ι' where
  β₁ := C.β₁
  β₂ := C.β₂
  β₃ := C.β₃
  L₁ := pull C.L₁ f
  L₂ := C.L₂
  L₃ := C.L₃
  L₄ := C.L₄

theorem reindex_out {m : ℕ} {ι ι' : Type} [Fintype ι] [Fintype ι'] [DecidableEq ι']
    (C : Circuit4 m ι) (f : ι → ι') (y : ι' → Bool) :
    (reindex C f).out y = C.out (fun v => y (f v)) := by
  show C.L₄.eval (C.L₃.eval (C.L₂.eval ((pull C.L₁ f).eval y))) () = _
  rw [pull_eval]
  rfl

theorem reindex_wires {m : ℕ} {ι ι' : Type} [Fintype ι] [Fintype ι'] [DecidableEq ι']
    (C : Circuit4 m ι) (f : ι → ι') : (reindex C f).wires = C.wires := by
  show (pull C.L₁ f).wires + C.L₂.wires + C.L₃.wires + C.L₄.wires = _
  rw [pull_wires]
  rfl

theorem pos_lt {k b N : ℕ} (h : 1 + 3 * (k * b) ≤ N) (v : BVar 2 k b) : v.pos < N := by
  rcases v with ⟨⟨⟩⟩ | ⟨i, j⟩ | ⟨l, i, j⟩
  · simp only [BVar.pos]
    omega
  · simp only [BVar.pos]
    have hj := j.2
    have h1 : (i.1 + 1) * b ≤ k * b := Nat.mul_le_mul_right b i.2
    rw [Nat.add_mul, Nat.one_mul] at h1
    omega
  · simp only [BVar.pos]
    have hj := j.2
    have hl : l.1 * k ≤ 1 * k := Nat.mul_le_mul_right k (by omega)
    have hi := i.2
    have h1 : (l.1 * k + i.1 + 1) * b ≤ (2 * k) * b := Nat.mul_le_mul_right b (by omega)
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_assoc] at h1
    omega

/-! ## Numerics -/

theorem poly_exp (A : ℕ) : ∃ L₀ : ℕ, ∀ L ≥ L₀, A * (L + 2) ^ 16 ≤ 3 ^ L := by
  have ht := tendsto_pow_const_div_const_pow_of_one_lt 16 (r := (3 : ℝ)) (by norm_num)
  have hε : (0 : ℝ) < 1 / (((A : ℝ) + 1) * 2 ^ 16) := by positivity
  obtain ⟨L₁, hL₁⟩ := Filter.eventually_atTop.mp (ht.eventually (gt_mem_nhds hε))
  refine ⟨max L₁ 2, fun L hL => ?_⟩
  have h1 := hL₁ L (le_of_max_le_left hL)
  have hL2 : (2 : ℝ) ≤ (L : ℝ) := by exact_mod_cast le_of_max_le_right hL
  rw [div_lt_div_iff₀ (by positivity) (by positivity)] at h1
  have h2 : ((L : ℝ) + 2) ^ 16 ≤ (2 * (L : ℝ)) ^ 16 :=
    pow_le_pow_left₀ (by positivity) (by linarith) 16
  have h3 : (A : ℝ) * ((L : ℝ) + 2) ^ 16 ≤ (3 : ℝ) ^ L := by
    calc (A : ℝ) * ((L : ℝ) + 2) ^ 16 ≤ ((A : ℝ) + 1) * (2 * (L : ℝ)) ^ 16 :=
          mul_le_mul (by linarith) h2 (by positivity) (by positivity)
      _ = (L : ℝ) ^ 16 * (((A : ℝ) + 1) * 2 ^ 16) := by ring
      _ ≤ 1 * (3 : ℝ) ^ L := h1.le
      _ = (3 : ℝ) ^ L := one_mul _
  exact_mod_cast h3

theorem numeric_tail : ∃ N₀ : ℕ, ∀ N ≥ N₀,
    477 * ((quarterBlocks N + 1) * 3 ^ quarterBlocks N) ≤ 2 * N := by
  obtain ⟨L₀, hL₀⟩ := poly_exp (477 ^ 16 * 3 ^ 15)
  refine ⟨2 ^ (L₀ + 1), fun N hN => ?_⟩
  have hLle : L₀ + 1 ≤ Nat.clog 2 N := by
    have h := Nat.clog_mono_right 2 hN
    rwa [Nat.clog_pow 2 _ (by norm_num)] at h
  have hN1 : 1 < N := lt_of_lt_of_le (Nat.one_lt_two_pow (by omega)) hN
  have hlt : 2 ^ (Nat.clog 2 N - 1) < N := Nat.pow_pred_clog_lt_self 2 hN1
  have hg : 16 * quarterBlocks N ≤ 9 * Nat.clog 2 N + 15 := by
    unfold quarterBlocks
    omega
  have h5 := hL₀ (Nat.clog 2 N) (by omega)
  generalize quarterBlocks N = g at hg ⊢
  generalize Nat.clog 2 N = L at hLle hlt hg h5
  have hg1 : g + 1 ≤ L + 2 := by omega
  have h2 : 3 ^ (16 * g) ≤ 3 ^ (9 * L + 15) := Nat.pow_le_pow_right (by norm_num) hg
  have h3 : (g + 1) ^ 16 ≤ (L + 2) ^ 16 := Nat.pow_le_pow_left hg1 16
  have h4 : 3 ^ (9 * L + 15) = 3 ^ 15 * 19683 ^ L := by
    rw [pow_add, pow_mul, mul_comm]
    norm_num
  have h7 : 65536 ^ L = (2 * 2 ^ (L - 1)) ^ 16 := by
    have e : 2 * 2 ^ (L - 1) = 2 ^ L := by
      rw [← pow_succ']
      congr 1
      omega
    rw [e, ← pow_mul, mul_comm, pow_mul]
    norm_num
  have key : (477 * ((g + 1) * 3 ^ g)) ^ 16 ≤ (2 * N) ^ 16 := by
    calc (477 * ((g + 1) * 3 ^ g)) ^ 16
        = 477 ^ 16 * (g + 1) ^ 16 * 3 ^ (16 * g) := by ring
      _ ≤ 477 ^ 16 * (L + 2) ^ 16 * 3 ^ (9 * L + 15) :=
          Nat.mul_le_mul (Nat.mul_le_mul_left _ h3) h2
      _ = (477 ^ 16 * 3 ^ 15 * (L + 2) ^ 16) * 19683 ^ L := by rw [h4]; ring
      _ ≤ 3 ^ L * 19683 ^ L := Nat.mul_le_mul_right _ h5
      _ = (3 * 19683) ^ L := by rw [mul_pow]
      _ ≤ 65536 ^ L := Nat.pow_le_pow_left (by norm_num) L
      _ = (2 * 2 ^ (L - 1)) ^ 16 := h7
      _ ≤ (2 * N) ^ 16 := Nat.pow_le_pow_left (by omega) 16
  exact (Nat.pow_le_pow_iff_left (by norm_num)).mp key

end Upper

/-! ## The theorems -/

/-- **Depth-four upper bound, exact form.**  The block function with two parties, `4 g` blocks
and block length `b` has a strictly layered depth-four circuit of nonzero `MOD_6` gates with at
most `79 k b + 24 k + 63 (g + 1) 3 ^ g + 9` wires, where `k = 4 g`. -/
theorem upper_exact (g b : ℕ) :
    ∃ C : Circuit4 6 (BVar 2 (g * 4) b), (∀ y, C.out y = blockFn 2 (g * 4) b y) ∧
      C.wires ≤ 79 * (g * 4) * b + 24 * (g * 4) + 63 * (g + 1) * 3 ^ g + 9 :=
  ⟨Upper.circuit g b, Upper.correct g b, Upper.wires_le g b⟩

/-- **Depth-four upper bound.**  For all large `N`, the block function on `N` variables has a
strictly layered depth-four circuit of nonzero `MOD_6` gates with at most `27 N` wires. -/
theorem upper_bound : ∃ N₀ : ℕ, ∀ N ≥ N₀, ∃ C : Circuit4 6 (Fin N),
    (∀ y, C.out y = blockFnN 2 N y) ∧ C.wires ≤ 27 * N := by
  obtain ⟨N₁, hN₁⟩ := Upper.numeric_tail
  refine ⟨max N₁ 1, fun N hN => ?_⟩
  have hN1 : 1 ≤ N := le_of_max_le_right hN
  have key := hN₁ N (le_of_max_le_left hN)
  have h3 : 3 * (quarterBlocks N * 4 * blockLen 2 N) ≤ N - 1 := by
    have h := Nat.mul_div_le (N - 1) ((2 + 1) * numBlocks N)
    have e : 3 * (quarterBlocks N * 4 * blockLen 2 N) =
        (2 + 1) * numBlocks N * ((N - 1) / ((2 + 1) * numBlocks N)) := by
      unfold blockLen numBlocks
      ring
    rw [e]
    exact h
  have hpos : ∀ v : BVar 2 (quarterBlocks N * 4) (blockLen 2 N), v.pos < N :=
    fun v => Upper.pos_lt (by omega) v
  refine ⟨Upper.reindex (Upper.circuit (quarterBlocks N) (blockLen 2 N))
    (fun v => ⟨v.pos, hpos v⟩), ?_, ?_⟩
  · intro y
    rw [Upper.reindex_out, Upper.correct]
    show blockFn 2 (quarterBlocks N * 4) (blockLen 2 N) _ =
      blockFn 2 (quarterBlocks N * 4) (blockLen 2 N)
        (fun v => if hv : v.pos < N then y ⟨v.pos, hv⟩ else false)
    congr 1
    funext v
    rw [dite_eq_left (hpos v)]
  · rw [Upper.reindex_wires]
    refine (Upper.wires_le _ _).trans ?_
    have hP : quarterBlocks N + 1 ≤ (quarterBlocks N + 1) * 3 ^ quarterBlocks N :=
      Nat.le_mul_of_pos_right _ (by positivity)
    have e1 : 79 * (quarterBlocks N * 4) * blockLen 2 N =
        79 * (quarterBlocks N * 4 * blockLen 2 N) := by ring
    have e2 : 63 * (quarterBlocks N + 1) * 3 ^ quarterBlocks N =
        63 * ((quarterBlocks N + 1) * 3 ^ quarterBlocks N) := by ring
    rw [e1, e2]
    omega

end DepthThree

#print axioms DepthThree.upper_exact
#print axioms DepthThree.upper_bound
