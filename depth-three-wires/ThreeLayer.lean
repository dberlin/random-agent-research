import Mathlib
import BlockFn
import Upper
import Standard

/-!
# Proposition 10: a three-layer circuit for the block function

`three_layer_exact`: for `g ≥ 1` and every `b`, the block function with two parties, `k = 4 g`
blocks and block length `b` has a strictly layered circuit of three layers of nonzero `MOD_6`
gates (`Circuit3 6`, the model of `Standard.lean`) with at most
`7 k b + 1 + (1 + 2 ^ k · k · 3 (1 + 3 b)) + (2 · 2 ^ k + 6)` wires.

`three_layer_bound`: for every `N ≥ 2` the block function `blockFnN 2 N` has such a circuit `C`
with `C.wires ^ 4 ≤ 41 ^ 4 · 2 ^ 24 · N ^ 13`, that is, `O(N ^ (13/4))` wires.

The construction is the one of the paper: layer 1 of the four-layer circuit of `Upper.lean`
(`Upper.L1`); in layer 2 a copy of the switch and, for every set `U` of blocks, a gate with three
wires from each layer-one gate of each block of `U`, which computes the parity of the mismatch
bits over `U`; the output gate takes `4` wires from the copy of the switch, `c'` wires from every
gate `U` and `2` constant pins, where `c' ∈ {1, 2}` satisfies `c' · 2 ^ (k - 1) ≡ 4 (mod 6)`.
The formal layer 2 also has a gate without wires for the empty set.  If some block has a
mismatch, exactly `2 ^ (k - 1)` of the gates `U` fire (`odd_count`), otherwise none.
-/

namespace DepthThree

namespace ThreeLayer

open Finset Upper

/-! ### Counting the sets with odd intersection -/

/-- The parity, in `ZMod 2`, of the number of `p` with `U p` and `e p`. -/
def par {α : Type} [Fintype α] (e U : α → Bool) : ZMod 2 :=
  ∑ p, if (U p && e p) = true then 1 else 0

theorem par_flip {α : Type} [Fintype α] [DecidableEq α] (e U : α → Bool) (p₀ : α)
    (hp₀ : e p₀ = true) : par e (Function.update U p₀ (!U p₀)) = par e U + 1 := by
  unfold par
  rw [← Finset.add_sum_erase _ _ (mem_univ p₀), ← Finset.add_sum_erase _ _ (mem_univ p₀)]
  have h1 : ∀ p ∈ univ.erase p₀, (if (Function.update U p₀ (!U p₀) p && e p) = true then
      (1 : ZMod 2) else 0) = if (U p && e p) = true then 1 else 0 := by
    intro p hp
    rw [Function.update_of_ne (ne_of_mem_erase hp)]
  rw [Finset.sum_congr rfl h1, Function.update_self, hp₀]
  have h2 : ∀ u : Bool, (if (!u && true) = true then (1 : ZMod 2) else 0) =
      (if (u && true) = true then 1 else 0) + 1 := by decide
  rw [h2]
  ring

/-- If `e ≠ 0`, exactly half of the sets `U` meet `e` in an odd number of points. -/
theorem odd_count {α : Type} [Fintype α] [DecidableEq α] (e : α → Bool) (p₀ : α)
    (hp₀ : e p₀ = true) :
    2 * (univ.filter (fun U : α → Bool => par e U = 1)).card = 2 ^ Fintype.card α := by
  let φ : (α → Bool) → (α → Bool) := fun U => Function.update U p₀ (!U p₀)
  have hφφ : ∀ U, φ (φ U) = U := by
    intro U
    funext p
    by_cases hp : p = p₀
    · subst hp
      simp [φ]
    · simp [φ, Function.update_of_ne hp]
  have hcard : (univ.filter (fun U : α → Bool => par e U = 1)).card =
      (univ.filter (fun U : α → Bool => ¬ par e U = 1)).card := by
    refine Finset.card_bij (fun U _ => φ U) ?_ ?_ ?_
    · intro U hU
      simp only [mem_filter, mem_univ, true_and] at hU ⊢
      rw [par_flip e U p₀ hp₀, hU]
      decide
    · intro U _ V _ h
      rw [← hφφ U, ← hφφ V]
      exact congrArg φ h
    · intro V hV
      simp only [mem_filter, mem_univ, true_and] at hV
      refine ⟨φ V, ?_, hφφ V⟩
      simp only [mem_filter, mem_univ, true_and]
      show par e (Function.update V p₀ (!V p₀)) = 1
      rw [par_flip e V p₀ hp₀]
      have h2 : ∀ x : ZMod 2, ¬ x = 1 → x + 1 = 1 := by decide
      exact h2 _ hV
  have htot := Finset.card_filter_add_card_filter_not
    (s := (univ : Finset (α → Bool))) (fun U => par e U = 1)
  rw [Finset.card_univ, Fintype.card_fun, Fintype.card_bool] at htot
  omega

theorem par_zero {α : Type} [Fintype α] (e U : α → Bool) (he : ∀ p, e p = false) :
    par e U = 0 := by
  unfold par
  refine Finset.sum_eq_zero fun p _ => ?_
  simp [he p]

/-! ### Layer 2 -/

/-- Layer-two gates: the copy of the switch, and one gate for every set of blocks. -/
abbrev B2 (g : ℕ) : Type := Unit ⊕ (Fin g × Fin 4 → Bool)

def mult2 (g b : ℕ) : B2 g → B1 g b → ℕ
  | Sum.inl _, Sum.inl _ => 1
  | Sum.inl _, Sum.inr _ => 0
  | Sum.inr _, Sum.inl _ => 0
  | Sum.inr U, Sum.inr x => if U (x.1, x.2.1) = true then 3 else 0

def L2 (g b : ℕ) : ModLayer 6 (B1 g b) (B2 g) := ⟨mult2 g b, fun _ => 0⟩

/-- The values of the layer-two gates. -/
def val2 {g b : ℕ} (y : BVar 2 (g * 4) b → Bool) : B2 g → Bool
  | Sum.inl _ => y (Sum.inl ())
  | Sum.inr U => decide (Odd (∑ p : Fin g × Fin 4, if U p = true then nfire y p.1 p.2 else 0))

theorem sum2 {g b : ℕ} (y : BVar 2 (g * 4) b → Bool) (U : Fin g × Fin 4 → Bool) :
    (∑ a, if val1 y a = true then (L2 g b).mult (Sum.inr U) a else 0) =
      3 * ∑ p : Fin g × Fin 4, if U p = true then nfire y p.1 p.2 else 0 := by
  simp only [L2]
  rw [Fintype.sum_sum_type]
  simp only [mult2]
  have h0 : (∑ x : Unit, if val1 y (Sum.inl x) = true then 0 else 0) = 0 := by simp
  rw [h0, zero_add, Fintype.sum_prod_type, Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_congr rfl fun blk _ => ?_
  rw [Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  by_cases hU : U (blk, c) = true
  · rw [ite_eq_left hU, nfire, ← sum_ite_const]
    refine Finset.sum_congr rfl fun γ _ => ?_
    simp [hU]
  · rw [ite_eq_right hU]
    simp [hU]

theorem eval2 (g b : ℕ) (y : BVar 2 (g * 4) b → Bool) : (L2 g b).eval (val1 y) = val2 y := by
  funext γ
  rcases γ with u | U
  · rw [eval_eq _ _ _ (if y (Sum.inl ()) = true then 1 else 0)]
    · cases h : y (Sum.inl ()) <;> simp [L2, val2, h]
    · simp only [L2, mult2, Fintype.sum_sum_type, sum_unit, ite_self, Finset.sum_const_zero,
        add_zero]
      rfl
  · rw [eval_eq _ _ _ _ (sum2 y U)]
    simp only [L2, val2, add_zero]
    exact decide_eq_decide.mpr (three_mul_mod_six _)

/-- The mismatch bits as a function of the blocks. -/
def ev {g b : ℕ} (y : BVar 2 (g * 4) b → Bool) (p : Fin g × Fin 4) : Bool := ebit y p.1 p.2

theorem val2_gate {g b : ℕ} (y : BVar 2 (g * 4) b → Bool) (U : Fin g × Fin 4 → Bool) :
    val2 y (Sum.inr U) = true ↔ par (ev y) U = 1 := by
  simp only [val2, decide_eq_true_eq]
  rw [← ZMod.natCast_eq_one_iff_odd, Nat.cast_sum]
  unfold par ev
  have h : ∀ p : Fin g × Fin 4, (((if U p = true then nfire y p.1 p.2 else 0 : ℕ)) : ZMod 2) =
      if (U p && ebit y p.1 p.2) = true then 1 else 0 := by
    intro p
    cases hU : U p
    · simp
    · simp only [ite_true, Bool.true_and]
      rw [← ZMod.natCast_mod, nfire_mod]
      split_ifs <;> simp
  simp only [h]

theorem fan2_relay (g b : ℕ) (u : Unit) : fanin (L2 g b) (Sum.inl u) = 1 := by
  simp [fanin, L2, mult2, Fintype.sum_sum_type]

theorem fan2_gate (g b : ℕ) (U : Fin g × Fin 4 → Bool) :
    fanin (L2 g b) (Sum.inr U) ≤ g * 4 * (3 * (1 + 3 * b)) := by
  have h : fanin (L2 g b) (Sum.inr U) =
      ∑ p : Fin g × Fin 4, if U p = true then 3 * (1 + 3 * b) else 0 := by
    simp only [fanin, L2, add_zero]
    rw [Fintype.sum_sum_type]
    simp only [mult2, Finset.sum_const_zero, zero_add]
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun blk _ => ?_
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun c _ => ?_
    by_cases hU : U (blk, c) = true
    · simp only [hU, ite_true, Finset.sum_const, Finset.card_univ, smul_eq_mul]
      rw [Fintype.card_sum, Fintype.card_unit, Fintype.card_prod, Fintype.card_fin,
        Fintype.card_fin]
      ring
    · simp [hU]
  rw [h]
  calc (∑ p : Fin g × Fin 4, if U p = true then 3 * (1 + 3 * b) else 0)
      ≤ ∑ _p : Fin g × Fin 4, 3 * (1 + 3 * b) :=
        Finset.sum_le_sum fun p _ => by split_ifs <;> omega
    _ = g * 4 * (3 * (1 + 3 * b)) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
          Fintype.card_fin, smul_eq_mul]

theorem card_sets (g : ℕ) : Fintype.card (Fin g × Fin 4 → Bool) = 2 ^ (g * 4) := by
  rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]

theorem wires2 (g b : ℕ) :
    (L2 g b).wires ≤ 1 + 2 ^ (g * 4) * (g * 4 * (3 * (1 + 3 * b))) := by
  rw [wires_eq, Fintype.sum_sum_type, sum_unit, fan2_relay]
  refine Nat.add_le_add_left ?_ 1
  calc (∑ U : Fin g × Fin 4 → Bool, fanin (L2 g b) (Sum.inr U))
      ≤ ∑ _U : Fin g × Fin 4 → Bool, g * 4 * (3 * (1 + 3 * b)) :=
        Finset.sum_le_sum fun U _ => fan2_gate g b U
    _ = 2 ^ (g * 4) * (g * 4 * (3 * (1 + 3 * b))) := by
        rw [Finset.sum_const, Finset.card_univ, card_sets, smul_eq_mul]

/-! ### The output gate -/

/-- The multiplicity `c' ∈ {1, 2}` with `c' · 2 ^ (k - 1) ≡ 4 (mod 6)`. -/
def cOut (g : ℕ) : ℕ := if 2 ^ (g * 4 - 1) % 6 = 4 then 1 else 2

def L3 (g : ℕ) : ModLayer 6 (B2 g) Unit :=
  ⟨fun _ a => match a with
    | Sum.inl _ => 4
    | Sum.inr _ => cOut g, fun _ => 2⟩

theorem pow_two_mod_six : ∀ j : ℕ, 1 ≤ j → 2 ^ j % 6 = 2 ∨ 2 ^ j % 6 = 4
  | 1, _ => by norm_num
  | j + 2, _ => by
    rcases pow_two_mod_six (j + 1) (by omega) with h | h
    · right; rw [pow_succ]; omega
    · left; rw [pow_succ]; omega

theorem cOut_mod (g : ℕ) (hg : 1 ≤ g) : cOut g * 2 ^ (g * 4 - 1) % 6 = 4 := by
  unfold cOut
  rcases pow_two_mod_six (g * 4 - 1) (by omega) with h | h
  · rw [ite_eq_right (by omega)]; rw [Nat.mul_mod, h]
  · rw [ite_eq_left h, one_mul, h]

theorem cOut_le (g : ℕ) : cOut g ≤ 2 := by unfold cOut; split_ifs <;> omega

theorem wires3 (g : ℕ) : (L3 g).wires ≤ 2 * 2 ^ (g * 4) + 6 := by
  unfold ModLayer.wires L3
  rw [sum_unit, Fintype.sum_sum_type, sum_unit]
  simp only [Finset.sum_const, Finset.card_univ, card_sets, smul_eq_mul]
  have := cOut_le g
  have h : 2 ^ (g * 4) * cOut g ≤ 2 ^ (g * 4) * 2 := Nat.mul_le_mul_left _ this
  omega

/-! ### The circuit -/

def circuit (g b : ℕ) : Circuit3 6 (BVar 2 (g * 4) b) where
  β₁ := B1 g b
  β₂ := B2 g
  L₁ := L1 g b
  L₂ := L2 g b
  L₃ := L3 g

/-- The block function in terms of the mismatch bits. -/
theorem blockFn_eq_ev {g b : ℕ} (y : BVar 2 (g * 4) b → Bool) :
    blockFn 2 (g * 4) b y = xor (y (Sum.inl ())) (decide (∀ p, ev y p = false)) := by
  unfold blockFn
  congr 1
  have hand : ∀ i : Fin (g * 4),
      parity (fun j : Fin b => decide (∀ l : Fin 2, y (Sum.inr (Sum.inr (l, i, j))) = true)) =
        parity (fun j : Fin b => y (Sum.inr (Sum.inr (0, i, j))) &&
          y (Sum.inr (Sum.inr (1, i, j)))) := by
    intro i
    congr 1
    funext j
    simp [Fin.forall_fin_two]
  have hx : ∀ a b : Bool, xor a b = false ↔ a = b := by decide
  refine decide_eq_decide.mpr ⟨fun h p => ?_, fun h i => ?_⟩
  · unfold ev ebit
    rw [hx, ← hand]
    exact h _
  · rw [hand]
    have h1 := h (finProdFinEquiv.symm i)
    unfold ev ebit at h1
    rw [Prod.mk.eta, Equiv.apply_symm_apply, hx] at h1
    exact h1

theorem correct (g b : ℕ) (hg : 1 ≤ g) (y : BVar 2 (g * 4) b → Bool) :
    (circuit g b).out y = blockFn 2 (g * 4) b y := by
  have hout : (circuit g b).out y = (L3 g).eval ((L2 g b).eval ((L1 g b).eval y)) () := rfl
  rw [hout, eval1, eval2, blockFn_eq_ev]
  -- the number of firing gates `U`
  obtain ⟨F, hF⟩ : ∃ F, F = (univ.filter (fun U : Fin g × Fin 4 → Bool =>
      par (ev y) U = 1)).card := ⟨_, rfl⟩
  have hsum : (∑ a : B2 g, if val2 y a = true then (L3 g).mult () a else 0) =
      (if y (Sum.inl ()) = true then 4 else 0) + cOut g * F := by
    rw [Fintype.sum_sum_type, sum_unit]
    congr 1
    have e : (∑ U : Fin g × Fin 4 → Bool,
        if val2 y (Sum.inr U) = true then (L3 g).mult () (Sum.inr U) else 0) =
        ∑ U : Fin g × Fin 4 → Bool, if par (ev y) U = 1 then cOut g else 0 := by
      refine Finset.sum_congr rfl fun U _ => ?_
      by_cases h : par (ev y) U = 1
      · rw [ite_eq_left ((val2_gate y U).2 h), ite_eq_left h]; rfl
      · rw [ite_eq_right (fun h' => h ((val2_gate y U).1 h')), ite_eq_right h]
    rw [e, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul,
      mul_comm, hF]
  rw [eval_eq _ _ _ _ hsum]
  show decide ((_ + 2) % 6 ≠ 0) = _
  by_cases he : ∀ p, ev y p = false
  · have hF0 : F = 0 := by
      rw [hF, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro U _
      rw [par_zero _ U he]
      decide
    rw [hF0, decide_eq_true he, mul_zero]
    cases y (Sum.inl ()) <;> simp
  · push Not at he
    obtain ⟨p₀, hp₀⟩ := he
    have hp₀' : ev y p₀ = true := by simpa using hp₀
    have h2 := odd_count (ev y) p₀ hp₀'
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, ← hF] at h2
    have hF' : F = 2 ^ (g * 4 - 1) := by
      have e : 2 ^ (g * 4) = 2 * 2 ^ (g * 4 - 1) := by
        rw [← pow_succ']; congr 1; omega
      omega
    have hne : decide (∀ p, ev y p = false) = false :=
      decide_eq_false (fun h => by rw [h p₀] at hp₀'; exact absurd hp₀' (by decide))
    rw [hne, hF']
    have hc := cOut_mod g hg
    cases y (Sum.inl ())
    · show decide ((0 + cOut g * 2 ^ (g * 4 - 1) + 2) % 6 ≠ 0) = false
      exact decide_eq_false (by omega)
    · show decide ((4 + cOut g * 2 ^ (g * 4 - 1) + 2) % 6 ≠ 0) = true
      exact decide_eq_true (by omega)

theorem wires_le (g b : ℕ) :
    (circuit g b).wires ≤ 7 * (g * 4) * b + 1 + (1 + 2 ^ (g * 4) * (g * 4 * (3 * (1 + 3 * b)))) +
      (2 * 2 ^ (g * 4) + 6) := by
  have hw : (circuit g b).wires = (L1 g b).wires + (L2 g b).wires + (L3 g).wires := rfl
  rw [hw, wires1]
  have := wires2 g b
  have := wires3 g
  omega

/-! ### Transfer to `Fin N` -/

/-- Reindex the inputs of a three-layer circuit. -/
def reindex {m : ℕ} {ι ι' : Type} [Fintype ι] [Fintype ι'] [DecidableEq ι']
    (C : Circuit3 m ι) (f : ι → ι') : Circuit3 m ι' where
  β₁ := C.β₁
  β₂ := C.β₂
  L₁ := pull C.L₁ f
  L₂ := C.L₂
  L₃ := C.L₃

theorem reindex_out {m : ℕ} {ι ι' : Type} [Fintype ι] [Fintype ι'] [DecidableEq ι']
    (C : Circuit3 m ι) (f : ι → ι') (y : ι' → Bool) :
    (reindex C f).out y = C.out (fun v => y (f v)) := by
  show C.L₃.eval (C.L₂.eval ((pull C.L₁ f).eval y)) () = _
  rw [pull_eval]
  rfl

theorem reindex_wires {m : ℕ} {ι ι' : Type} [Fintype ι] [Fintype ι'] [DecidableEq ι']
    (C : Circuit3 m ι) (f : ι → ι') : (reindex C f).wires = C.wires := by
  show (pull C.L₁ f).wires + C.L₂.wires + C.L₃.wires = _
  rw [pull_wires]
  rfl

end ThreeLayer

/-- **Proposition 10, exact form.**  For `g ≥ 1`, the block function with two parties, `k = 4 g`
blocks and block length `b` has a strictly layered circuit of three layers of nonzero `MOD_6`
gates with at most `7 k b + 1 + (1 + 2 ^ k · k · 3 (1 + 3 b)) + (2 · 2 ^ k + 6)` wires. -/
theorem three_layer_exact (g b : ℕ) (hg : 1 ≤ g) :
    ∃ C : Circuit3 6 (BVar 2 (g * 4) b), (∀ y, C.out y = blockFn 2 (g * 4) b y) ∧
      C.wires ≤ 7 * (g * 4) * b + 1 + (1 + 2 ^ (g * 4) * (g * 4 * (3 * (1 + 3 * b)))) +
        (2 * 2 ^ (g * 4) + 6) :=
  ⟨ThreeLayer.circuit g b, ThreeLayer.correct g b hg, ThreeLayer.wires_le g b⟩

/-- **Proposition 10.**  For every `N ≥ 2` the block function on `N` bits has a strictly layered
circuit of three layers of nonzero `MOD_6` gates with `C.wires ^ 4 ≤ 41 ^ 4 · 2 ^ 24 · N ^ 13`,
that is, with `O(N ^ (13/4))` wires. -/
theorem three_layer_bound : ∀ N ≥ 2, ∃ C : Circuit3 6 (Fin N),
    (∀ y, C.out y = blockFnN 2 N y) ∧ C.wires ^ 4 ≤ 41 ^ 4 * 2 ^ 24 * N ^ 13 := by
  intro N hN
  obtain ⟨g, hgdef⟩ : ∃ g, g = quarterBlocks N := ⟨_, rfl⟩
  obtain ⟨b, hbdef⟩ : ∃ b, b = blockLen 2 N := ⟨_, rfl⟩
  obtain ⟨L, hLdef⟩ : ∃ L, L = Nat.clog 2 N := ⟨_, rfl⟩
  have hL1 : 1 ≤ L := by
    rw [hLdef]; exact Nat.succ_le_of_lt (Nat.clog_pos (by norm_num) (by omega))
  have hg : 16 * g ≤ 9 * L + 15 := by rw [hgdef, hLdef]; unfold quarterBlocks; omega
  have hg1 : 1 ≤ g := by rw [hgdef]; unfold quarterBlocks; rw [← hLdef]; omega
  have hLN : L ≤ N := by
    rw [hLdef]; exact Nat.clog_le_of_le_pow (Nat.lt_two_pow_self).le
  have h2L : 2 ^ L ≤ 2 * N := by
    have h := Nat.pow_pred_clog_lt_self 2 (show 1 < N by omega)
    rw [← hLdef, Nat.pred_eq_sub_one] at h
    calc 2 ^ L = 2 * 2 ^ (L - 1) := by rw [← pow_succ']; congr 1; omega
      _ ≤ 2 * N := by omega
  have h3 : 3 * (g * 4 * b) ≤ N - 1 := by
    have h := Nat.mul_div_le (N - 1) ((2 + 1) * numBlocks N)
    have e : 3 * (g * 4 * b) = (2 + 1) * numBlocks N * ((N - 1) / ((2 + 1) * numBlocks N)) := by
      rw [hgdef, hbdef]
      unfold blockLen numBlocks
      ring
    rw [e]
    exact h
  have hpos : ∀ v : BVar 2 (g * 4) b, v.pos < N := fun v => Upper.pos_lt (by omega) v
  obtain ⟨C, hC, hW⟩ := three_layer_exact g b hg1
  refine ⟨ThreeLayer.reindex C (fun v => ⟨v.pos, hpos v⟩), ?_, ?_⟩
  · intro y
    rw [ThreeLayer.reindex_out, hC]
    show blockFn 2 (g * 4) b _ = blockFn 2 (quarterBlocks N * 4) (blockLen 2 N)
        (fun v => if hv : v.pos < N then y ⟨v.pos, hv⟩ else false)
    subst hgdef hbdef
    congr 1
    funext v
    rw [dite_eq_left (hpos v)]
  · rw [ThreeLayer.reindex_wires]
    -- `C.wires ≤ 41 N 2 ^ k`
    obtain ⟨X, hX⟩ : ∃ X, X = 2 ^ (g * 4) := ⟨_, rfl⟩
    rw [← hX] at hW
    have hX1 : 1 ≤ X := by rw [hX]; exact Nat.one_le_two_pow
    have hk : g * 4 ≤ 3 * N + 4 := by omega
    have hW' : C.wires ≤ 41 * N * X := by
      have e1 : X * (g * 4 * (3 * (1 + 3 * b))) = X * (3 * (g * 4)) + 3 * (X * (3 * (g * 4 * b))) :=
        by ring
      have e2 : X * (3 * (g * 4)) ≤ X * (9 * N + 12) := Nat.mul_le_mul_left _ (by omega)
      have e3 : X * (3 * (g * 4 * b)) ≤ X * N := Nat.mul_le_mul_left _ (by omega)
      have e4 : X * (9 * N + 12) + 3 * (X * N) + 2 * X ≤ 26 * N * X := by
        have : X * 12 + 2 * X ≤ X * (14 * N) := by nlinarith
        nlinarith
      have e5 : 7 * (g * 4) * b + 1 + 1 + 6 ≤ 15 * N * X := by
        have : 7 * (g * 4) * b ≤ 3 * N := by nlinarith
        nlinarith
      nlinarith
    have hX4 : X ^ 4 ≤ 2 ^ 24 * N ^ 9 := by
      calc X ^ 4 = 2 ^ (16 * g) := by rw [hX, ← pow_mul]; ring_nf
        _ ≤ 2 ^ (9 * L + 15) := Nat.pow_le_pow_right (by norm_num) hg
        _ = 2 ^ 15 * (2 ^ L) ^ 9 := by rw [← pow_mul, ← pow_add]; ring_nf
        _ ≤ 2 ^ 15 * (2 * N) ^ 9 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h2L 9)
        _ = 2 ^ 24 * N ^ 9 := by ring
    calc C.wires ^ 4 ≤ (41 * N * X) ^ 4 := Nat.pow_le_pow_left hW' 4
      _ = 41 ^ 4 * N ^ 4 * X ^ 4 := by ring
      _ ≤ 41 ^ 4 * N ^ 4 * (2 ^ 24 * N ^ 9) := Nat.mul_le_mul_left _ hX4
      _ = 41 ^ 4 * 2 ^ 24 * N ^ 13 := by ring

end DepthThree

#print axioms DepthThree.three_layer_exact
#print axioms DepthThree.three_layer_bound
