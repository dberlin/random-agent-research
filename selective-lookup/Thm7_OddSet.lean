module

public import Theorem7Statement
public import CubeCount

/-!
# Theorem 7, entropy sharpness: the odd-set message

"Send the odd set of the addresses; its support size is at most
`∑_{j ≤ B} binom(M, j) ≤ (e M / B)^B`. For this message the output is just the
parity of the indicated table bits, using unary copies and a symmetric gate.
Even a sum of single-address contributions suffices: add unit vectors modulo
two."

* `oddCircuit w`: layer 0 reads each table bit by a unary AND, layers 1 and 2
  copy it, and the symmetric output takes the parity of the copies of the bits
  in the support of `w`. At most `4 M` wires in total and no group test.
* `theorem7EntropyUpper : Theorem7EntropyUpper`.
-/

set_option autoImplicit false

@[expose] public section

namespace SelectiveLookup

open Finset
open scoped Classical BigOperators

noncomputable section

namespace Thm7

variable {b B : ℕ}

/-- An enumeration of the table indices. -/
def wordEquiv (b : ℕ) : Word b ≃ Fin (2 ^ b) := Fintype.equivFinOfCardEq (by simp)

/-- Layer 0: gate `i` is the unary AND of the `i`-th table literal. -/
def oddBottom (b B : ℕ) (i : ℕ) : BottomGate b B :=
  if h : i < 2 ^ b then ⟨true, [(Var.table ((wordEquiv b).symm ⟨i, h⟩), false)]⟩
  else ⟨true, []⟩

/-- A unary copy of gate `i` of layer `l`. -/
def copyGate (l i : ℕ) : UpperGate := ⟨[Pin.wire l i false], Rule.symmetric fun n => decide (1 ≤ n)⟩

/-- The output pins: the copies of the table bits in the support of `w`. -/
def outPins (w : Word b → ZMod 2) : List Pin :=
  ((univ.filter fun a : Word b => w a = 1).toList).map fun a => Pin.wire 2 (wordEquiv b a) false

/-- The output gate: the parity of its true pins. -/
def outGate (w : Word b → ZMod 2) : UpperGate :=
  ⟨outPins w, Rule.symmetric fun n => decide (n % 2 = 1)⟩

/-- The circuit for the message `w`. -/
def oddCircuit (w : Word b → ZMod 2) : Circuit b B 4 where
  width := fun j => if j < 3 then 2 ^ b else if j = 3 then 1 else 0
  bottom := oddBottom b B
  upper := fun j i => if j = 3 then outGate w else copyGate (j - 1) i

theorem upper_copy (w : Word b → ZMod 2) {j : ℕ} (hj : j ≠ 3) (i : ℕ) :
    (oddCircuit (B := B) w).upper j i = copyGate (j - 1) i := by simp [oddCircuit, hj]

theorem upper_out (w : Word b → ZMod 2) (i : ℕ) :
    (oddCircuit (B := B) w).upper 3 i = outGate w := by simp [oddCircuit]

theorem width_lt (w : Word b → ZMod 2) {j : ℕ} (hj : j < 3) :
    (oddCircuit (B := B) w).width j = 2 ^ b := by simp [oddCircuit, hj]

theorem oddCircuit_wf (w : Word b → ZMod 2) : (oddCircuit (B := B) w).WF := by
  refine ⟨by norm_num, by simp [oddCircuit], ?_⟩
  intro j hj1 hj4 i _ l i' neg hm
  have hj : j = 1 ∨ j = 2 ∨ j = 3 := by omega
  rcases hj with rfl | rfl | rfl
  · rw [upper_copy w (by omega)] at hm
    simp only [copyGate, List.mem_singleton, Pin.wire.injEq] at hm
    obtain ⟨rfl, rfl, -⟩ := hm
    rw [width_lt w (by omega)]
    rw [width_lt w (by omega)] at *
    refine ⟨by omega, ?_⟩
    assumption
  · rw [upper_copy w (by omega)] at hm
    simp only [copyGate, List.mem_singleton, Pin.wire.injEq] at hm
    obtain ⟨rfl, rfl, -⟩ := hm
    rw [width_lt w (by omega)] at *
    refine ⟨by omega, ?_⟩
    assumption
  · rw [upper_out] at hm
    simp only [outGate, outPins, List.mem_map, Pin.wire.injEq] at hm
    obtain ⟨a, -, rfl, rfl, -⟩ := hm
    rw [width_lt w (by omega)]
    exact ⟨by omega, (wordEquiv b a).isLt⟩

theorem oddCircuit_groupOrderLe (w : Word b → ZMod 2) (q : ℕ) :
    (oddCircuit (B := B) w).GroupOrderLe q := by
  intro j _ _ i _
  by_cases h : j = 3
  · subst h
    rw [upper_out]
    trivial
  · rw [upper_copy w h]
    trivial

/-! ## Evaluation -/

theorem copy_val (l i : ℕ) (prev : ℕ → ℕ → Bool) : (copyGate l i).val prev = prev l i := by
  unfold UpperGate.val copyGate
  cases h : prev l i <;> simp [Rule.val, Pin.val, h]

theorem val_layer0 (w : Word b → ZMod 2) (x : LookupInput b B) (a : Word b) :
    (oddCircuit (B := B) w).vals x 4 0 (wordEquiv b a) = x.1 a := by
  rw [CubeCount.vals_bottom _ x (by norm_num)]
  change (oddBottom b B (wordEquiv b a)).val x = x.1 a
  simp [oddBottom, (wordEquiv b a).isLt, BottomGate.val, Var.val]

theorem val_layer1 (w : Word b → ZMod 2) (x : LookupInput b B) (a : Word b) :
    (oddCircuit (B := B) w).vals x 4 1 (wordEquiv b a) = x.1 a := by
  rw [CubeCount.vals_of_le _ x (show 1 < 2 by omega) (show 2 ≤ 4 by omega)]
  change (oddCircuit (B := B) w).vals x (1 + 1) 1 (wordEquiv b a) = x.1 a
  rw [CubeCount.vals_succ_self _ x (by omega), upper_copy w (by omega), copy_val,
    ← CubeCount.vals_of_le _ x (show 0 < 1 by omega) (show 1 ≤ 4 by omega)]
  exact val_layer0 w x a

theorem val_layer2 (w : Word b → ZMod 2) (x : LookupInput b B) (a : Word b) :
    (oddCircuit (B := B) w).vals x 4 2 (wordEquiv b a) = x.1 a := by
  rw [CubeCount.vals_of_le _ x (show 2 < 3 by omega) (show 3 ≤ 4 by omega)]
  change (oddCircuit (B := B) w).vals x (2 + 1) 2 (wordEquiv b a) = x.1 a
  rw [CubeCount.vals_succ_self _ x (by omega), upper_copy w (by omega), copy_val,
    ← CubeCount.vals_of_le _ x (show 1 < 2 by omega) (show 2 ≤ 4 by omega)]
  exact val_layer1 w x a

theorem toList_filter_length {α : Type*} (s : Finset α) (q : α → Bool) :
    (s.toList.filter q).length = (s.filter fun a => q a = true).card := by
  have hnd : (s.toList.filter q).Nodup := (Finset.nodup_toList s).filter q
  rw [← List.toFinset_card_of_nodup hnd]
  congr 1
  ext a
  simp

theorem eval_oddCircuit (w : Word b → ZMod 2) (x : LookupInput b B) :
    (oddCircuit (B := B) w).eval x =
      decide ((univ.filter fun a : Word b => w a = 1 ∧ x.1 a = true).card % 2 = 1) := by
  change (oddCircuit (B := B) w).vals x (3 + 1) 3 0 = _
  rw [CubeCount.vals_succ_self _ x (by omega), upper_out]
  change decide ((univ.filter fun j : Fin (outPins w).length =>
    ((outPins w).get j).val ((oddCircuit (B := B) w).vals x 3) = true).card % 2 = 1) = _
  congr 2
  rw [CubeCount.card_filter_get (outPins w) (Pin.val ((oddCircuit (B := B) w).vals x 3)),
    outPins, List.filter_map, List.length_map]
  have h2 : ((Pin.val ((oddCircuit (B := B) w).vals x 3)) ∘
      fun a : Word b => Pin.wire 2 (wordEquiv b a) false) = fun a => x.1 a := by
    funext a
    simp only [Function.comp, Pin.val, Bool.bne_false]
    rw [← CubeCount.vals_of_le _ x (show 2 < 3 by omega) (show 3 ≤ 4 by omega)]
    exact val_layer2 w x a
  rw [h2, toList_filter_length, filter_filter]

/-! ## Parity of the lookups -/

theorem tableSign_parity (n : ℕ) : tableSign (decide (n % 2 = 1)) = (-1) ^ n := by
  rcases Nat.even_or_odd n with h | h
  · have h' : n % 2 = 0 := Nat.even_iff.mp h
    simp [tableSign, h', h.neg_one_pow]
  · have h' : n % 2 = 1 := Nat.odd_iff.mp h
    simp [tableSign, h', h.neg_one_pow]

theorem prod_tableSign (s : Finset (Word b)) (Y : Word b → Bool) :
    ∏ a ∈ s, tableSign (Y a) = (-1) ^ (s.filter fun a => Y a = true).card := by
  rw [← prod_filter_mul_prod_filter_not s (fun a => Y a = true)]
  have h1 : ∏ a ∈ s.filter (fun a => Y a = true), tableSign (Y a) =
      ∏ _a ∈ s.filter (fun a => Y a = true), (-1 : ℝ) :=
    prod_congr rfl fun a ha => by simp [tableSign, (mem_filter.1 ha).2]
  have h2 : ∏ a ∈ s.filter (fun a => ¬ Y a = true), tableSign (Y a) = 1 :=
    prod_eq_one fun a ha => by simp [tableSign, (mem_filter.1 ha).2]
  rw [h1, h2, prod_const, mul_one]

theorem oddEnc_apply (X : Fin B → Word b) (a : Word b) :
    oddEnc X a = ((univ.filter fun i => X i = a).card : ZMod 2) := by
  unfold oddEnc
  rw [Finset.sum_apply]
  simp only [Pi.single_apply]
  rw [sum_boole]
  simp [eq_comm]

theorem tableSign_pow (c : Bool) (n : ℕ) :
    tableSign c ^ n = if (n : ZMod 2) = 1 then tableSign c else 1 := by
  simp only [ZMod.natCast_eq_one_iff_odd]
  rcases Nat.even_or_odd n with h | h
  · have hn : ¬ Odd n := Nat.not_odd_iff_even.mpr h
    obtain ⟨k, rfl⟩ := h
    cases c <;> simp [tableSign, ← two_mul, pow_mul]
  · obtain ⟨k, rfl⟩ := h
    cases c <;> simp [tableSign, pow_succ, pow_mul]

theorem lookup_eq_odd (X : Fin B → Word b) (Y : Word b → Bool) :
    ∏ i, tableSign (Y (X i)) = ∏ a ∈ univ.filter (fun a => oddEnc X a = 1), tableSign (Y a) := by
  rw [← prod_fiberwise univ X (fun i => tableSign (Y (X i)))]
  rw [prod_filter]
  refine prod_congr rfl fun a _ => ?_
  have h : ∏ i ∈ univ.filter (fun i => X i = a), tableSign (Y (X i)) =
      tableSign (Y a) ^ (univ.filter fun i => X i = a).card := by
    rw [← prod_const]
    exact prod_congr rfl fun i hi => by rw [(mem_filter.1 hi).2]
  rw [h, tableSign_pow, oddEnc_apply]

theorem sign_oddCircuit (x : LookupInput b B) :
    tableSign ((oddCircuit (B := B) (oddEnc x.2)).eval x) = ∏ i, tableSign (x.1 (x.2 i)) := by
  rw [eval_oddCircuit, tableSign_parity, lookup_eq_odd, prod_tableSign, filter_filter]

theorem selCorr_odd :
    selCorr (oddEnc (b := b) (B := B)) (fun _ => (0 : Word b → ZMod 2))
      (fun w => oddCircuit (B := B) w) = 1 := by
  unfold selCorr
  have h (x : LookupInput b B) :
      tableSign ((oddCircuit (B := B) (oddEnc x.2 + 0)).eval x) * ∏ i, tableSign (x.1 (x.2 i)) =
        1 := by
    rw [add_zero, sign_oddCircuit, ← sq]
    rw [← prod_pow]
    exact prod_eq_one fun i _ => by cases x.1 (x.2 i) <;> simp [tableSign]
  simp only [h, Fintype.expect_const, abs_one]

/-! ## Wires -/

theorem outPins_filter_nil (w : Word b → ZMod 2) (P : Pin → Bool)
    (hP : ∀ i, P (Pin.wire 2 i false) = false) : (outPins w).filter P = [] := by
  rw [List.filter_eq_nil_iff]
  intro p hp
  simp only [outPins, List.mem_map] at hp
  obtain ⟨a, -, rfl⟩ := hp
  simp [hP]

theorem outPins_filter_le (w : Word b → ZMod 2) (P : Pin → Bool) :
    ((outPins w).filter P).length ≤ 2 ^ b := by
  refine (List.length_filter_le _ _).trans ?_
  rw [outPins, List.length_map, Finset.length_toList]
  exact (card_filter_le _ _).trans (by simp)

theorem copy_filter_sum (w : Word b → ZMod 2) {j : ℕ} (hj : j ≠ 3) (n : ℕ) (P : Pin → Bool)
    (c : Bool) (hP : ∀ i, P (Pin.wire (j - 1) i false) = c) :
    (∑ i ∈ range n, (((oddCircuit (B := B) w).upper j i).pins.filter P).length) =
      if c = true then n else 0 := by
  simp only [upper_copy w hj, copyGate, List.filter_cons, List.filter_nil, hP]
  cases c <;> simp

theorem outWires_oddCircuit (w : Word b → ZMod 2) (l : ℕ) :
    (oddCircuit (B := B) w).outWires l ≤ 2 ^ b := by
  unfold Circuit.outWires
  have hr : (range 4).filter (1 ≤ ·) = {1, 2, 3} := by decide
  rw [hr, sum_insert (by decide), sum_insert (by decide), sum_singleton,
    width_lt w (show 1 < 3 by omega), width_lt w (show 2 < 3 by omega),
    copy_filter_sum w (j := 1) (by omega) _ _ (1 - 1 == l) (fun _ => rfl),
    copy_filter_sum w (j := 2) (by omega) _ _ (2 - 1 == l) (fun _ => rfl)]
  have h3 : (oddCircuit (B := B) w).width 3 = 1 := by simp [oddCircuit]
  rw [h3, sum_range_one, upper_out]
  simp only [outGate]
  by_cases h2 : l = 2
  · subst h2
    have := outPins_filter_le w (fun p => match p with
      | Pin.wire l' _ _ => l' == 2
      | Pin.const _ => false)
    simp only [show (1 - 1 == 2) = false by decide, show (2 - 1 == 2) = false by decide,
      Bool.false_eq_true, ↓reduceIte, zero_add]
    exact this
  · rw [outPins_filter_nil w _ (fun _ => by simpa using Ne.symm h2), List.length_nil, add_zero]
    by_cases h0 : l = 0
    · subst h0
      simp
    · by_cases h1 : l = 1
      · subst h1
        simp
      · have e0 : (1 - 1 == l) = false := by simpa using Ne.symm h0
        have e1 : (2 - 1 == l) = false := by simpa using Ne.symm h1
        rw [e0, e1]
        simp

theorem literalPins_oddCircuit (w : Word b → ZMod 2) :
    literalPins (oddCircuit (B := B) w) = 2 ^ b := by
  unfold literalPins
  rw [width_lt w (show 0 < 3 by omega)]
  have h : ∀ i ∈ range (2 ^ b), ((oddCircuit (B := B) w).bottom i).lits.length = 1 := by
    intro i hi
    change (oddBottom b B i).lits.length = 1
    simp [oddBottom, mem_range.1 hi]
  rw [sum_congr rfl h, sum_const, card_range, smul_eq_mul, mul_one]

theorem totalWires_oddCircuit (w : Word b → ZMod 2) :
    (totalWires (oddCircuit (B := B) w) : ℝ) ≤ 4 * 2 ^ b := by
  unfold totalWires
  rw [literalPins_oddCircuit]
  have h3 : ∑ l ∈ range (4 - 1), (oddCircuit (B := B) w).outWires l ≤
      ∑ _l ∈ range (4 - 1), 2 ^ b :=
    sum_le_sum fun l _ => outWires_oddCircuit w l
  rw [sum_const, card_range, smul_eq_mul] at h3
  have h4 : 2 ^ b + ∑ l ∈ range (4 - 1), (oddCircuit (B := B) w).outWires l ≤ 4 * 2 ^ b := by
    omega
  exact_mod_cast h4

/-! ## Entropy -/

/-- Shannon entropy is at most the logarithm of the support size. -/
theorem entropy_le_log_card {α : Type*} (S : Finset α) (p : α → ℝ) (hp : ∀ a ∈ S, 0 ≤ p a)
    (hsum : ∑ a ∈ S, p a = 1) :
    ∑ a ∈ S, -(p a) * Real.logb 2 (p a) ≤ Real.logb 2 S.card := by
  have hSpos : 0 < S.card := by
    rcases S.eq_empty_or_nonempty with h | h
    · simp [h] at hsum
    · exact h.card_pos
  have hn : (0 : ℝ) < S.card := by exact_mod_cast hSpos
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have key : ∀ a ∈ S, -(p a) * Real.log (p a) - p a * Real.log S.card ≤ 1 / S.card - p a := by
    intro a ha
    rcases (hp a ha).eq_or_lt with h0 | hpos
    · rw [← h0]; simp
    · have h1 := Real.log_le_sub_one_of_pos (show 0 < 1 / (p a * S.card) by positivity)
      have h2 : Real.log (1 / (p a * S.card)) = -Real.log (p a) - Real.log S.card := by
        rw [one_div, Real.log_inv, Real.log_mul hpos.ne' hn.ne']; ring
      have h3 : p a * (1 / (p a * S.card) - 1) = 1 / S.card - p a := by
        field_simp
      nlinarith [mul_le_mul_of_nonneg_left h1 hpos.le]
  have hs := sum_le_sum key
  rw [sum_sub_distrib, sum_sub_distrib, ← sum_mul, hsum, sum_const, nsmul_eq_mul] at hs
  have hs' : ∑ a ∈ S, -(p a) * Real.log (p a) ≤ Real.log S.card := by
    rw [mul_one_div_cancel hn.ne', one_mul] at hs
    linarith
  have e : ∑ a ∈ S, -(p a) * Real.logb 2 (p a) = (∑ a ∈ S, -(p a) * Real.log (p a)) / Real.log 2 := by
    rw [sum_div]
    refine sum_congr rfl fun a _ => ?_
    rw [Real.logb]; ring
  rw [e, Real.logb]
  exact div_le_div_of_nonneg_right hs' hlog2.le

/-- `∑_{j ≤ B} binom(M, j) ≤ (e M / B)^B` for `1 ≤ B ≤ M`. -/
theorem sum_choose_le (M B : ℕ) (hB : 1 ≤ B) (hBM : B ≤ M) :
    (∑ j ∈ range (B + 1), (M.choose j : ℝ)) ≤ (Real.exp 1 * M / B) ^ B := by
  have hB0 : (0 : ℝ) < B := by exact_mod_cast hB
  have hM0 : (0 : ℝ) < M := by exact_mod_cast (lt_of_lt_of_le hB hBM)
  set x : ℝ := B / M with hx
  have hx0 : 0 < x := by positivity
  have hx1 : x ≤ 1 := by rw [hx, div_le_one hM0]; exact_mod_cast hBM
  have h1 : ∀ j ∈ range (B + 1), (M.choose j : ℝ) * x ^ B ≤ (M.choose j : ℝ) * x ^ j := by
    intro j hj
    exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hx0.le hx1
      (Nat.lt_succ_iff.mp (mem_range.mp hj))) (Nat.cast_nonneg _)
  have h2 : ∑ j ∈ range (B + 1), (M.choose j : ℝ) * x ^ j ≤
      ∑ j ∈ range (M + 1), (M.choose j : ℝ) * x ^ j :=
    sum_le_sum_of_subset_of_nonneg (range_subset_range.mpr (by omega))
      fun _ _ _ => by positivity
  have h3 : ∑ j ∈ range (M + 1), (M.choose j : ℝ) * x ^ j = (1 + x) ^ M := by
    rw [show (1 + x) = x + 1 by ring, add_pow]
    refine sum_congr rfl fun j _ => ?_
    rw [one_pow, mul_one, mul_comm]
  have h4 : (1 + x) ^ M ≤ Real.exp B := by
    calc (1 + x) ^ M ≤ Real.exp x ^ M := by
          refine pow_le_pow_left₀ (by positivity) ?_ M
          linarith [Real.add_one_le_exp x]
      _ = Real.exp B := by
          rw [← Real.exp_nat_mul, hx]; congr 1; field_simp
  have h5 : (∑ j ∈ range (B + 1), (M.choose j : ℝ)) * x ^ B ≤ Real.exp B := by
    rw [sum_mul]
    exact (sum_le_sum h1).trans (h2.trans (h3 ▸ h4))
  have hxB : 0 < x ^ B := pow_pos hx0 B
  rw [← le_div_iff₀ hxB] at h5
  refine h5.trans (le_of_eq ?_)
  rw [hx, div_pow, div_div_eq_mul_div, ← Real.exp_one_pow, div_pow (Real.exp 1 * M), mul_pow]

/-- The values of the odd-set message are indicators of sets of at most `B` words. -/
theorem card_image_oddEnc_le [DecidableEq (Word b → ZMod 2)] (hB : 1 ≤ B) (hBM : B ≤ 2 ^ b) :
    ((univ : Finset (LookupInput b B)).image (fun x => oddEnc x.2 + (0 : Word b → ZMod 2))).card
      ≤ (Real.exp 1 * 2 ^ b / B) ^ B := by
  set T : Finset (Word b) → (Word b → ZMod 2) := fun s a => if a ∈ s then 1 else 0 with hT
  have hsub : (univ : Finset (LookupInput b B)).image (fun x => oddEnc x.2 + 0) ⊆
      ((range (B + 1)).biUnion fun j => powersetCard j (univ : Finset (Word b))).image T := by
    intro w hw
    obtain ⟨x, -, rfl⟩ := mem_image.1 hw
    refine mem_image.2 ⟨univ.filter fun a => oddEnc x.2 a = 1, ?_, ?_⟩
    · refine mem_biUnion.2 ⟨(univ.filter fun a => oddEnc x.2 a = 1).card, ?_, ?_⟩
      · refine mem_range.2 (Nat.lt_succ_of_le ?_)
        have hs : (univ.filter fun a => oddEnc x.2 a = 1) ⊆ univ.image x.2 := by
          intro a ha
          by_contra hn
          have h0 : (univ.filter fun i => x.2 i = a) = ∅ := by
            ext i; simp only [mem_filter, mem_univ, true_and, notMem_empty, iff_false]
            intro hi; exact hn (mem_image.2 ⟨i, mem_univ _, hi⟩)
          have := (mem_filter.1 ha).2
          rw [oddEnc_apply, h0] at this
          simp at this
        exact (card_le_card hs).trans (card_image_le.trans (by simp))
      · exact mem_powersetCard.2 ⟨subset_univ _, rfl⟩
    · funext a
      simp only [hT, mem_filter, mem_univ, true_and, add_zero]
      by_cases h : oddEnc x.2 a = 1
      · simp [h]
      · simp only [h, ↓reduceIte]
        generalize oddEnc x.2 a = z at h ⊢
        revert z
        decide
  have h1 := card_le_card hsub
  have h2 := card_image_le (s := (range (B + 1)).biUnion fun j =>
    powersetCard j (univ : Finset (Word b))) (f := T)
  have h3 := card_biUnion_le (s := range (B + 1))
    (t := fun j => powersetCard j (univ : Finset (Word b)))
  simp only [card_powersetCard, card_univ] at h3
  have hcard : Fintype.card (Word b) = 2 ^ b := by simp
  rw [hcard] at h3
  have h4 : (((univ : Finset (LookupInput b B)).image (fun x => oddEnc x.2 + 0)).card : ℝ) ≤
      ∑ j ∈ range (B + 1), ((2 ^ b).choose j : ℝ) := by
    have := h1.trans (h2.trans h3)
    exact_mod_cast this
  refine h4.trans ?_
  have := sum_choose_le (2 ^ b) B hB hBM
  push_cast at this
  exact this

/-- The message entropy is at most the logarithm of the number of messages. -/
theorem msgEntropy_le_log_card {G : Type*} [AddCommGroup G] (u : (Fin B → Word b) → G)
    (v : (Word b → Bool) → G) :
    msgEntropy u v ≤
      Real.logb 2 ((univ : Finset (LookupInput b B)).image (fun x => u x.2 + v x.1)).card := by
  unfold msgEntropy
  refine entropy_le_log_card _ _ (fun w _ => expect_nonneg fun x _ => ?_) ?_
  · split_ifs <;> norm_num
  · unfold prob
    rw [← expect_sum_comm]
    have h (x : LookupInput b B) :
        ∑ w ∈ (univ : Finset (LookupInput b B)).image (fun x => u x.2 + v x.1),
          (if u x.2 + v x.1 = w then (1 : ℝ) else 0) = 1 := by
      rw [sum_ite_eq]
      exact ite_eq_left_of_eq_true _ _ (eq_true (mem_image_of_mem (fun x => u x.2 + v x.1)
        (mem_univ x)))
    simp only [h, Fintype.expect_const]

theorem logb_card_oddEnc_le [DecidableEq (Word b → ZMod 2)] (hB : 1 ≤ B) (hBM : B ≤ 2 ^ b) :
    Real.logb 2 ((univ : Finset (LookupInput b B)).image
        (fun x => oddEnc x.2 + (0 : Word b → ZMod 2))).card ≤
      B * Real.logb 2 (Real.exp 1 * 2 ^ b / B) := by
  have hS0 : (0 : ℝ) <
      ((univ : Finset (LookupInput b B)).image (fun x => oddEnc x.2 + (0 : Word b → ZMod 2))).card := by
    have : ((univ : Finset (LookupInput b B)).image
        (fun x => oddEnc x.2 + (0 : Word b → ZMod 2))).Nonempty := univ_nonempty.image _
    exact_mod_cast this.card_pos
  have hc := card_image_oddEnc_le (B := B) hB hBM
  calc _ ≤ Real.logb 2 ((Real.exp 1 * 2 ^ b / B) ^ B) :=
        Real.logb_le_logb_of_le (by norm_num) hS0 hc
    _ = B * Real.logb 2 (Real.exp 1 * 2 ^ b / B) := by
        rw [Real.logb_pow]

/-- The same for any decidable equality on the messages. -/
theorem msgEntropy_le_log_card' {G : Type*} [AddCommGroup G] [DecidableEq G]
    (u : (Fin B → Word b) → G) (v : (Word b → Bool) → G) :
    msgEntropy u v ≤
      Real.logb 2 ((univ : Finset (LookupInput b B)).image (fun x => u x.2 + v x.1)).card := by
  have h : (univ : Finset (LookupInput b B)).image (fun x => u x.2 + v x.1) =
      @Finset.image _ _ (fun a b => Classical.propDecidable (a = b)) (fun x : LookupInput b B => u x.2 + v x.1)
        univ := by
    ext w
    simp only [mem_image]
  rw [h]
  exact msgEntropy_le_log_card u v

theorem msgEntropy_odd_le (hB : 1 ≤ B) (hBM : B ≤ 2 ^ b) :
    msgEntropy (oddEnc (b := b) (B := B)) (fun _ => (0 : Word b → ZMod 2)) ≤
      B * Real.logb 2 (Real.exp 1 * 2 ^ b / B) :=
  (msgEntropy_le_log_card' _ _).trans (logb_card_oddEnc_le hB hBM)

end Thm7

open Thm7

/-- **Entropy sharpness** (paper, "Entropy and sharpness"). -/
theorem theorem7EntropyUpper : Theorem7EntropyUpper := by
  intro b B hB hBM
  refine ⟨fun w => oddCircuit (B := B) w, fun w => ⟨oddCircuit_wf w,
    fun q _ => oddCircuit_groupOrderLe w q, totalWires_oddCircuit w⟩, selCorr_odd,
    msgEntropy_odd_le hB hBM⟩

end

end SelectiveLookup
