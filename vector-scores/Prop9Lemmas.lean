module

public import Mathlib

@[expose] public section

namespace VectorScores.Prop9

open Finset

/-- A binomial coefficient at a power of two is odd exactly when that binary digit is set. -/
theorem choose_two_pow_odd (W e : ℕ) : (W.choose (2 ^ e)) % 2 = 1 ↔ W.testBit e = true := by
  induction e generalizing W with
  | zero => simp
  | succ e ih =>
    have h := Choose.choose_modEq_choose_mod_mul_choose_div_nat (n := W) (k := 2 ^ (e + 1)) (p := 2)
    have h2 : 2 ^ (e + 1) % 2 = 0 := by simp [pow_succ]
    have h3 : 2 ^ (e + 1) / 2 = 2 ^ e := by simp [pow_succ]
    rw [h2, h3, Nat.choose_zero_right, one_mul, Nat.ModEq] at h
    rw [Nat.testBit_succ, ← ih, h]

private theorem subset_tests_aux {α : Type} [DecidableEq α] (a : α → Bool) (S : Finset α)
    (hS : S.Nonempty) :
    ∀ r : ZMod 3,
      (∑ J ∈ S.powerset,
        if (∑ q ∈ J, (if a q then (1 : ZMod 3) else 0)) = r then (1 : ZMod 2) else 0) =
      if (∀ q ∈ S, a q = true) then (if r = 2 * (S.card : ZMod 3) then 0 else 1) else 0 := by
  induction hS using Finset.Nonempty.cons_induction with
  | singleton x =>
    intro r
    have hp : ({x} : Finset α) = insert x ∅ := rfl
    rw [hp, Finset.sum_powerset_insert (Finset.notMem_empty x)]
    simp only [Finset.powerset_empty, Finset.sum_singleton, Finset.sum_empty,
      insert_empty_eq, Finset.card_singleton, Finset.mem_singleton, forall_eq, Nat.cast_one]
    generalize a x = b
    have H : ∀ (r : ZMod 3) (b : Bool),
        ((if 0 = r then (1 : ZMod 2) else 0) +
          if (if b = true then (1 : ZMod 3) else 0) = r then 1 else 0) =
        if b = true then if r = 2 * 1 then 0 else 1 else 0 := by decide
    convert H r b
    congr!
  | cons x S hx hS ih =>
    intro r
    rw [Finset.cons_eq_insert, Finset.sum_powerset_insert hx, Finset.card_insert_of_notMem hx]
    have key : ∀ t ∈ S.powerset,
        (if (∑ q ∈ insert x t, (if a q then (1 : ZMod 3) else 0)) = r
          then (1 : ZMod 2) else 0) =
        if (∑ q ∈ t, (if a q then (1 : ZMod 3) else 0)) = r - (if a x then 1 else 0)
          then (1 : ZMod 2) else 0 := by
      intro t ht
      have hxt : x ∉ t := fun h => hx (Finset.mem_powerset.mp ht h)
      rw [Finset.sum_insert hxt]
      simp only [eq_sub_iff_add_eq']
    rw [Finset.sum_congr rfl key, ih r, ih (r - _)]
    simp only [Finset.forall_mem_insert, Nat.cast_add, Nat.cast_one]
    cases hax : a x
    · simp [CharTwo.add_self_eq_zero]
    · by_cases hall : ∀ q ∈ S, a q = true
      · have hi : ∀ y z : ZMod 2, (if (∀ q ∈ S, a q = true) then y else z) = y :=
          fun y z => ite_eq_left_of_eq_true y z (eq_true hall)
        simp only [true_and, hi]
        clear key ih hi
        generalize (S.card : ZMod 3) = c
        revert r c
        decide
      · simp [hall]

/-- A product of bits as a parity of modulo-three subset-sum tests. -/
theorem prod_eq_subset_tests {α : Type} [DecidableEq α] (S : Finset α) (hS : S.Nonempty)
    (a : α → Bool) :
    (((S.powerset.filter fun J =>
        (∑ q ∈ J, (if a q then (1 : ZMod 3) else 0)) = 2 * (S.card : ZMod 3) + 1).card : ℕ) :
          ZMod 2) =
      if (∀ q ∈ S, a q = true) then 1 else 0 := by
  rw [Finset.natCast_card_filter, subset_tests_aux a S hS]
  simp

private theorem sum_mul_le (N K M : ℕ) (hM : 1 ≤ M) :
    (∑ i ∈ range (K + 1), N.choose i * 3 ^ i) * M ^ N ≤ (3 * M) ^ K * (M + 1) ^ N := by
  have hexp : (M + 1) ^ N = ∑ m ∈ range (N + 1), M ^ (N - m) * N.choose m := by
    rw [add_comm, add_pow]; simp
  rw [hexp, Finset.sum_mul, Finset.mul_sum]
  refine le_trans (Finset.sum_le_sum
    (g := fun i => (3 * M) ^ K * (M ^ (N - i) * N.choose i)) ?_)
    (Finset.sum_le_sum_of_ne_zero ?_)
  · intro i hi
    have hiK : i ≤ K := by rw [mem_range] at hi; omega
    by_cases hiN : i ≤ N
    · have h0 : M ^ N = M ^ i * M ^ (N - i) := by rw [← pow_add]; congr 1; omega
      have h1 : 3 ^ i * M ^ i ≤ (3 * M) ^ K := by
        rw [← mul_pow]; exact Nat.pow_le_pow_right (by omega) hiK
      calc N.choose i * 3 ^ i * M ^ N = (3 ^ i * M ^ i) * (M ^ (N - i) * N.choose i) := by
            rw [h0]; ring
        _ ≤ _ := Nat.mul_le_mul_right _ h1
    · simp [Nat.choose_eq_zero_of_lt (not_le.mp hiN)]
  · intro i _ hne
    rw [mem_range]
    by_contra h
    exact hne (by simp [Nat.choose_eq_zero_of_lt (by omega : N < i)])

private theorem succ_pow_le (M : ℕ) (hM : 1 ≤ M) : (M + 1) ^ M ≤ 3 * M ^ M := by
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  have h1 : (1 + 1 / (M : ℝ)) ^ M ≤ Real.exp 1 := by
    calc (1 + 1 / (M : ℝ)) ^ M ≤ (Real.exp (1 / (M : ℝ))) ^ M := by
          gcongr; linarith [Real.add_one_le_exp (1 / (M : ℝ))]
      _ = Real.exp 1 := by rw [← Real.exp_nat_mul]; congr 1; field_simp
  have h2 : ((M : ℝ) + 1) ^ M = (M : ℝ) ^ M * (1 + 1 / (M : ℝ)) ^ M := by
    rw [← mul_pow]; congr 1; field_simp
  have h3 : ((M : ℝ) + 1) ^ M ≤ 3 * (M : ℝ) ^ M := by
    rw [h2, mul_comm 3]
    gcongr
    linarith [Real.exp_one_lt_d9]
  exact_mod_cast h3

private theorem nine_le (m : ℕ) : 9 * 2 ^ (2 * m + 3) ≤ 12 ^ 2 ^ (m + 1) := by
  induction m with
  | zero => norm_num
  | succ m ih =>
    have h4 : 4 ≤ 12 ^ 2 ^ (m + 1) :=
      le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) Nat.one_le_two_pow : 12 ^ 1 ≤ _)
    calc 9 * 2 ^ (2 * (m + 1) + 3) = 4 * (9 * 2 ^ (2 * m + 3)) := by ring
      _ ≤ 12 ^ 2 ^ (m + 1) * 12 ^ 2 ^ (m + 1) := Nat.mul_le_mul h4 ih
      _ = 12 ^ 2 ^ (m + 1 + 1) := by rw [← pow_add]; congr 1; ring

/-- The number of middle gates per score. -/
theorem gate_count_bound {p j n k : ℕ} (hj : 1 ≤ j) (hjp : j ≤ p)
    (hn : n ≤ (2 ^ p - 1) * 2 ^ j) (hk : k ≤ 2 ^ (p - j + 1)) :
    ∑ i ∈ range (k + 1), n.choose i * 3 ^ i ≤ 12 ^ 2 ^ p := by
  have hn' : n ≤ 2 ^ (p + j) := by
    refine hn.trans ?_
    rw [pow_add]
    exact Nat.mul_le_mul_right _ (Nat.sub_le _ _)
  generalize hK : 2 ^ (p - j + 1) = K at hk
  have hmono : ∑ i ∈ range (k + 1), n.choose i * 3 ^ i ≤
      ∑ i ∈ range (K + 1), (2 ^ (p + j)).choose i * 3 ^ i := by
    refine le_trans (Finset.sum_le_sum fun i _ =>
      Nat.mul_le_mul_right _ (Nat.choose_le_choose i hn'))
      (Finset.sum_le_sum_of_subset (by intro i; simp only [mem_range]; omega))
  refine hmono.trans ?_
  rcases Nat.eq_or_lt_of_le hj with h1 | h2
  · subst h1
    have h := sum_mul_le (2 ^ (p + 1)) K 1 le_rfl
    simp only [one_pow, mul_one] at h
    have hKp : K = 2 ^ p := by rw [← hK]; congr 1; omega
    rw [hKp] at h ⊢
    have h4 : (1 + 1) ^ 2 ^ (p + 1) = 4 ^ 2 ^ p := by
      rw [show 2 ^ (p + 1) = 2 * 2 ^ p by ring, pow_mul]; norm_num
    calc _ ≤ 3 ^ 2 ^ p * (1 + 1) ^ 2 ^ (p + 1) := h
      _ = 12 ^ 2 ^ p := by rw [h4, ← mul_pow]; norm_num
  · obtain ⟨m, rfl⟩ : ∃ m, j = m + 2 := ⟨j - 2, by omega⟩
    obtain ⟨M, hM⟩ : ∃ M, M = 2 ^ (2 * m + 3) := ⟨_, rfl⟩
    have hKM : 2 ^ (p + (m + 2)) = K * M := by
      rw [← hK, hM, ← pow_add]; congr 1; omega
    have hM1 : 1 ≤ M := by rw [hM]; exact Nat.one_le_two_pow
    have h := sum_mul_le (K * M) K M hM1
    have h5 : (M + 1) ^ (K * M) ≤ 3 ^ K * M ^ (K * M) := by
      rw [mul_comm K M, pow_mul, pow_mul, ← mul_pow]
      exact Nat.pow_le_pow_left (succ_pow_le M hM1) K
    have h9 : 3 * M * 3 = 9 * M := by ring
    have h6 : (∑ i ∈ range (K + 1), (K * M).choose i * 3 ^ i) * M ^ (K * M) ≤
        (9 * M) ^ K * M ^ (K * M) := by
      calc _ ≤ (3 * M) ^ K * (M + 1) ^ (K * M) := h
        _ ≤ (3 * M) ^ K * (3 ^ K * M ^ (K * M)) := Nat.mul_le_mul_left _ h5
        _ = (9 * M) ^ K * M ^ (K * M) := by rw [← mul_assoc, ← mul_pow, h9]
    have h7 := Nat.le_of_mul_le_mul_right h6 (by positivity)
    rw [hKM]
    refine h7.trans ?_
    calc (9 * M) ^ K ≤ (12 ^ 2 ^ (m + 1)) ^ K := by
          rw [hM]; exact Nat.pow_le_pow_left (nine_le m) K
      _ = 12 ^ 2 ^ p := by rw [← pow_mul, ← hK, ← pow_add]; congr 2; omega

/-- One merging step of the decoder: the quotient of the parent weight at scale `2^e` is
determined by the sum of the child quotients at scale `2^(e+1)` and two binary digits. -/
theorem merge_step {Wa Wb Wa' Wb' e : ℕ}
    (hs : Wa / 2 ^ (e + 1) + Wb / 2 ^ (e + 1) = Wa' / 2 ^ (e + 1) + Wb' / 2 ^ (e + 1))
    (h0 : (Wa + Wb).testBit e = (Wa' + Wb').testBit e)
    (h1 : (Wa + Wb).testBit (e + 1) = (Wa' + Wb').testBit (e + 1)) :
    (Wa + Wb) / 2 ^ e = (Wa' + Wb') / 2 ^ e := by
  have key : ∀ X Y : ℕ, 2 * (X / 2 ^ (e + 1) + Y / 2 ^ (e + 1)) ≤ (X + Y) / 2 ^ e ∧
      (X + Y) / 2 ^ e ≤ 2 * (X / 2 ^ (e + 1) + Y / 2 ^ (e + 1)) + 3 := by
    intro X Y
    have hu : 0 < 2 ^ e := by positivity
    have hX := Nat.div_add_mod X (2 ^ (e + 1))
    have hY := Nat.div_add_mod Y (2 ^ (e + 1))
    have hXl := Nat.mod_lt X (show 0 < 2 ^ (e + 1) by positivity)
    have hYl := Nat.mod_lt Y (show 0 < 2 ^ (e + 1) by positivity)
    generalize X / 2 ^ (e + 1) = A at *
    generalize Y / 2 ^ (e + 1) = B at *
    generalize X % 2 ^ (e + 1) = ra at *
    generalize Y % 2 ^ (e + 1) = rb at *
    rw [pow_succ] at hX hY hXl hYl
    generalize 2 ^ e = u at *
    constructor
    · rw [Nat.le_div_iff_mul_le hu]; nlinarith
    · rw [← Nat.lt_succ_iff, Nat.div_lt_iff_lt_mul hu]; nlinarith
  have hd : ∀ X : ℕ, X / 2 ^ (e + 1) = X / 2 ^ e / 2 := by
    intro X; rw [pow_succ, Nat.div_div_eq_div_mul]
  rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq,
    decide_eq_decide] at h0 h1
  rw [hd (Wa + Wb), hd (Wa' + Wb')] at h1
  have k1 := key Wa Wb
  have k2 := key Wa' Wb'
  rw [hs] at k1
  generalize (Wa + Wb) / 2 ^ e = q at *
  generalize (Wa' + Wb') / 2 ^ e = q' at *
  omega

end VectorScores.Prop9
