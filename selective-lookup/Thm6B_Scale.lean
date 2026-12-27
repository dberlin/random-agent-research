module

public import Thm6B_Expand
public import PathMoment
public import Thm6_Tail

/-!
# Theorem 6, linear layers: the second parity layer at one scale

At the scale `j` the layer has `G` gates; each gate is a list of `K` positions of the
first layer, drawn uniformly with replacement (`h : Fin K → Fin v`), and computes the
parity of the first-layer values at these positions, with multiplicity (`odd2`).
For a first-layer vector of weight `w` the mean sign of a gate is `(1 - 2w/v)^K`
(`sum_sign_odd2`), at most `e^{-1} < 3/8` when `2jK = v` and `j ≤ w ≤ 2j ≤ v/2`.
Hoeffding and a union bound over all vectors of weight at most `2j` give a choice of
gates under which at least `G/8` gates are odd for every vector of weight in `[j, 2j]`
(`stage2`, `stage2_pow`).
-/

set_option autoImplicit false

@[expose] public section

namespace SelectiveLookup

namespace Thm6B

open Finset

noncomputable section

theorem sign_parity {ι : Type} (s : Finset ι) (P : ι → Prop) [DecidablePred P] :
    tableSign (decide ((s.filter P).card % 2 = 1)) = ∏ k ∈ s, if P k then (-1 : ℝ) else 1 := by
  rw [← prod_filter, prod_const]
  rcases Nat.even_or_odd (s.filter P).card with h | h
  · rw [h.neg_one_pow, Nat.even_iff.mp h]
    simp [tableSign]
  · rw [h.neg_one_pow, Nat.odd_iff.mp h]
    simp [tableSign]

theorem sum_tableSign {ι : Type} [Fintype ι] (f : ι → Bool) :
    (∑ i, tableSign (f i)) = (Fintype.card ι : ℝ) - 2 * wt f := by
  have h := card_filter_add_card_filter_not (s := (univ : Finset ι)) (fun i => f i = true)
  rw [card_univ] at h
  have e : (∑ i, tableSign (f i)) = ∑ i, if f i = true then (-1 : ℝ) else 1 := by
    refine sum_congr rfl fun i _ => ?_
    unfold tableSign
    rfl
  rw [e, sum_ite, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul]
  have h' : ((univ.filter fun i => ¬ f i = true).card : ℝ) =
      Fintype.card ι - (univ.filter fun i => f i = true).card := by
    rw [← h]
    push_cast
    ring
  rw [h']
  unfold wt
  ring

variable {v K : ℕ}

/-- A second-layer gate: the parity of the first-layer values at the positions `h k`. -/
def odd2 (h : Fin K → Fin v) (z : Fin v → Bool) : Bool :=
  decide ((univ.filter fun k => z (h k) = true).card % 2 = 1)

theorem sign_odd2 (h : Fin K → Fin v) (z : Fin v → Bool) :
    tableSign (odd2 h z) = ∏ k, tableSign (z (h k)) := by
  unfold odd2
  rw [sign_parity]
  rfl

theorem sum_sign_odd2 (z : Fin v → Bool) :
    (∑ h : Fin K → Fin v, tableSign (odd2 h z)) = ((v : ℝ) - 2 * wt z) ^ K := by
  simp_rw [sign_odd2]
  rw [← Fintype.prod_sum (fun (_ : Fin K) (p : Fin v) => tableSign (z p)), prod_const, card_univ,
    Fintype.card_fin, sum_tableSign, Fintype.card_fin]

theorem expect_sign_odd2 (hv : 1 ≤ v) (z : Fin v → Bool) :
    Finset.expect (univ : Finset (Fin K → Fin v)) (fun h => tableSign (odd2 h z)) =
      (1 - 2 * (wt z : ℝ) / v) ^ K := by
  rw [expect_eq_sum_div_card, sum_sign_odd2, card_univ, Fintype.card_fun, Fintype.card_fin,
    Fintype.card_fin]
  have hv0 : (0 : ℝ) < v := by exact_mod_cast hv
  push_cast
  rw [← div_pow]
  congr 1
  field_simp

theorem exp_neg_one_le : Real.exp (-1) ≤ 3 / 8 := by
  have h := Real.exp_one_gt_d9
  rw [Real.exp_neg]
  rw [inv_le_comm₀ (Real.exp_pos 1) (by norm_num)]
  linarith

theorem mean_le (j : ℕ) (hj : 1 ≤ j) (hK : 2 * j * K = v) (h4 : 4 * j ≤ v) (w : ℕ) (hw1 : j ≤ w)
    (hw2 : w ≤ 2 * j) : (1 - 2 * (w : ℝ) / v) ^ K ≤ 3 / 8 := by
  have hv0 : (0 : ℝ) < v := by
    have : 0 < v := by omega
    exact_mod_cast this
  have hj0 : (0 : ℝ) < j := by exact_mod_cast hj
  have hvr : (v : ℝ) = 2 * j * K := by exact_mod_cast hK.symm
  have h4r : (4 : ℝ) * j ≤ v := by exact_mod_cast h4
  have hw1r : (j : ℝ) ≤ w := by exact_mod_cast hw1
  have hw2r : (w : ℝ) ≤ 2 * j := by exact_mod_cast hw2
  have hq0 : 0 ≤ 1 - 2 * (w : ℝ) / v := by
    rw [sub_nonneg, div_le_one hv0]
    linarith
  calc (1 - 2 * (w : ℝ) / v) ^ K ≤ Real.exp (-(2 * (w : ℝ) / v)) ^ K := by
        apply pow_le_pow_left₀ hq0
        have := Real.add_one_le_exp (-(2 * (w : ℝ) / v))
        linarith
    _ = Real.exp (-(2 * (w : ℝ) / v * K)) := by
        rw [← Real.exp_nat_mul]
        ring_nf
    _ ≤ Real.exp (-1) := by
        apply Real.exp_le_exp.mpr
        have hK0 : (0 : ℝ) < K := by
          have : 0 < K := by
            rcases Nat.eq_zero_or_pos K with h | h
            · rw [h] at hK
              omega
            · exact h
          exact_mod_cast this
        have : 2 * (w : ℝ) / v * K = w / j := by
          rw [hvr]
          field_simp
        rw [this, neg_le_neg_iff, le_div_iff₀ hj0]
        linarith
    _ ≤ 3 / 8 := exp_neg_one_le

/-- **Stage 2 at one scale.** -/
theorem stage2 (v K G j : ℕ) (hj : 1 ≤ j) (hK : 2 * j * K = v) (h4 : 4 * j ≤ v)
    (hcount : Real.exp (2 * j : ℕ) * (((v : ℝ) + (2 * j : ℕ)) / (2 * j : ℕ)) ^ (2 * j) *
      Real.exp (-(9 * G / 128)) < 1) :
    ∃ gates : Fin G → Fin K → Fin v, ∀ z : Fin v → Bool, j ≤ wt z → wt z ≤ 2 * j →
      G ≤ 8 * (univ.filter fun g => odd2 (gates g) z = true).card := by
  have hv : 1 ≤ v := by omega
  have _ : Nonempty (Fin K → Fin v) := ⟨fun _ => ⟨0, by omega⟩⟩
  by_contra hne
  push Not at hne
  set Z := univ.filter fun z : Fin v → Bool => wt z ≤ 2 * j with hZ
  set s : ℝ := 3 * G / 8 with hs
  let Bz : (Fin v → Bool) → Finset (Fin G → Fin K → Fin v) := fun z =>
    univ.filter fun ω => (∑ _i : Fin G, Finset.expect univ (fun h : Fin K → Fin v =>
      tableSign (odd2 h z))) + s ≤ ∑ i, tableSign (odd2 (ω i) z)
  have hsub : (univ : Finset (Fin G → Fin K → Fin v)) ⊆ Z.biUnion Bz := by
    intro ω _
    obtain ⟨z, hz1, hz2, hz3⟩ := hne ω
    rw [mem_biUnion]
    refine ⟨z, by simp [hZ, hz2], ?_⟩
    simp only [Bz, mem_filter, mem_univ, true_and]
    rw [expect_sign_odd2 hv, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hm := mean_le j hj hK h4 (wt z) hz1 hz2
    have hsum := sum_tableSign (fun i : Fin G => odd2 (ω i) z)
    rw [Fintype.card_fin] at hsum
    rw [hsum]
    have hwt : (wt (fun i : Fin G => odd2 (ω i) z) : ℝ) * 8 < G := by
      have : wt (fun i : Fin G => odd2 (ω i) z) * 8 < G := by
        have e : wt (fun i : Fin G => odd2 (ω i) z) =
            (univ.filter fun g => odd2 (ω g) z = true).card := rfl
        omega
      exact_mod_cast this
    have hG0 : (0 : ℝ) ≤ G := Nat.cast_nonneg _
    rw [hs]
    nlinarith
  have hB : ∀ z ∈ Z, ((Bz z).card : ℝ) ≤
      (Fintype.card (Fin G → Fin K → Fin v) : ℝ) * Real.exp (-(9 * G / 128)) := by
    intro z _
    have hs0 : 0 ≤ s := by rw [hs]; positivity
    have h := Thm6.hoeffding_count (fun (_ : Fin G) (h : Fin K → Fin v) => tableSign (odd2 h z))
      (fun _ h => by unfold tableSign; split_ifs <;> norm_num) hs0
    refine h.trans (le_of_eq ?_)
    congr 2
    rw [Fintype.card_fin, hs]
    rcases Nat.eq_zero_or_pos G with hG | hG
    · simp [hG]
    · have : (G : ℝ) ≠ 0 := by exact_mod_cast hG.ne'
      field_simp
      ring
  have hcardZ := card_wt_le (α := Fin v) (2 * j) (by omega)
  rw [Fintype.card_fin] at hcardZ
  have hcard := card_le_card hsub
  have h1 : ((Fintype.card (Fin G → Fin K → Fin v) : ℕ) : ℝ) ≤
      ∑ z ∈ Z, ((Bz z).card : ℝ) := by
    rw [← card_univ]
    exact_mod_cast hcard.trans card_biUnion_le
  have h2 : (∑ z ∈ Z, ((Bz z).card : ℝ)) ≤ Z.card *
      ((Fintype.card (Fin G → Fin K → Fin v) : ℝ) * Real.exp (-(9 * G / 128))) := by
    rw [← nsmul_eq_mul, ← sum_const]
    exact sum_le_sum hB
  have hpos : (0 : ℝ) < (Fintype.card (Fin G → Fin K → Fin v) : ℝ) := by
    exact_mod_cast Fintype.card_pos
  have h3 : (Z.card : ℝ) * Real.exp (-(9 * G / 128)) < 1 := by
    refine lt_of_le_of_lt ?_ hcount
    apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
    rw [hZ]
    push_cast at hcardZ ⊢
    exact hcardZ
  have : (Fintype.card (Fin G → Fin K → Fin v) : ℝ) <
      (Fintype.card (Fin G → Fin K → Fin v) : ℝ) := by
    calc (Fintype.card (Fin G → Fin K → Fin v) : ℝ) ≤ _ := h1
      _ ≤ _ := h2
      _ = ((Z.card : ℝ) * Real.exp (-(9 * G / 128))) *
            (Fintype.card (Fin G → Fin K → Fin v) : ℝ) := by ring
      _ < 1 * (Fintype.card (Fin G → Fin K → Fin v) : ℝ) := mul_lt_mul_of_pos_right h3 hpos
      _ = _ := one_mul _
  exact lt_irrefl _ this

/-- The number of gates at scale `2^e` of a layer of width `2^a`. -/
def gates2 (a e : ℕ) : ℕ := 32 * 2 ^ e * (a - e + 1)

/-- **Stage 2** for widths and scales that are powers of two. -/
theorem stage2_pow (a e : ℕ) (he : e + 2 ≤ a) :
    ∃ gates : Fin (gates2 a e) → Fin (2 ^ (a - e - 1)) → Fin (2 ^ a), ∀ z : Fin (2 ^ a) → Bool,
      2 ^ e ≤ wt z → wt z ≤ 2 * 2 ^ e →
        gates2 a e ≤ 8 * (univ.filter fun g => odd2 (gates g) z = true).card := by
  apply stage2 (2 ^ a) (2 ^ (a - e - 1)) (gates2 a e) (2 ^ e) Nat.one_le_two_pow
  · rw [mul_assoc, ← pow_add, ← pow_succ']
    congr 1
    omega
  · rw [show 4 = 2 ^ 2 by norm_num, ← pow_add]
    exact Nat.pow_le_pow_right (by norm_num) (by omega)
  · -- the counting condition
    set j : ℕ := 2 ^ e with hj
    have hj1 : (1 : ℝ) ≤ j := by exact_mod_cast Nat.one_le_two_pow
    have hratio : ((2 : ℝ) ^ a + (2 * j : ℕ)) / (2 * j : ℕ) ≤ 2 ^ (a - e) := by
      push_cast
      have h2j : (0 : ℝ) < 2 * j := by positivity
      rw [div_le_iff₀ h2j]
      have : (2 : ℝ) ^ a = 2 ^ (a - e) * j := by
        rw [hj]
        push_cast
        rw [← pow_add]
        congr 1
        omega
      have h1 : (2 : ℝ) ^ (a - e) ≥ 2 ^ 2 := pow_le_pow_right₀ (by norm_num) (by omega)
      nlinarith
    have hlog : Real.log 2 < 0.7 := by
      have := Real.log_two_lt_d9
      linarith
    have hpow : ((2 : ℝ) ^ (a - e)) ^ (2 * j) = Real.exp (((a - e : ℕ) : ℝ) * Real.log 2 * (2 * j)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
        Real.rpow_def_of_pos (by norm_num)]
      push_cast
      ring_nf
    have hG : (gates2 a e : ℝ) = 32 * j * ((a - e : ℕ) + 1) := by
      unfold gates2
      push_cast
      rw [hj]
      congr 2
      have : a - e + 1 = (a - e) + 1 := rfl
      push_cast
      ring
    calc Real.exp ((2 * j : ℕ) : ℝ) * ((((2 ^ a : ℕ) : ℝ) + (2 * j : ℕ)) / (2 * j : ℕ)) ^ (2 * j) *
          Real.exp (-(9 * (gates2 a e : ℝ) / 128))
        ≤ Real.exp ((2 * j : ℕ) : ℝ) * ((2 : ℝ) ^ (a - e)) ^ (2 * j) *
          Real.exp (-(9 * (gates2 a e : ℝ) / 128)) := by
          apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
          apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
          apply pow_le_pow_left₀ (by positivity)
          push_cast at hratio ⊢
          exact hratio
      _ = Real.exp (2 * j + ((a - e : ℕ) : ℝ) * Real.log 2 * (2 * j) -
            9 * (32 * j * ((a - e : ℕ) + 1)) / 128) := by
          rw [hpow, hG, ← Real.exp_add, ← Real.exp_add]
          push_cast
          ring_nf
      _ < Real.exp 0 := by
          apply Real.exp_lt_exp.mpr
          have hae : (0 : ℝ) ≤ ((a - e : ℕ) : ℝ) := Nat.cast_nonneg _
          have hAJ : 0 ≤ ((a - e : ℕ) : ℝ) * j := mul_nonneg hae (by linarith)
          have h7 : ((a - e : ℕ) : ℝ) * Real.log 2 * (2 * j) ≤ ((a - e : ℕ) : ℝ) * j * 1.4 := by
            nlinarith
          nlinarith
      _ = 1 := Real.exp_zero

end

end Thm6B

end SelectiveLookup
