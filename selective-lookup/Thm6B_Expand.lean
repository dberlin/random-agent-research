module

public import Thm6B_Count

/-!
# Theorem 6, linear layers: the first parity layer

Every input is sent to `16` positions of a layer of width `v` (`f : Fin n → Fin 16 → Fin v`);
position `p` computes the parity of the inputs sent to it, with multiplicity (`z1`).
If the `16 t` draws of a `t`-set of inputs hit more than `12 t` distinct positions
then more than `8 t` positions are hit exactly once, so the image has weight in
`(8t, 16t]` (`wt_z1_of_img`). A union bound shows that a choice of `f` with this property
for all `t ≤ T` exists when `2^47 (n + T) T^3 ≤ v^4` (`stage1`).
-/

set_option autoImplicit false

@[expose] public section

namespace SelectiveLookup

namespace Thm6B

open Finset

noncomputable section

variable {n v : ℕ}

/-- The number of draws of the inputs in `X` that land at position `p`. -/
def cnt (f : Fin n → Fin 16 → Fin v) (X : Fin n → Bool) (p : Fin v) : ℕ :=
  (univ.filter fun q : Fin n × Fin 16 => X q.1 = true ∧ f q.1 q.2 = p).card

/-- The first parity layer applied to `X`. -/
def z1 (f : Fin n → Fin 16 → Fin v) (X : Fin n → Bool) : Fin v → Bool :=
  fun p => decide (cnt f X p % 2 = 1)

/-- The draws of the inputs in `X`. -/
def draws (X : Fin n → Bool) : Finset (Fin n × Fin 16) :=
  univ.filter fun q : Fin n × Fin 16 => X q.1 = true

/-- The set of positions hit by the inputs in `X`. -/
def img (f : Fin n → Fin 16 → Fin v) (X : Fin n → Bool) : Finset (Fin v) :=
  (draws X).image fun q => f q.1 q.2

theorem card_draws (X : Fin n → Bool) : (draws X).card = 16 * wt X := by
  have : draws X = (univ.filter fun a => X a = true) ×ˢ (univ : Finset (Fin 16)) := by
    ext q
    simp [draws]
  rw [this, card_product, card_univ, Fintype.card_fin, mul_comm]
  rfl

theorem cnt_eq (f : Fin n → Fin 16 → Fin v) (X : Fin n → Bool) (p : Fin v) :
    cnt f X p = ((draws X).filter fun q => f q.1 q.2 = p).card := by
  unfold cnt draws
  rw [filter_filter]

theorem wt_z1_of_img (f : Fin n → Fin 16 → Fin v) (X : Fin n → Bool)
    (h : 12 * wt X < (img f X).card) :
    8 * wt X < wt (z1 f X) ∧ wt (z1 f X) ≤ 16 * wt X := by
  set D := draws X with hD
  set I := img f X with hI
  have hsum : D.card = ∑ p ∈ I, cnt f X p := by
    rw [card_eq_sum_card_fiberwise (f := fun q : Fin n × Fin 16 => f q.1 q.2) (t := I)]
    · exact sum_congr rfl fun p _ => (cnt_eq f X p).symm
    · intro q hq
      exact mem_coe.mpr (mem_image_of_mem _ (mem_coe.mp hq))
  have hpos : ∀ p ∈ I, 1 ≤ cnt f X p := by
    intro p hp
    obtain ⟨q, hq, hqp⟩ := mem_image.mp hp
    rw [cnt_eq]
    exact card_pos.mpr ⟨q, mem_filter.mpr ⟨hq, hqp⟩⟩
  set U := I.filter fun p => cnt f X p = 1 with hU
  have hlow : 2 * I.card ≤ U.card + D.card := by
    have h1 : ∀ p ∈ I, (if cnt f X p = 1 then 0 else 2) ≤ cnt f X p + (if cnt f X p = 1 then 1 else 0)
        - 0 := by
      intro p hp
      have := hpos p hp
      split_ifs with hc <;> omega
    have h2 : (∑ p ∈ I, (2 : ℕ)) ≤ ∑ p ∈ I, (cnt f X p + if cnt f X p = 1 then 1 else 0) := by
      refine sum_le_sum fun p hp => ?_
      have := hpos p hp
      split_ifs with hc <;> omega
    rw [sum_const, smul_eq_mul, sum_add_distrib, ← hsum] at h2
    have h3 : (∑ p ∈ I, if cnt f X p = 1 then 1 else 0) = U.card := by
      rw [hU, card_filter]
    rw [h3] at h2
    have _ := h1
    omega
  have hD16 : D.card = 16 * wt X := card_draws X
  have hUz : U ⊆ univ.filter fun p => z1 f X p = true := by
    intro p hp
    rw [hU, mem_filter] at hp
    simp [z1, hp.2]
  have hzI : (univ.filter fun p => z1 f X p = true) ⊆ I := by
    intro p hp
    simp only [mem_filter, mem_univ, true_and, z1, decide_eq_true_eq] at hp
    by_contra hpI
    have h0 : cnt f X p = 0 := by
      rw [cnt_eq, card_eq_zero, filter_eq_empty_iff]
      intro q hq hqp
      exact hpI (hqp ▸ mem_image_of_mem _ hq)
    omega
  have hID : I.card ≤ D.card := card_image_le
  have hz : wt (z1 f X) = (univ.filter fun p => z1 f X p = true).card := rfl
  rw [hz]
  constructor
  · have := card_le_card hUz
    omega
  · have := card_le_card hzI
    omega

/-- The functions whose image on `X` lies in `S`. -/
def inSet (X : Fin n → Bool) (S : Finset (Fin v)) : Finset (Fin n → Fin 16 → Fin v) :=
  Fintype.piFinset fun a => if X a = true then Fintype.piFinset fun _ : Fin 16 => S else univ

theorem card_inSet (X : Fin n → Bool) (S : Finset (Fin v)) :
    (inSet X S).card = S.card ^ (16 * wt X) * v ^ (16 * (n - wt X)) := by
  unfold inSet
  rw [Fintype.card_piFinset]
  have h : ∀ a : Fin n, (if X a = true then Fintype.piFinset fun _ : Fin 16 => S
      else (univ : Finset (Fin 16 → Fin v))).card =
      if X a = true then S.card ^ 16 else v ^ 16 := by
    intro a
    split_ifs
    · rw [Fintype.card_piFinset, prod_const, card_univ, Fintype.card_fin]
    · rw [card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
  simp_rw [h]
  rw [prod_ite, prod_const, prod_const]
  have hc : (univ.filter fun a : Fin n => ¬ X a = true).card = n - wt X := by
    have := card_filter_add_card_filter_not (s := (univ : Finset (Fin n)))
      (fun a => X a = true)
    rw [card_univ, Fintype.card_fin] at this
    unfold wt
    omega
  have hw : (univ.filter fun a : Fin n => X a = true).card = wt X := rfl
  rw [hw, hc, ← pow_mul, ← pow_mul]

theorem img_sub_of_inSet (f : Fin n → Fin 16 → Fin v) (X : Fin n → Bool) (S : Finset (Fin v))
    (h : img f X ⊆ S) : f ∈ inSet X S := by
  unfold inSet
  rw [Fintype.mem_piFinset]
  intro a
  split_ifs with ha
  · rw [Fintype.mem_piFinset]
    intro d
    apply h
    exact mem_image.mpr ⟨(a, d), by simp [draws, ha], rfl⟩
  · exact mem_univ _

/-- The bad set for weight `t`. -/
def bad1 (t : ℕ) : Finset (Fin n → Fin 16 → Fin v) :=
  univ.filter fun f => ∃ X : Fin n → Bool, wt X = t ∧ (img f X).card ≤ 12 * t

theorem card_bad1_le (t : ℕ) (ht : 12 * t ≤ v) :
    (bad1 t : Finset (Fin n → Fin 16 → Fin v)).card ≤
      n.choose t * (v.choose (12 * t) * ((12 * t) ^ (16 * t) * v ^ (16 * (n - t)))) := by
  have hsub : (bad1 t : Finset (Fin n → Fin 16 → Fin v)) ⊆
      (univ.filter fun X : Fin n → Bool => wt X = t).biUnion fun X =>
        (powersetCard (12 * t) (univ : Finset (Fin v))).biUnion fun S => inSet X S := by
    intro f hf
    simp only [bad1, mem_filter, mem_univ, true_and] at hf
    obtain ⟨X, hX, hc⟩ := hf
    obtain ⟨S, hS, hSc⟩ := exists_superset_card_eq hc (by rw [Fintype.card_fin]; exact ht)
    rw [mem_biUnion]
    refine ⟨X, by simp [hX], ?_⟩
    rw [mem_biUnion]
    exact ⟨S, mem_powersetCard.mpr ⟨subset_univ _, hSc⟩, img_sub_of_inSet f X S hS⟩
  refine (card_le_card hsub).trans (card_biUnion_le.trans ?_)
  have hX : ∀ X ∈ univ.filter fun X : Fin n → Bool => wt X = t,
      ((powersetCard (12 * t) (univ : Finset (Fin v))).biUnion fun S => inSet X S).card ≤
        v.choose (12 * t) * ((12 * t) ^ (16 * t) * v ^ (16 * (n - t))) := by
    intro X hXm
    have hwt : wt X = t := (mem_filter.mp hXm).2
    refine card_biUnion_le.trans ?_
    have : ∀ S ∈ powersetCard (12 * t) (univ : Finset (Fin v)),
        (inSet X S).card = (12 * t) ^ (16 * t) * v ^ (16 * (n - t)) := by
      intro S hS
      rw [card_inSet, (mem_powersetCard.mp hS).2, hwt]
    rw [sum_congr rfl this, sum_const, card_powersetCard, card_univ, Fintype.card_fin,
      smul_eq_mul]
  refine (sum_le_sum hX).trans (le_of_eq ?_)
  rw [sum_const, card_wt_eq, Fintype.card_fin, smul_eq_mul]

theorem exp13_le : Real.exp 13 ≤ 2 ^ 19 := by
  have h1 : Real.exp 13 = Real.exp 1 ^ 13 := by rw [← Real.exp_nat_mul]; norm_num
  rw [h1]
  have h2 := Real.exp_one_lt_d9
  have h3 : Real.exp 1 ^ 13 ≤ (2.7182818286 : ℝ) ^ 13 :=
    pow_le_pow_left₀ (Real.exp_pos 1).le h2.le 13
  refine h3.trans ?_
  norm_num

/-- The term bound for the union bound of the first layer. -/
theorem term1_le (n v t T : ℕ) (ht : 1 ≤ t) (htT : t ≤ T) (htn : t ≤ n) (h12 : 12 * t ≤ v)
    (hcond : 2 ^ 47 * ((n : ℝ) + T) * (T : ℝ) ^ 3 ≤ (v : ℝ) ^ 4) :
    ((n.choose t * (v.choose (12 * t) * ((12 * t) ^ (16 * t) * v ^ (16 * (n - t)))) : ℕ) : ℝ) ≤
      (v : ℝ) ^ (16 * n) * (1 / 2) ^ t := by
  have ht0 : (0 : ℝ) < t := by exact_mod_cast ht
  have hv0 : (0 : ℝ) < v := by
    have : 0 < v := by omega
    exact_mod_cast this
  have h12r : (12 : ℝ) * t ≤ v := by exact_mod_cast h12
  have hc1 := choose_le n t ht
  have hc2 := choose_le v (12 * t) (by omega)
  push_cast at hc2 ⊢
  have hc2' : ((v.choose (12 * t) : ℕ) : ℝ) ≤
      Real.exp (12 * t) * (2 * v / (12 * t)) ^ (12 * t) := by
    refine hc2.trans (mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le)
    apply pow_le_pow_left₀ (by positivity)
    apply div_le_div_of_nonneg_right _ (by positivity)
    linarith
  -- abbreviations
  set c : ℝ := 12 * t with hc
  have hc0 : 0 < c := by positivity
  clear_value c
  have hvsplit : (v : ℝ) ^ (16 * n) = (v : ℝ) ^ (16 * (n - t)) * (v : ℝ) ^ (16 * t) := by
    rw [← pow_add]
    congr 1
    omega
  -- the bracket
  have hbr : Real.exp 13 * (((n : ℝ) + t) / t) * 2 ^ 12 * c ^ 4 * (v : ℝ) ^ 12 ≤
      (v : ℝ) ^ 16 * (1 / 2) := by
    have hT1 : (t : ℝ) ≤ T := by exact_mod_cast htT
    have e1 : ((n : ℝ) + t) / t * c ^ 4 = 12 ^ 4 * (((n : ℝ) + t) * (t : ℝ) ^ 3) := by
      rw [hc]
      field_simp
    have e2 : ((n : ℝ) + t) * (t : ℝ) ^ 3 ≤ ((n : ℝ) + T) * (T : ℝ) ^ 3 :=
      mul_le_mul (by linarith) (pow_le_pow_left₀ ht0.le hT1 3) (by positivity) (by positivity)
    have e3 : Real.exp 13 * 2 ^ 12 * 12 ^ 4 ≤ (2 : ℝ) ^ 46 := by
      have := exp13_le
      nlinarith
    calc Real.exp 13 * (((n : ℝ) + t) / t) * 2 ^ 12 * c ^ 4 * (v : ℝ) ^ 12
        = Real.exp 13 * 2 ^ 12 * (((n : ℝ) + t) / t * c ^ 4) * (v : ℝ) ^ 12 := by ring
      _ = Real.exp 13 * 2 ^ 12 * 12 ^ 4 * (((n : ℝ) + t) * (t : ℝ) ^ 3) * (v : ℝ) ^ 12 := by
          rw [e1]; ring
      _ ≤ (2 : ℝ) ^ 46 * (((n : ℝ) + T) * (T : ℝ) ^ 3) * (v : ℝ) ^ 12 := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          exact mul_le_mul e3 e2 (by positivity) (by positivity)
      _ ≤ (v : ℝ) ^ 4 / 2 * (v : ℝ) ^ 12 := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          nlinarith
      _ = (v : ℝ) ^ 16 * (1 / 2) := by ring
  -- assemble
  have hA : ((n.choose t : ℕ) : ℝ) * (((v.choose (12 * t) : ℕ) : ℝ) * (c ^ (16 * t))) ≤
      (Real.exp 13 * (((n : ℝ) + t) / t) * 2 ^ 12 * c ^ 4 * (v : ℝ) ^ 12) ^ t := by
    have hB : ((v.choose (12 * t) : ℕ) : ℝ) * c ^ (16 * t) ≤
        Real.exp c * (2 * v) ^ (12 * t) * c ^ (4 * t) := by
      calc ((v.choose (12 * t) : ℕ) : ℝ) * c ^ (16 * t)
          ≤ Real.exp c * (2 * v / c) ^ (12 * t) * c ^ (16 * t) :=
            mul_le_mul_of_nonneg_right hc2' (by positivity)
        _ = Real.exp c * (2 * v) ^ (12 * t) * c ^ (4 * t) := by
            rw [div_pow, show 16 * t = 12 * t + 4 * t by ring, pow_add]
            field_simp
    calc ((n.choose t : ℕ) : ℝ) * (((v.choose (12 * t) : ℕ) : ℝ) * c ^ (16 * t))
        ≤ (Real.exp t * (((n : ℝ) + t) / t) ^ t) *
            (Real.exp c * (2 * v) ^ (12 * t) * c ^ (4 * t)) :=
          mul_le_mul hc1 hB (by positivity) (by positivity)
      _ = (Real.exp 13 * (((n : ℝ) + t) / t) * 2 ^ 12 * c ^ 4 * (v : ℝ) ^ 12) ^ t := by
          have hx : Real.exp 13 ^ t = Real.exp t * Real.exp c := by
            rw [← Real.exp_nat_mul, ← Real.exp_add, hc]
            ring_nf
          have h2v : ((2 : ℝ) * v) ^ (12 * t) = ((2 : ℝ) ^ 12) ^ t * ((v : ℝ) ^ 12) ^ t := by
            rw [← mul_pow, ← mul_pow, ← pow_mul, mul_comm 12 t, pow_mul]
          rw [show (Real.exp 13 * (((n : ℝ) + t) / t) * 2 ^ 12 * c ^ 4 * (v : ℝ) ^ 12) ^ t =
              Real.exp 13 ^ t * (((n : ℝ) + t) / t) ^ t * ((2 : ℝ) ^ 12) ^ t * (c ^ 4) ^ t *
                ((v : ℝ) ^ 12) ^ t by simp only [mul_pow], hx, h2v, ← pow_mul c 4 t, mul_comm 4 t]
          ring
  have hfin : (Real.exp 13 * (((n : ℝ) + t) / t) * 2 ^ 12 * c ^ 4 * (v : ℝ) ^ 12) ^ t ≤
      ((v : ℝ) ^ 16 * (1 / 2)) ^ t := pow_le_pow_left₀ (by positivity) hbr t
  calc ((n.choose t : ℕ) : ℝ) * (((v.choose (12 * t) : ℕ) : ℝ) * (c ^ (16 * t) *
        (v : ℝ) ^ (16 * (n - t))))
      = (((n.choose t : ℕ) : ℝ) * (((v.choose (12 * t) : ℕ) : ℝ) * c ^ (16 * t))) *
          (v : ℝ) ^ (16 * (n - t)) := by ring
    _ ≤ ((v : ℝ) ^ 16 * (1 / 2)) ^ t * (v : ℝ) ^ (16 * (n - t)) :=
        mul_le_mul_of_nonneg_right (hA.trans hfin) (by positivity)
    _ = (v : ℝ) ^ (16 * n) * (1 / 2) ^ t := by
        rw [hvsplit, mul_pow, ← pow_mul, mul_comm 16 t]
        ring

/-- **Stage 1.** A first layer under which every input set of size between `1` and `T`
hits more than `12` times its size positions. -/
theorem stage1 (n v T : ℕ) (hv1 : 1 ≤ v) (h12 : 12 * T ≤ v)
    (hcond : 2 ^ 47 * ((n : ℝ) + T) * (T : ℝ) ^ 3 ≤ (v : ℝ) ^ 4) :
    ∃ f : Fin n → Fin 16 → Fin v, ∀ X : Fin n → Bool, 1 ≤ wt X → wt X ≤ T →
      12 * wt X < (img f X).card := by
  by_contra hne
  push Not at hne
  have hsub : (univ : Finset (Fin n → Fin 16 → Fin v)) ⊆ (Icc 1 T).biUnion fun t => bad1 t := by
    intro f _
    obtain ⟨X, h1, h2, h3⟩ := hne f
    rw [mem_biUnion]
    exact ⟨wt X, mem_Icc.mpr ⟨h1, h2⟩, mem_filter.mpr ⟨mem_univ _, X, rfl, h3⟩⟩
  have hcard := (card_le_card hsub).trans card_biUnion_le
  rw [card_univ, Fintype.card_fun, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
    Fintype.card_fin, ← pow_mul] at hcard
  have hterm : ∀ t ∈ Icc 1 T, ((bad1 t : Finset (Fin n → Fin 16 → Fin v)).card : ℝ) ≤
      (v : ℝ) ^ (16 * n) * (1 / 2) ^ t := by
    intro t ht
    obtain ⟨ht1, htT⟩ := mem_Icc.mp ht
    have h12t : 12 * t ≤ v := le_trans (by omega) h12
    refine le_trans (Nat.cast_le.mpr (card_bad1_le (n := n) (v := v) t h12t)) ?_
    by_cases htn : t ≤ n
    · exact term1_le n v t T ht1 htT htn h12t hcond
    · rw [Nat.choose_eq_zero_of_lt (by omega)]
      simp only [zero_mul, Nat.cast_zero]
      positivity
  have hsum : (∑ t ∈ Icc 1 T, ((bad1 t : Finset (Fin n → Fin 16 → Fin v)).card : ℝ)) <
      (v : ℝ) ^ (16 * n) := by
    refine lt_of_le_of_lt (sum_le_sum hterm) ?_
    rw [← mul_sum]
    have hv : (0 : ℝ) < (v : ℝ) ^ (16 * n) := by
      have : (0 : ℝ) < v := by exact_mod_cast hv1
      positivity
    have hg : (∑ t ∈ Icc 1 T, (1 / 2 : ℝ) ^ t) < 1 := by
      have : ∀ T : ℕ, (∑ t ∈ Icc 1 T, (1 / 2 : ℝ) ^ t) = 1 - (1 / 2) ^ T := by
        intro T
        induction T with
        | zero => simp
        | succ T ih =>
          rw [sum_Icc_succ_top (by omega), ih]
          ring
      rw [this]
      have : (0 : ℝ) < (1 / 2) ^ T := by positivity
      linarith
    calc (v : ℝ) ^ (16 * n) * ∑ t ∈ Icc 1 T, (1 / 2 : ℝ) ^ t < (v : ℝ) ^ (16 * n) * 1 :=
          mul_lt_mul_of_pos_left hg hv
      _ = (v : ℝ) ^ (16 * n) := mul_one _
  have : ((v ^ (16 * n) : ℕ) : ℝ) ≤ ∑ t ∈ Icc 1 T,
      ((bad1 t : Finset (Fin n → Fin 16 → Fin v)).card : ℝ) := by
    exact_mod_cast hcard
  push_cast at this
  linarith

end

end Thm6B

end SelectiveLookup
