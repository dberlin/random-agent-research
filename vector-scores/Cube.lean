module

public import VectorPacking

@[expose] public section

namespace VectorScores

open Finset

/-! ### Volume bounds by a product-measure weighting -/

private lemma sum_prod_weight (ℓ : ℕ) (a : ℝ) :
    ∑ z : BitWord ℓ, ∏ i, (if z i then a else 1 - a) = 1 := by
  have h := Finset.prod_univ_sum (fun _ => (univ : Finset Bool))
    (fun (_ : Fin ℓ) (b : Bool) => if b then a else 1 - a)
  rw [Fintype.piFinset_univ] at h
  rw [← h]
  simp

private lemma weight_ge {ℓ r : ℕ} (hr : r ≤ ℓ) {a : ℝ} (ha : 0 < a) (ha' : a ≤ 1 / 2)
    (z : BitWord ℓ) (hz : hammingDist z (fun _ => false) ≤ r) :
    a ^ r * (1 - a) ^ (ℓ - r) ≤ ∏ i, (if z i then a else 1 - a) := by
  rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const]
  have hw : (univ.filter fun i => z i = true).card ≤ r := by
    have : hammingDist z (fun _ => false) = (univ.filter fun i => z i = true).card := by
      simp [hammingDist]
    omega
  have hc : (univ.filter fun i => ¬ z i = true).card =
      ℓ - (univ.filter fun i => z i = true).card := by
    have := Finset.card_filter_add_card_filter_not (s := (univ : Finset (Fin ℓ)))
      (fun i : Fin ℓ => z i = true)
    simp only [card_univ, Fintype.card_fin] at this
    omega
  rw [hc]
  generalize (univ.filter fun i => z i = true).card = w at hw
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hw
  have e : ℓ - w = d + (ℓ - (w + d)) := by omega
  rw [e, pow_add, pow_add]
  have h1 : a ^ d ≤ (1 - a) ^ d := pow_le_pow_left₀ ha.le (by linarith) d
  have h2 : 0 ≤ a ^ w := by positivity
  have h3 : 0 ≤ (1 - a) ^ (ℓ - (w + d)) := pow_nonneg (by linarith) _
  calc a ^ w * a ^ d * (1 - a) ^ (ℓ - (w + d))
      ≤ a ^ w * (1 - a) ^ d * (1 - a) ^ (ℓ - (w + d)) := by gcongr
    _ = _ := by ring

private lemma volume_weight {ℓ r : ℕ} (hr : r ≤ ℓ) {a : ℝ} (ha : 0 < a) (ha' : a ≤ 1 / 2) :
    (hammingVolume ℓ r : ℝ) * (a ^ r * (1 - a) ^ (ℓ - r)) ≤ 1 := by
  calc (hammingVolume ℓ r : ℝ) * (a ^ r * (1 - a) ^ (ℓ - r))
      = ∑ _z ∈ hammingBall (ℓ := ℓ) (fun _ => false) r, a ^ r * (1 - a) ^ (ℓ - r) := by
        simp [hammingVolume]
    _ ≤ ∑ z ∈ hammingBall (ℓ := ℓ) (fun _ => false) r, ∏ i, (if z i then a else 1 - a) :=
        Finset.sum_le_sum fun z hz => weight_ge hr ha ha' z (mem_hammingBall.mp hz)
    _ ≤ ∑ z : BitWord ℓ, ∏ i, (if z i then a else 1 - a) :=
        Finset.sum_le_univ_sum_of_nonneg fun z =>
          Finset.prod_nonneg fun i _ => by split_ifs <;> linarith
    _ = 1 := sum_prod_weight ℓ a

private lemma sq_le_of_weight (V q c : ℝ) (r : ℕ) (h : V * q ^ r ≤ 1) (hV : 0 ≤ V)
    (hq0 : 0 ≤ q) (hc : 0 ≤ c) (hq : 1 ≤ q ^ 2 * c) : V ^ 2 ≤ c ^ r := by
  calc V ^ 2 ≤ V ^ 2 * (q ^ 2 * c) ^ r :=
        le_mul_of_one_le_right (by positivity) (one_le_pow₀ hq)
    _ = (V * q ^ r) ^ 2 * c ^ r := by ring
    _ ≤ 1 ^ 2 * c ^ r := by gcongr
    _ = c ^ r := by ring

private lemma le_of_weight (V q c : ℝ) (r : ℕ) (h : V * q ^ r ≤ 1) (hV : 0 ≤ V)
    (hc : 0 ≤ c) (hq : 1 ≤ q * c) : V ≤ c ^ r := by
  calc V ≤ V * (q * c) ^ r := le_mul_of_one_le_right hV (one_le_pow₀ hq)
    _ = (V * q ^ r) * c ^ r := by ring
    _ ≤ 1 * c ^ r := by gcongr
    _ = c ^ r := by ring

theorem hammingVolume_sixteenth (r : ℕ) : hammingVolume (16 * r) r ^ 2 ≤ 2 ^ (11 * r) := by
  have h := volume_weight (ℓ := 16 * r) (r := r) (by omega) (a := 1 / 16)
    (by norm_num) (by norm_num)
  have e : 16 * r - r = 15 * r := by omega
  rw [e, pow_mul, ← mul_pow] at h
  have key : ((hammingVolume (16 * r) r : ℝ)) ^ 2 ≤ 2 ^ (11 * r) := by
    rw [pow_mul]
    exact sq_le_of_weight _ _ _ r h (Nat.cast_nonneg _) (by norm_num) (by norm_num) (by norm_num)
  exact_mod_cast key

theorem hammingVolume_eighth (r : ℕ) : hammingVolume (16 * r) (2 * r) ≤ 2 ^ (10 * r) := by
  have h := volume_weight (ℓ := 16 * r) (r := 2 * r) (by omega) (a := 1 / 8)
    (by norm_num) (by norm_num)
  have e : 16 * r - 2 * r = 14 * r := by omega
  rw [e, pow_mul, pow_mul _ 14 r, ← mul_pow] at h
  have key : (hammingVolume (16 * r) (2 * r) : ℝ) ≤ 2 ^ (10 * r) := by
    rw [pow_mul]
    exact le_of_weight _ _ _ r h (Nat.cast_nonneg _) (by norm_num) (by norm_num)
  exact_mod_cast key

/-! ### Concentration on the cube -/

private lemma sum_cons {ℓ : ℕ} (g : BitWord (ℓ + 1) → ℝ) :
    ∑ x, g x = ∑ x : BitWord ℓ, g (Fin.cons false x) + ∑ x : BitWord ℓ, g (Fin.cons true x) := by
  rw [← (Fin.consEquiv (fun _ => Bool)).sum_comp g, Fintype.sum_prod_type]
  simp [add_comm]

private lemma mgf_bound : ∀ (ℓ : ℕ) (f : BitWord ℓ → ℝ),
    (∀ (x y : BitWord ℓ) (i : Fin ℓ), (∀ j, j ≠ i → x j = y j) → |f x - f y| ≤ 1) →
    ∀ c : ℝ, ∑ x, Real.exp (c * (f x - (∑ y, f y) / 2 ^ ℓ)) ≤
      2 ^ ℓ * Real.exp (c ^ 2 * ℓ / 8) := by
  intro ℓ
  induction ℓ with
  | zero =>
    intro f _ c
    simp
  | succ ℓ ih =>
    intro f hf c
    have h0 := ih (fun x => f (Fin.cons false x)) (fun x y i h => hf _ _ i.succ (by
      intro j hj
      cases j using Fin.cases with
      | zero => simp
      | succ k => simpa using h k (fun hk => hj (by rw [hk])))) c
    have h1 := ih (fun x => f (Fin.cons true x)) (fun x y i h => hf _ _ i.succ (by
      intro j hj
      cases j using Fin.cases with
      | zero => simp
      | succ k => simpa using h k (fun hk => hj (by rw [hk])))) c
    have hd : |∑ y : BitWord ℓ, f (Fin.cons false y) - ∑ y : BitWord ℓ, f (Fin.cons true y)| ≤
        2 ^ ℓ := by
      calc |∑ y : BitWord ℓ, f (Fin.cons false y) - ∑ y : BitWord ℓ, f (Fin.cons true y)|
          = |∑ y : BitWord ℓ, (f (Fin.cons false y) - f (Fin.cons true y))| := by
            rw [Finset.sum_sub_distrib]
        _ ≤ ∑ y : BitWord ℓ, |f (Fin.cons false y) - f (Fin.cons true y)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _y : BitWord ℓ, (1 : ℝ) := Finset.sum_le_sum fun y _ => hf _ _ 0 (by
            intro j hj
            cases j using Fin.cases with
            | zero => exact (hj rfl).elim
            | succ k => simp)
        _ = 2 ^ ℓ := by simp
    rw [sum_cons, sum_cons f]
    generalize (∑ y : BitWord ℓ, f (Fin.cons false y)) = S0 at h0 hd ⊢
    generalize (∑ y : BitWord ℓ, f (Fin.cons true y)) = S1 at h1 hd ⊢
    have hp : (0 : ℝ) < 2 ^ ℓ := by positivity
    have e0 : ∀ x : BitWord ℓ, Real.exp (c * (f (Fin.cons false x) - (S0 + S1) / 2 ^ (ℓ + 1))) =
        Real.exp (c * ((S0 - S1) / 2 ^ ℓ) / 2) *
          Real.exp (c * (f (Fin.cons false x) - S0 / 2 ^ ℓ)) := by
      intro x
      rw [← Real.exp_add]
      congr 1
      field_simp
      ring
    have e1 : ∀ x : BitWord ℓ, Real.exp (c * (f (Fin.cons true x) - (S0 + S1) / 2 ^ (ℓ + 1))) =
        Real.exp (-(c * ((S0 - S1) / 2 ^ ℓ) / 2)) *
          Real.exp (c * (f (Fin.cons true x) - S1 / 2 ^ ℓ)) := by
      intro x
      rw [← Real.exp_add]
      congr 1
      field_simp
      ring
    simp_rw [e0, e1, ← Finset.mul_sum]
    have hm : ((S0 - S1) / 2 ^ ℓ) ^ 2 ≤ 1 := by
      rw [sq_le_one_iff_abs_le_one, abs_div, abs_of_pos hp]
      exact div_le_one_of_le₀ hd hp.le
    generalize (S0 - S1) / 2 ^ ℓ = m at hm ⊢
    have ht : (c * m / 2) ^ 2 / 2 ≤ c ^ 2 / 8 := by nlinarith [sq_nonneg c]
    have hc : Real.exp (c * m / 2) + Real.exp (-(c * m / 2)) ≤ 2 * Real.exp (c ^ 2 / 8) := by
      have h := (Real.cosh_le_exp_half_sq (c * m / 2)).trans (Real.exp_le_exp.mpr ht)
      rw [Real.cosh_eq] at h
      linarith
    have ha := (Real.exp_pos (c * m / 2)).le
    have hb := (Real.exp_pos (-(c * m / 2))).le
    have hB : (0 : ℝ) ≤ 2 ^ ℓ * Real.exp (c ^ 2 * ℓ / 8) := by positivity
    calc Real.exp (c * m / 2) * ∑ x : BitWord ℓ, Real.exp (c * (f (Fin.cons false x) - S0 / 2 ^ ℓ))
          + Real.exp (-(c * m / 2)) *
            ∑ x : BitWord ℓ, Real.exp (c * (f (Fin.cons true x) - S1 / 2 ^ ℓ))
        ≤ Real.exp (c * m / 2) * (2 ^ ℓ * Real.exp (c ^ 2 * ℓ / 8))
          + Real.exp (-(c * m / 2)) * (2 ^ ℓ * Real.exp (c ^ 2 * ℓ / 8)) := by gcongr
      _ = (Real.exp (c * m / 2) + Real.exp (-(c * m / 2))) *
            (2 ^ ℓ * Real.exp (c ^ 2 * ℓ / 8)) := by ring
      _ ≤ 2 * Real.exp (c ^ 2 / 8) * (2 ^ ℓ * Real.exp (c ^ 2 * ℓ / 8)) := by gcongr
      _ = 2 ^ (ℓ + 1) * Real.exp (c ^ 2 * (ℓ + 1 : ℕ) / 8) := by
          rw [show c ^ 2 * ((ℓ + 1 : ℕ) : ℝ) / 8 = c ^ 2 / 8 + c ^ 2 * ℓ / 8 by push_cast; ring,
            Real.exp_add]
          ring

private lemma conc_card {ℓ : ℕ} (hℓ : 0 < ℓ) (f : BitWord ℓ → ℝ)
    (hf : ∀ (x y : BitWord ℓ) (i : Fin ℓ), (∀ j, j ≠ i → x j = y j) → |f x - f y| ≤ 1)
    (S : Finset (BitWord ℓ)) (s : ℝ)
    (hS : ∀ y ∈ S, 4 * s ^ 2 / ℓ ≤ 4 * s / ℓ * (f y - (∑ y, f y) / 2 ^ ℓ)) :
    (S.card : ℝ) ≤ 2 ^ ℓ * Real.exp (-(2 * s ^ 2 / ℓ)) := by
  have hℓ' : (0 : ℝ) < ℓ := by exact_mod_cast hℓ
  have h := mgf_bound ℓ f hf (4 * s / ℓ)
  have h2 : (S.card : ℝ) * Real.exp (4 * s ^ 2 / ℓ) ≤ 2 ^ ℓ * Real.exp (2 * s ^ 2 / ℓ) := by
    calc (S.card : ℝ) * Real.exp (4 * s ^ 2 / ℓ)
        = ∑ _y ∈ S, Real.exp (4 * s ^ 2 / ℓ) := by simp
      _ ≤ ∑ y ∈ S, Real.exp (4 * s / ℓ * (f y - (∑ y, f y) / 2 ^ ℓ)) :=
          Finset.sum_le_sum fun y hy => Real.exp_le_exp.mpr (hS y hy)
      _ ≤ ∑ y, Real.exp (4 * s / ℓ * (f y - (∑ y, f y) / 2 ^ ℓ)) :=
          Finset.sum_le_univ_sum_of_nonneg fun y => (Real.exp_pos _).le
      _ ≤ 2 ^ ℓ * Real.exp ((4 * s / ℓ) ^ 2 * ℓ / 8) := h
      _ = 2 ^ ℓ * Real.exp (2 * s ^ 2 / ℓ) := by
          congr 2
          field_simp
          ring
  have e : Real.exp (4 * s ^ 2 / ℓ) = Real.exp (2 * s ^ 2 / ℓ) * Real.exp (2 * s ^ 2 / ℓ) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have hp := Real.exp_pos (2 * s ^ 2 / ℓ)
  rw [Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ hp]
  rw [e, ← mul_assoc] at h2
  exact le_of_mul_le_mul_right h2 hp

private lemma hammingDist_le_one_of_agree {ℓ : ℕ} (x y : BitWord ℓ) (i : Fin ℓ)
    (h : ∀ j, j ≠ i → x j = y j) : hammingDist x y ≤ 1 := by
  unfold hammingDist
  calc (univ.filter fun j => x j ≠ y j).card ≤ ({i} : Finset (Fin ℓ)).card :=
        Finset.card_le_card (by
          intro j hj
          rw [mem_filter] at hj
          rw [mem_singleton]
          by_contra hji
          exact hj.2 (h j hji))
    _ = 1 := by simp

private lemma hammingDist_wordXor_swap {ℓ : ℕ} (x y z : BitWord ℓ) :
    hammingDist (wordXor x y) z = hammingDist y (wordXor x z) := by
  unfold hammingDist
  congr 1
  ext k
  rw [Finset.mem_filter_univ, Finset.mem_filter_univ]
  simp only [wordXor]
  cases x k <;> cases y k <;> cases z k <;> simp

theorem ball_hit {ℓ r u : ℕ} (hℓ : ℓ = 16 * r)
    (hu : (2 : ℝ) ^ ℓ * Real.exp (-(ℓ : ℝ) / 512) < u)
    (z : BitWord ℓ) (A B : Finset (BitWord ℓ)) (hA : u ≤ A.card) (hB : u ≤ B.card) :
    ∃ x ∈ A, ∃ y ∈ B, hammingDist (wordXor x y) z ≤ r := by
  by_contra hcon
  push Not at hcon
  have hu0 : (0 : ℝ) < u := lt_of_le_of_lt (by positivity) hu
  have hupos : 0 < u := by exact_mod_cast hu0
  rcases Nat.eq_zero_or_pos r with hr0 | hr
  · subst hr0
    subst hℓ
    have h1 : A.card ≤ 1 := by
      calc A.card ≤ (univ : Finset (BitWord (16 * 0))).card := card_le_univ A
        _ = 1 := by simp
    have h2 : (1 : ℝ) < u := by simpa using hu
    have h3 : 1 < u := by exact_mod_cast h2
    omega
  have hℓpos : 0 < ℓ := by omega
  have hℓr : (ℓ : ℝ) = 16 * r := by exact_mod_cast hℓ
  have hrR : (0 : ℝ) < r := by exact_mod_cast hr
  have hAne : A.Nonempty := card_pos.mp (by omega)
  have hinj : Function.Injective (fun x : BitWord ℓ => wordXor x z) := by
    intro x x' h
    funext k
    have hk := congrFun h k
    simp only [wordXor] at hk
    revert hk
    cases x k <;> cases x' k <;> cases z k <;> simp
  have hTc : (A.image fun x => wordXor x z).card = A.card := card_image_of_injective _ hinj
  have hT : (A.image fun x => wordXor x z).Nonempty := hAne.image _
  have hmem : ∀ t ∈ A.image (fun x => wordXor x z), ∀ y ∈ B, (r : ℝ) ≤ hammingDist y t := by
    intro t ht y hy
    obtain ⟨x, hx, rfl⟩ := mem_image.mp ht
    have := hcon x hx y hy
    rw [hammingDist_wordXor_swap] at this
    exact_mod_cast this.le
  generalize (A.image fun x => wordXor x z) = T at hTc hT hmem
  obtain ⟨D, hDT, hDB, hLip⟩ : ∃ D : BitWord ℓ → ℝ, (∀ y ∈ T, D y = 0) ∧
      (∀ y ∈ B, (r : ℝ) ≤ D y) ∧
      (∀ (x y : BitWord ℓ) (i : Fin ℓ), (∀ j, j ≠ i → x j = y j) → |D x - D y| ≤ 1) := by
    refine ⟨fun y => T.inf' hT fun t => (hammingDist y t : ℝ), ?_, ?_, ?_⟩
    · intro y hy
      refine le_antisymm ((Finset.inf'_le _ hy).trans (by simp)) ?_
      exact Finset.le_inf' _ _ fun t _ => Nat.cast_nonneg _
    · intro y hy
      exact Finset.le_inf' _ _ fun t ht => hmem t ht y hy
    · have hstep : ∀ x y : BitWord ℓ, hammingDist x y ≤ 1 →
          (T.inf' hT fun t => (hammingDist x t : ℝ)) ≤
            (T.inf' hT fun t => (hammingDist y t : ℝ)) + 1 := by
        intro x y hxy
        obtain ⟨t, ht, hDy⟩ := Finset.exists_mem_eq_inf' hT fun t => (hammingDist y t : ℝ)
        rw [hDy]
        have h1 : (hammingDist x t : ℝ) ≤ hammingDist x y + hammingDist y t := by
          exact_mod_cast hammingDist_triangle x y t
        have h2 : (hammingDist x y : ℝ) ≤ 1 := by exact_mod_cast hxy
        have h3 : (T.inf' hT fun t => (hammingDist x t : ℝ)) ≤ hammingDist x t :=
          Finset.inf'_le _ ht
        linarith
      intro x y i h
      have a := hstep x y (hammingDist_le_one_of_agree x y i h)
      have b := hstep y x (hammingDist_le_one_of_agree y x i fun j hj => (h j hj).symm)
      rw [abs_le]
      constructor <;> linarith
  have fin : ∀ (S : Finset (BitWord ℓ)) (s : ℝ), u ≤ S.card → (r : ℝ) ^ 2 ≤ 4 * s ^ 2 →
      (∀ y ∈ S, 4 * s ^ 2 / ℓ ≤ 4 * s / ℓ * (D y - (∑ y, D y) / 2 ^ ℓ)) → False := by
    intro S s hS hs h
    have h1 := conc_card hℓpos D hLip S s h
    have h2 : Real.exp (-(2 * s ^ 2 / ℓ)) ≤ Real.exp (-(ℓ : ℝ) / 512) := by
      apply Real.exp_le_exp.mpr
      rw [neg_div, neg_le_neg_iff, hℓr, div_le_div_iff₀ (by norm_num) (by positivity)]
      nlinarith
    have h3 : (u : ℝ) ≤ S.card := by exact_mod_cast hS
    have h4 := mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ 2 ^ ℓ)
    linarith
  generalize (∑ y, D y) / 2 ^ ℓ = μ at fin
  have hℓR : (0 : ℝ) < ℓ := by exact_mod_cast hℓpos
  rcases le_or_gt ((r : ℝ) / 2) μ with hμ | hμ
  · refine fin T (-μ) (by omega) (by nlinarith) fun y hy => ?_
    rw [hDT y hy]
    apply le_of_eq
    ring
  · refine fin B (r - μ) hB (by nlinarith) fun y hy => ?_
    have h4 : 0 ≤ 4 * (r - μ) / ℓ := div_nonneg (by linarith) hℓR.le
    calc 4 * (r - μ) ^ 2 / ℓ = 4 * (r - μ) / ℓ * (r - μ) := by ring
      _ ≤ 4 * (r - μ) / ℓ * (D y - μ) :=
          mul_le_mul_of_nonneg_left (by linarith [hDB y hy]) h4

end VectorScores
