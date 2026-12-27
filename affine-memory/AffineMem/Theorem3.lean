module

public import AffineMem.TwoBitLower

/-! # Theorem 3 (the two-bit source at order 2/3) -/

@[expose] public section

namespace AffineMemory

open Finset Module

/-! ## The limit and the affine costs -/

theorem tb_limitL : limitL 2 tbC tbW = 7 / 2 := by
  apply le_antisymm
  · refine (limitL_le_Phi tbC tbW 2 (mixLaw_isLawOn tbC (p := 1 / 2) (by norm_num)
      (by norm_num))).trans ?_
    refine Phi_mix_le (n := 3) tbC tbψ tbψ_spec tbW (by norm_num) ?_ ?_
    · rw [finrank_tbC, tb_card, tbW_four]; norm_num
    · rw [finrank_tbC, tb_card, tb_card_last]; norm_num
  · have h := le_limitL_of_costA tbC tbW (a := 2 / 3) (by norm_num) (by norm_num) (v := 7 / 2)
      fun N _ => tb_costA_ge N
    rwa [two_thirds] at h

theorem tb_aff_eq {N : ℕ} (hN : 1 ≤ N) : costAaff (ENNReal.ofReal (2 / 3)) tbC tbW N =
    (((N : ℝ) * limitLN N 2 tbC tbW : ℝ) : EReal) := by
  have h := costAaff_eq tbC tbW (a := 2 / 3) (by norm_num) (by norm_num) hN
  rwa [two_thirds] at h

theorem tb_limitLN_ge {N : ℕ} (hN : 1 ≤ N) : 7 / 2 ≤ limitLN N 2 tbC tbW := by
  rw [← tb_limitL]; exact limitL_le_limitLN tbC tbW 2 hN

theorem tb_limitLN_even {N : ℕ} (hN : 1 ≤ N) (h2 : Even N) : limitLN N 2 tbC tbW = 7 / 2 := by
  refine le_antisymm ?_ (tb_limitLN_ge hN)
  obtain ⟨j, hj⟩ := h2
  refine (limitLN_le_Phi tbC tbW 2 hN (mixLaw_isLawOnN tbC (p := 1 / 2) (z := j) (by norm_num)
    (by norm_num) (by rw [hj]; push_cast; ring))).trans ?_
  refine Phi_mix_le (n := 3) tbC tbψ tbψ_spec tbW (by norm_num) ?_ ?_
  · rw [finrank_tbC, tb_card, tbW_four]; norm_num
  · rw [finrank_tbC, tb_card, tb_card_last]; norm_num

/-- At `t = 2` the total affine cost is an integer. -/
theorem tb_int {N : ℕ} (hN : 1 ≤ N) : ∃ z : ℤ, (N : ℝ) * limitLN N 2 tbC tbW = z := by
  obtain ⟨μ, hμ, he, -⟩ := exists_PhiN_min tbC tbW 2 hN
  rw [← he]
  choose z hz using hμ.2
  obtain ⟨J, -, hJ⟩ := Finset.exists_mem_eq_sup' ⟨∅, empty_mem_cutSets 5⟩
    (fun J => (∑ V, μ V * (gapJ J V : ℝ)) - (wsum tbW J : ℝ))
  refine ⟨2 * (N * finrank (ZMod 2) tbC - ∑ V, z V * finrank (ZMod 2) V) +
    (∑ V, z V * gapJ J V - N * wsum tbW J), ?_⟩
  unfold Phi
  rw [hJ]
  push_cast
  simp only [← hz, mul_assoc, ← Finset.mul_sum]
  ring

theorem tb_limitLN_odd {N : ℕ} (h2 : Odd N) :
    (N : ℝ) * limitLN N 2 tbC tbW = (N : ℝ) * (7 / 2) + 1 / 2 := by
  have hN : 1 ≤ N := h2.pos
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  obtain ⟨j, hj⟩ := h2
  apply le_antisymm
  · have hjr : (N : ℝ) = 2 * j + 1 := by rw [hj]; push_cast; ring
    have hp1 : ((j : ℝ) + 1) / N ≤ 1 := by
      rw [div_le_one hN0, hjr]; have : (0 : ℝ) ≤ j := Nat.cast_nonneg j; linarith
    have h := (limitLN_le_Phi tbC tbW 2 hN (mixLaw_isLawOnN tbC (p := ((j : ℝ) + 1) / N)
      (z := j + 1) (by positivity) hp1 (by push_cast; field_simp))).trans
      (Phi_mix_le (n := 3) tbC tbψ tbψ_spec tbW (v := 3 + ((j : ℝ) + 1) / N) (by positivity)
        (by rw [finrank_tbC, tb_card, tbW_four]; push_cast; linarith)
        (by
          rw [finrank_tbC, tb_card, tb_card_last]; push_cast
          have : 1 / 2 ≤ ((j : ℝ) + 1) / N := by rw [le_div_iff₀ hN0, hjr]; linarith
          linarith))
    have h1 := mul_le_mul_of_nonneg_left h hN0.le
    have h3 : (N : ℝ) * (3 + ((j : ℝ) + 1) / N) = 3 * N + (j + 1) := by field_simp
    rw [h3] at h1
    linarith
  · obtain ⟨z, hz⟩ := tb_int hN
    have h1 := mul_le_mul_of_nonneg_left (tb_limitLN_ge hN) hN0.le
    rw [hz] at h1 ⊢
    have h3 : (7 * (N : ℤ)) ≤ 2 * z := by
      have : (7 * (N : ℝ)) ≤ 2 * z := by linarith
      exact_mod_cast this
    have h4 : 7 * (N : ℤ) + 1 ≤ 2 * z := by omega
    have h5 : 7 * (N : ℝ) + 1 ≤ 2 * z := by exact_mod_cast h4
    linarith

/-! ## The nonlinear one-copy chain -/

/-- `q(0) = 1/(3-√3) = (3+√3)/6`. -/
noncomputable def tbq : ℝ := (3 + √3) / 6

/-- Probability of the singleton cell, `1/(1+√3(2-√3)) = (1+√3)/4`. -/
noncomputable def tbρ : ℝ := (1 + √3) / 4

theorem tbq_eq : tbq = 1 / (3 - √3) := by
  unfold tbq
  have := sqrt3_bounds.2
  rw [eq_div_iff (by linarith)]
  linear_combination (-1 / 6) * sqrt3_sq

theorem tbρ_eq : tbρ = 1 / (1 + √3 * (2 - √3)) := by
  unfold tbρ
  have h := sqrt3_sq
  have hs := sqrt3_bounds.1
  have e : 1 + √3 * (2 - √3) = 2 * √3 - 2 := by linear_combination -h
  rw [e, eq_div_iff (by linarith)]
  linear_combination (1 / 2) * h

theorem tb_sum_two {A : Type*} [Fintype A] [DecidableEq A] [Zero A] {n : ℕ}
    (h : Fintype.card A = n + 1) (a b : ℝ) :
    ∑ z : A, (if z = 0 then a else b) = a + n * b := by
  rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, Finset.filter_eq' univ (0 : A),
    ite_eq_left (mem_univ _), Finset.card_singleton, one_smul, Finset.filter_ne' univ (0 : A),
    Finset.card_erase_of_mem (mem_univ _), Finset.card_univ, h, nsmul_eq_mul, Nat.add_sub_cancel]

/-- The four values of the output law on the source words. -/
noncomputable def tbQval (u : Fin 2 → ZMod 2) : ℝ :=
  if u = 0 then tbq ^ 3 * tbρ else tbq * (1 - tbq) ^ 2 * ((1 - tbρ) / 9)

theorem tb_chain : ∃ Q ∈ chainLaws (Blk (κN 1 tbκ)) (wN 1 tbW),
    ∀ u : Fin 2 → ZMod 2, Q (fun i k => tbEnc u i k.2) = tbQval u := by
  classical
  have hs := sqrt3_bounds
  have q0 : 0 ≤ tbq := by unfold tbq; linarith
  have q1 : 0 ≤ 1 - tbq := by unfold tbq; linarith
  have r0 : 0 ≤ tbρ := by unfold tbρ; linarith
  have r1 : 0 ≤ 1 - tbρ := by unfold tbρ; linarith
  let q : ∀ i : Fin 3, Blk (κN 1 tbκ) i.castSucc.castSucc → ℝ :=
    fun i z => if z = 0 then tbq else 1 - tbq
  let A : Fin 2 → Blk (κN 1 tbκ) (Fin.last 3).castSucc → ℝ :=
    fun g z => if g = 0 then (if z = 0 then tbρ else 0) else if z = 0 then 0 else (1 - tbρ) / 3
  let B : Fin 2 → Blk (κN 1 tbκ) (Fin.last (3 + 1)) → ℝ :=
    fun g z => if g = 0 then (if z = 0 then 1 else 0) else if z = 0 then 0 else 1 / 3
  have c1 : ∀ i : Fin 3, Fintype.card (Blk (κN 1 tbκ) i.castSucc.castSucc) = 1 + 1 := by
    intro i; fin_cases i <;> simp [tbSize]
  have c2 : Fintype.card (Blk (κN 1 tbκ) (Fin.last 3).castSucc) = 3 + 1 := by simp [tbSize]
  have c3 : Fintype.card (Blk (κN 1 tbκ) (Fin.last (3 + 1))) = 3 + 1 := by simp [tbSize]
  have hmem := mem_chainLaws_last (n := 3) (Z := Blk (κN 1 tbκ)) (w := wN 1 tbW) (M := 2)
    (by simp [wN, tbW]) q (fun i z => by simp only [q]; split_ifs <;> assumption)
    (fun i => by simp only [q]; rw [tb_sum_two (c1 i)]; push_cast; ring)
    A (fun g z => by simp only [A]; split_ifs <;> first | exact le_rfl | positivity)
    (by
      simp only [A, Fin.sum_univ_two]
      rw [Finset.sum_add_distrib]
      simp only [↓reduceIte, one_ne_zero]
      rw [tb_sum_two c2, tb_sum_two c2]; push_cast; ring)
    B (fun g z => by simp only [B]; split_ifs <;> norm_num)
    (fun g => by
      simp only [B]
      by_cases hg : g = 0
      · simp only [hg, ↓reduceIte]; rw [tb_sum_two c3]; push_cast; ring
      · simp only [hg, ↓reduceIte]; rw [tb_sum_two c3]; push_cast; ring)
  refine ⟨_, hmem, fun u => ?_⟩
  have z0 : ∀ i : Fin 5, ((fun k => tbEnc u i k.2) : Blk (κN 1 tbκ) i) = 0 ↔
      ∀ j, tbEnc u i j = 0 := fun i =>
    ⟨fun h j => congrFun h (0, j), fun h => funext fun k => h k.2⟩
  have key : (∏ i : Fin 3, q i (fun k => tbEnc u i.castSucc.castSucc k.2)) *
      ∑ g, A g (fun k => tbEnc u (Fin.last 3).castSucc k.2) *
        B g (fun k => tbEnc u (Fin.last (3 + 1)) k.2) = tbQval u := by
    rw [Fin.prod_univ_three, Fin.sum_univ_two]
    have b0 : ((fun k => tbEnc u ((0 : Fin 3).castSucc.castSucc) k.2) :
        Blk (κN 1 tbκ) (0 : Fin 3).castSucc.castSucc) = 0 ↔ u 0 = 0 :=
      (z0 _).trans ⟨fun h => h ⟨0, by decide⟩, fun h _ => h⟩
    have b1 : ((fun k => tbEnc u ((1 : Fin 3).castSucc.castSucc) k.2) :
        Blk (κN 1 tbκ) (1 : Fin 3).castSucc.castSucc) = 0 ↔ u 1 = 0 :=
      (z0 _).trans ⟨fun h => h ⟨0, by decide⟩, fun h _ => h⟩
    have b2 : ((fun k => tbEnc u ((2 : Fin 3).castSucc.castSucc) k.2) :
        Blk (κN 1 tbκ) (2 : Fin 3).castSucc.castSucc) = 0 ↔ u 0 + u 1 = 0 :=
      (z0 _).trans ⟨fun h => h ⟨0, by decide⟩, fun h _ => h⟩
    have hu : u = 0 ↔ u 0 = 0 ∧ u 1 = 0 :=
      ⟨fun h => by rw [h]; exact ⟨rfl, rfl⟩, fun h => by
        funext i; fin_cases i; exacts [h.1, h.2]⟩
    have b34 : ∀ i : Fin 5, 3 ≤ (i : ℕ) → (((fun k => tbEnc u i k.2) : Blk (κN 1 tbκ) i) = 0 ↔
        u = 0) := by
      intro i hi
      have hsz : tbSize i = 2 := by unfold tbSize; rw [ite_eq_right (by omega)]
      rw [z0, hu]
      have ev : ∀ j, tbEnc u i j = if (j : ℕ) = 0 then u 0 else u 1 := by
        intro j
        change (if (i : ℕ) = 0 then u 0 else if (i : ℕ) = 1 then u 1 else if (i : ℕ) = 2 then
          u 0 + u 1 else if (j : ℕ) = 0 then u 0 else u 1) = _
        rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
      constructor
      · intro h
        have h0 := h ⟨0, by omega⟩
        have h1 := h ⟨1, by omega⟩
        rw [ev] at h0 h1
        exact ⟨by simpa using h0, by simpa using h1⟩
      · rintro ⟨h0, h1⟩ j
        rw [ev, h0, h1]; simp
    simp only [q, A, B, b0, b1, b2, b34 _ (by decide : 3 ≤ (((Fin.last 3).castSucc : Fin 5) : ℕ)),
      b34 _ (by decide : 3 ≤ ((Fin.last (3 + 1) : Fin 5) : ℕ)), ↓reduceIte, one_ne_zero, tbQval]
    have bit : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
    simp only [hu]
    rcases bit (u 0) with h0 | h0 <;> rcases bit (u 1) with h1 | h1 <;> rw [h0, h1]
    · simp; left; ring
    · simp; ring
    · simp; ring
    · have : (1 : ZMod 2) + 1 = 0 := by decide
      simp [this]; ring
  exact key

/-- The affinity of the chain. -/
theorem tb_one_le :
    costA (ENNReal.ofReal (2 / 3)) tbC tbW 1 ≤ ((4 - Real.logb 2 tbM : ℝ) : EReal) := by
  classical
  obtain ⟨Q, hQ, hv⟩ := tb_chain
  refine (sInf_le (Set.mem_image_of_mem _ hQ)).trans ?_
  have hs := sqrt3_bounds
  have h3 := sqrt3_sq
  have hM1 := one_lt_tbM
  have hM0 : 0 < tbM := by linarith
  have hq : 0 < tbq := by unfold tbq; linarith
  have hQ0 : ∀ y, 0 ≤ Q y := by obtain ⟨c, rfl⟩ := hQ; exact c.law_isLaw.nonneg
  set M := √tbM with hMdef
  have hMpos : 0 < M := Real.sqrt_pos.2 hM0
  have hMsq : M ^ 2 = tbM := Real.sq_sqrt hM0.le
  -- the two square roots
  set s0 := M * tbρ with hs0
  set s1 := M * (1 - tbρ) with hs1
  have hρ : 0 < tbρ := by unfold tbρ; linarith
  have hρ1 : 0 < 1 - tbρ := by unfold tbρ; linarith
  have h2 : √3 ^ 2 = 3 := by rw [sq]; exact h3
  have h33 : √3 ^ 3 = 3 * √3 := by rw [pow_succ, h2]
  have e0 : s0 ^ 2 = tbq ^ 3 := by
    rw [hs0, mul_pow, hMsq]; unfold tbM tbρ tbq
    ring_nf; rw [h33, h2]; ring
  have e1 : s1 ^ 2 = 3 * (tbq * (1 - tbq) ^ 2) := by
    rw [hs1, mul_pow, hMsq]; unfold tbM tbρ tbq
    ring
  have hs0p : 0 < s0 := mul_pos hMpos hρ
  have hs1p : 0 < s1 := mul_pos hMpos hρ1
  have v0 : tbq ^ 3 * tbρ = s0 ^ 3 * M⁻¹ := by
    rw [← e0, hs0]; field_simp
  have v1 : tbq * (1 - tbq) ^ 2 * ((1 - tbρ) / 9) = (s1 / 3) ^ 3 * M⁻¹ := by
    have : tbq * (1 - tbq) ^ 2 = s1 ^ 2 / 3 := by rw [e1]; ring
    rw [this, hs1]; field_simp; norm_num
  set c := (M⁻¹) ^ ((1 : ℝ) / 3) with hc
  have cube : ∀ x : ℝ, 0 ≤ x → (x ^ 3 * M⁻¹) ^ ((1 : ℝ) / 3) = x * c := by
    intro x hx
    rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_natCast, ← Real.rpow_mul hx]
    norm_num
    exact Or.inl rfl
  -- lower bound for the affinity: restrict to the four source words
  let enc : (Fin 2 → ZMod 2) → Blocks (κN 1 tbκ) := fun u i k => tbEnc u i k.2
  have henc : Function.Injective enc := by
    intro u v h
    refine tbEnc_injective ?_
    funext i j
    exact congrFun (congrFun h i) (0, j)
  have hmem : ∀ u, enc u ∈ powN 1 tbC := fun u => (Submodule.mem_iInf _).2 fun _ => ⟨u, rfl⟩
  have hsrc : ∀ u, srcLaw (powN 1 tbC) (enc u) = (4 : ℝ)⁻¹ := by
    intro u
    rw [srcLaw_of_mem _ (hmem u), finrank_powN, finrank_tbC]; norm_num
  have haff : (4 : ℝ)⁻¹ ^ ((2 : ℝ) / 3) * (M * c) ≤
      renyiAffinity (2 / 3) (srcLaw (powN 1 tbC)) Q := by
    unfold renyiAffinity
    have h1 : ∑ y ∈ univ.image enc, srcLaw (powN 1 tbC) y ^ ((2 : ℝ) / 3) *
        Q y ^ (1 - (2 : ℝ) / 3) ≤ ∑ y, srcLaw (powN 1 tbC) y ^ ((2 : ℝ) / 3) *
        Q y ^ (1 - (2 : ℝ) / 3) :=
      Finset.sum_le_sum_of_subset_of_nonneg (subset_univ _) fun y _ _ =>
        mul_nonneg (Real.rpow_nonneg ((srcLaw_isLaw _).nonneg y) _) (Real.rpow_nonneg (hQ0 y) _)
    refine le_trans (le_of_eq ?_) h1
    rw [Finset.sum_image fun _ _ _ _ h => henc h]
    have h4 : ∀ u, srcLaw (powN 1 tbC) (enc u) ^ ((2 : ℝ) / 3) * Q (enc u) ^ (1 - (2 : ℝ) / 3) =
        (4 : ℝ)⁻¹ ^ ((2 : ℝ) / 3) * (if u = 0 then s0 * c else s1 / 3 * c) := by
      intro u
      rw [hsrc, show Q (enc u) = tbQval u from hv u, show 1 - (2 : ℝ) / 3 = 1 / 3 by norm_num]
      unfold tbQval
      split_ifs
      · rw [v0, cube _ hs0p.le]
      · rw [v1, cube _ (by positivity)]
    simp only [h4]
    rw [← Finset.mul_sum, tb_sum_two (n := 3) (by simp)]
    push_cast
    have : s0 * c + 3 * (s1 / 3 * c) = M * c := by rw [hs0, hs1]; ring
    rw [this]
  have hcpos : 0 < c := Real.rpow_pos_of_pos (by positivity) _
  have hlow : 0 < (4 : ℝ)⁻¹ ^ ((2 : ℝ) / 3) * (M * c) := by positivity
  have ht : (ENNReal.ofReal (2 / 3)).toReal = 2 / 3 := ENNReal.toReal_ofReal (by norm_num)
  change renyiDiv _ (srcLaw (powN 1 tbC)) Q ≤ _
  rw [renyiDiv_of_lt_one_of_pos (ofReal_lt_one_of (by norm_num))
    (by rw [ht]; exact hlow.trans_le haff), ht, EReal.coe_le_coe_iff]
  have hlog := Real.logb_le_logb_of_le (b := 2) (by norm_num) hlow haff
  have hval : Real.logb 2 ((4 : ℝ)⁻¹ ^ ((2 : ℝ) / 3) * (M * c)) =
      -(4 / 3) + 1 / 3 * Real.logb 2 tbM := by
    have h5 : Real.logb 2 (4 : ℝ)⁻¹ = -2 := by
      rw [Real.logb_inv, show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.logb_pow,
        Real.logb_self_eq_one (by norm_num)]; norm_num
    have h6 : Real.logb 2 tbM = 2 * Real.logb 2 M := by rw [← hMsq, Real.logb_pow]; norm_num
    rw [Real.logb_mul (by positivity) (by positivity), Real.logb_mul hMpos.ne' hcpos.ne', hc,
      Real.logb_rpow_eq_mul_logb_of_pos (by positivity),
      Real.logb_rpow_eq_mul_logb_of_pos (by positivity), h5, Real.logb_inv, h6]
    ring
  rw [hval] at hlog
  rw [div_le_iff_of_neg (by norm_num)]
  linarith

/-! ## Assembly -/

theorem tb_one_eq :
    costA (ENNReal.ofReal (2 / 3)) tbC tbW 1 = ((4 - Real.logb 2 tbM : ℝ) : EReal) :=
  le_antisymm tb_one_le tb_costA_one_ge

theorem tb_logb_bounds : 0 < Real.logb 2 tbM ∧ Real.logb 2 tbM < 1 / 2 := by
  have h1 := one_lt_tbM
  refine ⟨Real.logb_pos (by norm_num) h1, ?_⟩
  rw [Real.logb_lt_iff_lt_rpow (by norm_num) (by linarith), ← Real.sqrt_eq_rpow]
  exact tbM_lt.trans (Real.lt_sqrt_of_sq_lt (by norm_num))

/-- **Theorem 3.**  At order `2/3` (so `t = 2`) the two-bit source `(x, y, x+y, (x,y), (x,y))` with
budgets `(0,0,0,1)` satisfies `L = 7/2 < A_1 = 4 - log₂(2(3+√3)/9) < A_1^aff = 4`.  At even lengths
`A_N = A_N^aff = 7N/2`; at odd lengths `10^(-14) ≤ A_N - 7N/2 ≤ A_1 - 7/2` and
`A_N^aff = 7N/2 + 1/2`. -/
theorem theorem3_two_bit :
    limitL ((2 / 3) / (1 - 2 / 3)) tbC tbW = 7 / 2 ∧
    costA (ENNReal.ofReal (2 / 3)) tbC tbW 1 =
      ((4 - Real.logb 2 (2 * (3 + √3) / 9) : ℝ) : EReal) ∧
    costAaff (ENNReal.ofReal (2 / 3)) tbC tbW 1 = ((4 : ℝ) : EReal) ∧
    (7 / 2 : ℝ) < 4 - Real.logb 2 (2 * (3 + √3) / 9) ∧
    4 - Real.logb 2 (2 * (3 + √3) / 9) < (4 : ℝ) ∧
    (∀ N : ℕ, 1 ≤ N → Even N →
      costA (ENNReal.ofReal (2 / 3)) tbC tbW N = ((7 * N / 2 : ℝ) : EReal) ∧
      costAaff (ENNReal.ofReal (2 / 3)) tbC tbW N = ((7 * N / 2 : ℝ) : EReal)) ∧
    (∀ N : ℕ, Odd N →
      ((7 * N / 2 + 1 / 10 ^ 14 : ℝ) : EReal) ≤ costA (ENNReal.ofReal (2 / 3)) tbC tbW N ∧
      costA (ENNReal.ofReal (2 / 3)) tbC tbW N ≤
        ((7 * N / 2 + ((4 - Real.logb 2 (2 * (3 + √3) / 9)) - 7 / 2) : ℝ) : EReal) ∧
      costAaff (ENNReal.ofReal (2 / 3)) tbC tbW N = ((7 * N / 2 + 1 / 2 : ℝ) : EReal)) := by
  have hb := tb_logb_bounds
  have hone := tb_one_eq
  have heven : ∀ N : ℕ, 1 ≤ N → Even N →
      costA (ENNReal.ofReal (2 / 3)) tbC tbW N = ((7 * N / 2 : ℝ) : EReal) ∧
      costAaff (ENNReal.ofReal (2 / 3)) tbC tbW N = ((7 * N / 2 : ℝ) : EReal) := by
    intro N hN h2
    have e : (N : ℝ) * (7 / 2) = 7 * N / 2 := by ring
    have h1 := tb_aff_eq hN
    rw [tb_limitLN_even hN h2, e] at h1
    have h3 := tb_costA_ge N
    rw [e] at h3
    exact ⟨le_antisymm ((costA_le_costAaff tbC tbW _ N).trans h1.le) h3, h1⟩
  have hoddaff : ∀ N : ℕ, Odd N →
      costAaff (ENNReal.ofReal (2 / 3)) tbC tbW N = ((7 * N / 2 + 1 / 2 : ℝ) : EReal) := by
    intro N h2
    rw [tb_aff_eq h2.pos, tb_limitLN_odd h2]
    congr 1; ring
  refine ⟨by rw [two_thirds]; exact tb_limitL, hone, ?_, ?_, ?_, heven, ?_⟩
  · rw [hoddaff 1 (by decide)]; norm_num
  · change _ < 4 - Real.logb 2 tbM; linarith [hb.2]
  · change 4 - Real.logb 2 tbM < 4; linarith [hb.1]
  · intro N h2
    refine ⟨?_, ?_, hoddaff N h2⟩
    · have := tb_costA_odd_ge (N := N) (by
        rw [← even_iff_two_dvd]; exact Nat.not_even_iff_odd.2 h2)
      have e : (N : ℝ) * (7 / 2) + 1 / 10 ^ 14 = 7 * N / 2 + 1 / 10 ^ 14 := by ring
      rwa [e] at this
    · obtain ⟨j, hj⟩ := h2
      by_cases hj0 : j = 0
      · subst hj0
        rw [hj]
        refine hone.le.trans (le_of_eq ?_)
        congr 1; change 4 - Real.logb 2 tbM = 7 * _ / 2 + (4 - Real.logb 2 tbM - 7 / 2)
        push_cast; ring
      · have h1 := (heven (2 * j) (by omega) (by simp)).1
        have h3 := costA_add_le tbC tbW (a := 2 / 3) (by norm_num) (by norm_num) (2 * j) 1 h1 hone
        rw [hj]
        refine h3.trans (le_of_eq ?_)
        congr 1; change _ = 7 * _ / 2 + (4 - Real.logb 2 tbM - 7 / 2)
        push_cast; ring

end AffineMemory
