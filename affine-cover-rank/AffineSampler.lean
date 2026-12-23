import Walsh

/-! # Isolation by a random affine sample -/

namespace AffineCoverRank.Flats

open Finset

variable {n l : ℕ}

private noncomputable local instance : Fintype (Cube l →ₗ[ZMod 2] Cube n) :=
  Fintype.ofInjective (fun A : Cube l →ₗ[ZMod 2] Cube n => ⇑A)
    (fun _ _ h => LinearMap.ext (congrFun h))

private lemma translate_hits (T : Finset (Cube n)) (a : Cube n) :
    (∑ b, if a + b ∈ T then (1 : ℝ) else 0) = T.card := by
  calc
    _ = ∑ x, if x ∈ T then (1 : ℝ) else 0 :=
      Fintype.sum_equiv (Equiv.addLeft a) _ _ (fun _ => rfl)
    _ = _ := by rw [sum_boole, filter_mem_eq_inter, univ_inter]

/-- Evaluation at a nonzero vector is uniform: a rank-one perturbation translates
its value by any prescribed vector. -/
private lemma uniform_hits (d : Cube l) (hd : d ≠ 0) (x : Cube n) (T : Finset (Cube n)) :
    (2 : ℝ) ^ n * (∑ A : Cube l →ₗ[ZMod 2] Cube n, if A d + x ∈ T then (1 : ℝ) else 0) =
      Fintype.card (Cube l →ₗ[ZMod 2] Cube n) * (T.card : ℝ) := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hd
  have hdi : d i = 1 := (zmod2_cases _).resolve_left hi
  let f (v : Cube n) : ℝ := if v ∈ T then 1 else 0
  have shift (v : Cube n) :
      (∑ A : Cube l →ₗ[ZMod 2] Cube n, f (A d + x)) =
      ∑ A : Cube l →ₗ[ZMod 2] Cube n, f (A d + v) := by
    let P : Cube l →ₗ[ZMod 2] ZMod 2 := LinearMap.proj i
    let R := P.smulRight (x - v)
    have hR : R d = x - v := by change d i • (x - v) = _; rw [hdi, one_smul]
    refine Fintype.sum_equiv (Equiv.addRight R) _ _ (fun A => ?_)
    simp only [Equiv.coe_addRight, LinearMap.add_apply, hR, add_assoc, sub_add_cancel]
  calc
    _ = ∑ _ : Cube n, ∑ A : Cube l →ₗ[ZMod 2] Cube n, f (A d + x) := by
      rw [sum_const, card_univ, nsmul_eq_mul, card_cube]
    _ = ∑ v : Cube n, ∑ A : Cube l →ₗ[ZMod 2] Cube n, f (A d + v) :=
      sum_congr rfl (fun v _ => shift v)
    _ = _ := by
      rw [sum_comm]
      simp only [f, translate_hits, sum_const, card_univ, nsmul_eq_mul]

/-- At a fixed image `x`, at least half the linear parts avoid every forbidden
image from a nonzero displacement. -/
private lemma safe_count (x : Cube n) (T : Finset (Cube n))
    (small : 2 * (2 : ℝ) ^ l * T.card ≤ 2 ^ n) :
    (Fintype.card (Cube l →ₗ[ZMod 2] Cube n) : ℝ) ≤
      2 * ∑ A : Cube l →ₗ[ZMod 2] Cube n,
        if ∀ d : Cube l, d ≠ 0 → A d + x ∉ T then (1 : ℝ) else 0 := by
  let bad (A : Cube l →ₗ[ZMod 2] Cube n) (d : Cube l) : ℝ :=
    if d ≠ 0 ∧ A d + x ∈ T then 1 else 0
  let N : ℝ := Fintype.card (Cube l →ₗ[ZMod 2] Cube n)
  have hN : 0 ≤ N := Nat.cast_nonneg _
  have hbad : 2 * (∑ A, ∑ d, bad A d) ≤ N := by
    apply le_of_mul_le_mul_left _ (show (0 : ℝ) < 2 ^ n by positivity)
    rw [sum_comm, ← mul_assoc, mul_sum]
    calc
      _ ≤ ∑ _ : Cube l, 2 * (N * T.card) := by
        refine sum_le_sum (fun d _ => ?_)
        by_cases hd : d = 0
        · simp [bad, hd]; positivity
        · simp only [bad, hd, ne_eq, not_false_eq_true, true_and]
          rw [mul_comm ((2 : ℝ) ^ n), mul_assoc, uniform_hits d hd]
      _ = N * (2 * 2 ^ l * T.card) := by
        rw [sum_const, card_univ, nsmul_eq_mul, card_cube]; ring
      _ ≤ _ := by rw [mul_comm N]; exact mul_le_mul_of_nonneg_right small hN
  have hcover : N ≤ (∑ A : Cube l →ₗ[ZMod 2] Cube n,
      if ∀ d : Cube l, d ≠ 0 → A d + x ∉ T then (1 : ℝ) else 0) + ∑ A, ∑ d, bad A d := by
    rw [← sum_add_distrib]
    calc
      N = ∑ _ : Cube l →ₗ[ZMod 2] Cube n, (1 : ℝ) := by simp [N]
      _ ≤ _ := by
        refine sum_le_sum (fun A _ => ?_)
        have hnonneg (d : Cube l) (_ : d ∈ univ) : 0 ≤ bad A d := by
          unfold bad; split <;> norm_num
        split_ifs with h
        · exact le_add_of_nonneg_right (sum_nonneg hnonneg)
        · push Not at h
          obtain ⟨d, hd, hmem⟩ := h
          rw [zero_add]
          simpa [bad, hd, hmem] using single_le_sum hnonneg (mem_univ d)
  change N ≤ _
  linarith only [hcover, hbad]

/-- An affine sample contains many points of `S` whose forbidden sets miss
all other sampled points. -/
theorem isolate_sample (S : Finset (Cube n)) (B : Cube n → Finset (Cube n))
    (small : ∀ x ∈ S, 2 * (2 : ℝ) ^ l * (B x).card ≤ 2 ^ n) :
    ∃ (A : Cube l →ₗ[ZMod 2] Cube n) (b : Cube n) (J : Finset (Cube l)),
      (2 : ℝ) ^ l * S.card ≤ 2 * 2 ^ n * J.card ∧
      (∀ y ∈ J, A y + b ∈ S) ∧
      (∀ y ∈ J, ∀ y' ∈ J, y ≠ y' → A y' + b ∉ B (A y + b)) := by
  let G (A : Cube l →ₗ[ZMod 2] Cube n) := S.filter fun x => ∀ d, d ≠ 0 → A d + x ∉ B x
  have avg : (∑ _ : Cube l →ₗ[ZMod 2] Cube n, (S.card : ℝ)) ≤ ∑ A, 2 * ((G A).card : ℝ) := by
    simp only [G, ← sum_boole, ← mul_sum]
    rw [sum_comm (s := univ) (t := S), mul_sum]
    rw [sum_const, card_univ, nsmul_eq_mul, mul_comm]
    conv_lhs => rw [← nsmul_eq_mul, ← sum_const]
    exact sum_le_sum (fun x hx => safe_count x (B x) (small x hx))
  obtain ⟨A, _, hA⟩ := exists_le_of_sum_le univ_nonempty avg
  let J (b : Cube n) := univ.filter fun y => A y + b ∈ G A
  have hits : (∑ b, ((J b).card : ℝ)) = 2 ^ l * (G A).card := by
    simp only [J, ← sum_boole]
    rw [sum_comm]
    simp only [translate_hits, sum_const, card_univ, nsmul_eq_mul, card_cube]
  have avg' : (∑ _ : Cube n, (2 : ℝ) ^ l * S.card) ≤ ∑ b, 2 * 2 ^ n * ((J b).card : ℝ) := by
    rw [sum_const, card_univ, nsmul_eq_mul, card_cube, ← mul_sum, hits]
    calc
      _ ≤ 2 ^ n * (2 ^ l * (2 * ((G A).card : ℝ))) := by gcongr
      _ = _ := by ring
  obtain ⟨b, _, hb⟩ := exists_le_of_sum_le univ_nonempty avg'
  refine ⟨A, b, J b, hb, fun y hy => (mem_filter.mp (mem_filter.mp hy).2).1, ?_⟩
  intro y hy y' _ hne
  have h := (mem_filter.mp (mem_filter.mp hy).2).2 (y' - y) (sub_ne_zero.mpr hne.symm)
  rwa [map_sub, ← add_assoc, sub_add_cancel] at h

/-- Distinct bad answers can be separated with twice their logarithmic
cardinality in linear bits. Counting only off-diagonal pairs makes the
non-strict bound on the size of the target sufficient. -/
theorem separate_answers (B : Finset (Cube l)) (bound : B.card ^ 2 ≤ 2 ^ n) :
    ∃ A : Cube l →ₗ[ZMod 2] Cube n, Set.InjOn A (B : Set (Cube l)) := by
  classical
  by_cases hB : B = ∅
  · exact ⟨0,by simp [hB]⟩
  let D := B.offDiag
  have small : (D.card : ℝ) < 2 ^ n := by
    have h : D.card < 2 ^ n := by
      rw [show D.card = _ from B.offDiag_card]
      rw [pow_two] at bound
      have := card_pos.mpr (nonempty_iff_ne_empty.mpr hB)
      have : 0 < (2:ℕ)^n := by positivity
      omega
    exact_mod_cast h
  let N : ℝ := Fintype.card (Cube l →ₗ[ZMod 2] Cube n)
  let bad (p : Cube l × Cube l) (A : Cube l →ₗ[ZMod 2] Cube n) : ℝ :=
    if A (p.1 - p.2) = 0 then 1 else 0
  have total : (2:ℝ)^n * (∑ A, ∑ p ∈ D, bad p A) = D.card * N := by
    rw [sum_comm,mul_sum]
    have each (p) (hp : p ∈ D) : (2:ℝ)^n * ∑ A, bad p A = N := by
      have ne := (mem_offDiag.mp hp).2.2
      simpa [N,bad] using uniform_hits (p.1 - p.2) (sub_ne_zero.mpr ne)
        (0 : Cube n) {0}
    rw [sum_congr rfl each,sum_const,nsmul_eq_mul]
  by_contra! fail
  have lower : N ≤ ∑ A, ∑ p ∈ D, bad p A := by
    calc
      N = ∑ _ : Cube l →ₗ[ZMod 2] Cube n, (1:ℝ) := by simp [N]
      _ ≤ _ := by
        apply sum_le_sum
        intro A _
        have f := fail A
        unfold Set.InjOn at f
        push Not at f
        obtain ⟨x,hx,y,hy,eq,ne⟩ := f
        have hxy : (x,y) ∈ D := mem_offDiag.mpr ⟨hx,hy,ne⟩
        simpa [bad,map_sub,eq] using
          (single_le_sum (f := fun p => bad p A) (fun p _ => by unfold bad; split <;> norm_num) hxy)
  have pos : 0 < N := by unfold N; exact_mod_cast Fintype.card_pos
  exact (not_lt_of_ge ((mul_le_mul_of_nonneg_left lower (by positivity : (0:ℝ) ≤ 2^n)).trans_eq
    total)) (mul_lt_mul_of_pos_right small pos)

end AffineCoverRank.Flats
