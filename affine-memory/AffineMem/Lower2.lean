module

public import AffineMem.Lower1

/-! # Lower bound of Theorem 1, part 2

Facts about `renyiDiv` (the variational formula (2), Jensen, the pointwise form at `∞`) and the
entropy facts for laws supported on a linear source. -/

@[expose] public section

namespace AffineMemory

open Finset Module

/-! ## Rényi divergences -/

section Renyi

variable {X : Type*} [Fintype X] {P Q F R : X → ℝ}

theorem renyiDiv_top_of_absCont (h : AbsCont P Q) :
    renyiDiv ⊤ P Q = ⨆ x : {x // 0 < P x}, ((Real.logb 2 (P x / Q x) : ℝ) : EReal) := by
  unfold renyiDiv
  rw [ite_eq_left rfl, ite_eq_left h]

theorem renyiDiv_top_of_not_absCont (h : ¬ AbsCont P Q) : renyiDiv ⊤ P Q = ⊤ := by
  unfold renyiDiv
  rw [ite_eq_left rfl, ite_eq_right h]

theorem renyiDiv_one : renyiDiv 1 P Q = klDiv1 P Q := by
  unfold renyiDiv
  rw [ite_eq_right ENNReal.one_ne_top, ite_eq_left rfl]

theorem klDiv1_of_absCont (h : AbsCont P Q) : klDiv1 P Q = ((finiteKL P Q : ℝ) : EReal) := by
  unfold klDiv1
  rw [ite_eq_left h]

theorem klDiv1_of_not_absCont (h : ¬ AbsCont P Q) : klDiv1 P Q = ⊤ := by
  unfold klDiv1
  rw [ite_eq_right h]

theorem renyiDiv_of_lt_one_of_pos {α : ENNReal} (h1 : α < 1)
    (hz : 0 < renyiAffinity α.toReal P Q) :
    renyiDiv α P Q =
      ((Real.logb 2 (renyiAffinity α.toReal P Q) / (α.toReal - 1) : ℝ) : EReal) := by
  unfold renyiDiv
  rw [ite_eq_right (h1.trans ENNReal.one_lt_top).ne, ite_eq_right h1.ne, ite_eq_left h1, ite_eq_left hz]

theorem renyiDiv_of_lt_one_of_not_pos {α : ENNReal} (h1 : α < 1)
    (hz : ¬ 0 < renyiAffinity α.toReal P Q) : renyiDiv α P Q = ⊤ := by
  unfold renyiDiv
  rw [ite_eq_right (h1.trans ENNReal.one_lt_top).ne, ite_eq_right h1.ne, ite_eq_left h1, ite_eq_right hz]

theorem renyiDiv_of_one_lt_of_absCont {α : ENNReal} (h1 : 1 < α) (ht : α ≠ ⊤)
    (h : AbsCont P Q) :
    renyiDiv α P Q =
      ((Real.logb 2 (renyiAffinity α.toReal P Q) / (α.toReal - 1) : ℝ) : EReal) := by
  unfold renyiDiv
  rw [ite_eq_right ht, ite_eq_right h1.ne', ite_eq_right (not_lt.2 h1.le), ite_eq_left h]

theorem renyiDiv_of_one_lt_of_not_absCont {α : ENNReal} (h1 : 1 < α) (ht : α ≠ ⊤)
    (h : ¬ AbsCont P Q) : renyiDiv α P Q = ⊤ := by
  unfold renyiDiv
  rw [ite_eq_right ht, ite_eq_right h1.ne', ite_eq_right (not_lt.2 h1.le), ite_eq_right h]

theorem ofReal_lt_one_of {a : ℝ} (ha1 : a < 1) : ENNReal.ofReal a < 1 := by
  rw [← ENNReal.ofReal_one]
  exact (ENNReal.ofReal_lt_ofReal_iff one_pos).2 ha1

theorem exists_pos_of_isLaw (hR : IsLaw R) : ∃ x, 0 < R x := by
  obtain ⟨x, _, hx⟩ := exists_ne_zero_of_sum_ne_zero (hR.sum_one.trans_ne one_ne_zero)
  exact ⟨x, (hR.nonneg x).lt_of_ne hx.symm⟩

/-- Variational formula (2), the inequality: every admissible `R` gives an upper bound. -/
theorem renyiDiv_le_variational {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hF : IsLaw F)
    (hQ : IsLaw Q) (hR : IsLaw R) (hRF : AbsCont R F) (hRQ : AbsCont R Q) :
    renyiDiv (ENNReal.ofReal a) F Q ≤
      ((a / (1 - a) * finiteKL R F + finiteKL R Q : ℝ) : EReal) := by
  have hfeas : RenyiFeasible F Q R :=
    ⟨hR.nonneg, hR.sum_one, fun x hx => ⟨hRF x hx, hRQ x hx⟩⟩
  obtain ⟨x, hx⟩ := exists_pos_of_isLaw hR
  have hz : 0 < renyiAffinity a F Q :=
    (renyiAffinity_pos_iff ha0 ha1 hF.nonneg hQ.nonneg).2 ⟨x, hRF x hx, hRQ x hx⟩
  have hz' : 0 < renyiAffinity (ENNReal.ofReal a).toReal F Q := by
    rwa [ENNReal.toReal_ofReal ha0.le]
  rw [renyiDiv_of_lt_one_of_pos (ofReal_lt_one_of ha1) hz', ENNReal.toReal_ofReal ha0.le,
    EReal.coe_le_coe_iff]
  exact (renyi_variational ha0 ha1 hF.nonneg hQ.nonneg hz).2 ⟨R, hfeas, rfl⟩

/-- Variational formula (2), attainment by the tilted law when the affinity is positive. -/
theorem exists_variational_eq {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hF : IsLaw F)
    (hQ : IsLaw Q) (hz : 0 < renyiAffinity a F Q) :
    ∃ R : X → ℝ, IsLaw R ∧ AbsCont R F ∧ AbsCont R Q ∧
      renyiDiv (ENNReal.ofReal a) F Q =
        ((a / (1 - a) * finiteKL R F + finiteKL R Q : ℝ) : EReal) := by
  have ht := renyiTilt_feasible ha0 ha1 hF.nonneg hQ.nonneg hz
  have hz' : 0 < renyiAffinity (ENNReal.ofReal a).toReal F Q := by
    rwa [ENNReal.toReal_ofReal ha0.le]
  refine ⟨renyiTilt a F Q, ⟨ht.nonneg, ht.sum_eq_one⟩, fun x hx => (ht.support x hx).1,
    fun x hx => (ht.support x hx).2, ?_⟩
  rw [renyiDiv_of_lt_one_of_pos (ofReal_lt_one_of ha1) hz', ENNReal.toReal_ofReal ha0.le,
    renyiTilt_attains ha0 ha1 hF.nonneg hQ.nonneg hz]
  rfl

/-- Below order one the divergence is infinite exactly for disjoint supports. -/
theorem renyiDiv_eq_top_iff {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hF : IsLaw F)
    (hQ : IsLaw Q) :
    renyiDiv (ENNReal.ofReal a) F Q = ⊤ ↔ ¬ ∃ x, 0 < F x ∧ 0 < Q x := by
  rw [← renyiAffinity_pos_iff ha0 ha1 hF.nonneg hQ.nonneg]
  by_cases hz : 0 < renyiAffinity a F Q
  · have hz' : 0 < renyiAffinity (ENNReal.ofReal a).toReal F Q := by
      rwa [ENNReal.toReal_ofReal ha0.le]
    rw [renyiDiv_of_lt_one_of_pos (ofReal_lt_one_of ha1) hz']
    simp [hz]
  · have hz' : ¬ 0 < renyiAffinity (ENNReal.ofReal a).toReal F Q := by
      rwa [ENNReal.toReal_ofReal ha0.le]
    rw [renyiDiv_of_lt_one_of_not_pos (ofReal_lt_one_of ha1) hz']
    simp [hz]

theorem finiteKL_eq_sum_logb (P Q : X → ℝ) :
    finiteKL P Q = ∑ x, P x * Real.logb 2 (P x / Q x) := by
  unfold finiteKL Real.logb
  rw [sum_div]
  exact sum_congr rfl fun x _ => (mul_div_assoc _ _ _)

theorem klDiv1_nonneg (hP : IsLaw P) (hQ : IsLaw Q) : 0 ≤ klDiv1 P Q := by
  by_cases h : AbsCont P Q
  · rw [klDiv1_of_absCont h]
    exact_mod_cast finiteKL_nonneg hP.nonneg hP.sum_one hQ.nonneg hQ.sum_one h
  · rw [klDiv1_of_not_absCont h]
    exact le_top

/-- For orders at least one the Rényi divergence dominates relative entropy (Jensen), including
order `∞`. -/
theorem klDiv1_le_renyiDiv (hP : IsLaw P) {α : ENNReal} (h1 : 1 ≤ α) :
    klDiv1 P Q ≤ renyiDiv α P Q := by
  classical
  rcases eq_or_lt_of_le h1 with rfl | h1
  · rw [renyiDiv_one]
  by_cases ht : α = ⊤
  · subst ht
    by_cases h : AbsCont P Q
    · rw [klDiv1_of_absCont h, renyiDiv_top_of_absCont h]
      obtain ⟨x₁, hx₁⟩ := exists_pos_of_isLaw hP
      have hne : (univ.filter fun x => 0 < P x).Nonempty := ⟨x₁, by simp [hx₁]⟩
      obtain ⟨x₀, hx₀, hmax⟩ :=
        Finset.exists_max_image _ (fun x => Real.logb 2 (P x / Q x)) hne
      have hx₀' : 0 < P x₀ := (mem_filter.1 hx₀).2
      refine le_iSup_of_le (⟨x₀, hx₀'⟩ : {x // 0 < P x}) (EReal.coe_le_coe_iff.2 ?_)
      rw [finiteKL_eq_sum_logb]
      calc ∑ x, P x * Real.logb 2 (P x / Q x)
          ≤ ∑ x, P x * Real.logb 2 (P x₀ / Q x₀) := by
            refine sum_le_sum fun x _ => ?_
            rcases (hP.nonneg x).eq_or_lt with hz | hx
            · simp [← hz]
            · exact mul_le_mul_of_nonneg_left (hmax x (by simp [hx])) hx.le
        _ = Real.logb 2 (P x₀ / Q x₀) := by rw [← sum_mul, hP.sum_one, one_mul]
    · rw [renyiDiv_top_of_not_absCont h]
      exact le_top
  · by_cases h : AbsCont P Q
    · rw [klDiv1_of_absCont h, renyiDiv_of_one_lt_of_absCont h1 ht h, EReal.coe_le_coe_iff]
      have ha : 1 < α.toReal := by
        have := (ENNReal.toReal_lt_toReal ENNReal.one_ne_top ht).2 h1
        simpa using this
      set a := α.toReal with haa
      have ha' : 0 < a - 1 := by linarith
      have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
      rw [le_div_iff₀ ha']
      set z : X → ℝ := fun x => if 0 < P x then (P x / Q x) ^ (a - 1) else 1 with hz
      have hzpos : ∀ x, 0 < z x := by
        intro x
        simp only [hz]
        split
        · rename_i hx
          exact Real.rpow_pos_of_pos (div_pos hx (h x hx)) _
        · exact one_pos
      have hJ := (strictConcaveOn_log_Ioi.concaveOn).le_map_sum (t := univ) (w := P) (p := z)
        (fun x _ => hP.nonneg x) hP.sum_one (fun x _ => hzpos x)
      simp only [smul_eq_mul] at hJ
      have e1 : ∑ x, P x * Real.log (z x) = (a - 1) * ∑ x, P x * Real.log (P x / Q x) := by
        rw [mul_sum]
        refine sum_congr rfl fun x _ => ?_
        rcases (hP.nonneg x).eq_or_lt with hx | hx
        · simp [← hx]
        · simp only [hz, ite_eq_left hx]
          rw [Real.log_rpow (div_pos hx (h x hx))]
          ring
      have e2 : ∑ x, P x * z x = renyiAffinity a P Q := by
        unfold renyiAffinity
        refine sum_congr rfl fun x _ => ?_
        rcases (hP.nonneg x).eq_or_lt with hx | hx
        · rw [← hx, Real.zero_rpow (by linarith : a ≠ 0)]
          simp
        · have hq := h x hx
          simp only [hz, ite_eq_left hx]
          rw [Real.div_rpow hx.le hq.le, Real.rpow_sub_one hx.ne',
            show (1 : ℝ) - a = -(a - 1) by ring, Real.rpow_neg hq.le]
          have := (Real.rpow_pos_of_pos hq (a - 1)).ne'
          field_simp
      rw [e1, e2] at hJ
      unfold finiteKL Real.logb
      rw [div_mul_eq_mul_div, div_le_div_iff_of_pos_right h2]
      linarith
    · rw [renyiDiv_of_one_lt_of_not_absCont h1 ht h]
      exact le_top

theorem renyiAffinity_le_one {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hP : IsLaw P)
    (hQ : IsLaw Q) : renyiAffinity a P Q ≤ 1 := by
  unfold renyiAffinity
  calc ∑ x, P x ^ a * Q x ^ (1 - a) ≤ ∑ x, (a * P x + (1 - a) * Q x) :=
        sum_le_sum fun x _ => Real.geom_mean_le_arith_mean2_weighted ha0 (by linarith)
          (hP.nonneg x) (hQ.nonneg x) (by ring)
    _ = 1 := by
        rw [sum_add_distrib, ← mul_sum, ← mul_sum, hP.sum_one, hQ.sum_one]
        ring

theorem renyiAffinity_nonneg (a : ℝ) (hP : IsLaw P) (hQ : IsLaw Q) :
    0 ≤ renyiAffinity a P Q :=
  sum_nonneg fun x _ =>
    mul_nonneg (Real.rpow_nonneg (hP.nonneg x) _) (Real.rpow_nonneg (hQ.nonneg x) _)

/-- Rényi divergences of laws are nonnegative. -/
theorem renyiDiv_nonneg (hP : IsLaw P) (hQ : IsLaw Q) {α : ENNReal} (h0 : 0 < α) :
    0 ≤ renyiDiv α P Q := by
  rcases le_or_gt 1 α with h1 | h1
  · exact (klDiv1_nonneg hP hQ).trans (klDiv1_le_renyiDiv hP h1)
  · have ht : α ≠ ⊤ := (h1.trans ENNReal.one_lt_top).ne
    have ha0 : 0 < α.toReal := ENNReal.toReal_pos h0.ne' ht
    have ha1 : α.toReal < 1 := by
      have := (ENNReal.toReal_lt_toReal ht ENNReal.one_ne_top).2 h1
      simpa using this
    by_cases hz : 0 < renyiAffinity α.toReal P Q
    · rw [renyiDiv_of_lt_one_of_pos h1 hz]
      have hl : Real.logb 2 (renyiAffinity α.toReal P Q) ≤ 0 :=
        Real.logb_nonpos (by norm_num) hz.le (renyiAffinity_le_one ha0.le ha1.le hP hQ)
      exact_mod_cast div_nonneg_of_nonpos hl (by linarith)
    · rw [renyiDiv_of_lt_one_of_not_pos h1 hz]
      exact le_top

/-- The divergence of order `∞` is the least pointwise price. -/
theorem renyiDiv_top_le_iff (hP : IsLaw P) (hQ : IsLaw Q) (d : ℝ) :
    renyiDiv ⊤ P Q ≤ (d : EReal) ↔ ∀ x, P x ≤ (2 : ℝ) ^ d * Q x := by
  have h2 : (1 : ℝ) < 2 := by norm_num
  have hpow : 0 < (2 : ℝ) ^ d := Real.rpow_pos_of_pos (by norm_num) d
  constructor
  · intro h x
    by_cases hac : AbsCont P Q
    · rw [renyiDiv_top_of_absCont hac] at h
      rcases (hP.nonneg x).eq_or_lt with hx | hx
      · rw [← hx]
        exact mul_nonneg hpow.le (hQ.nonneg x)
      · have h' := (le_iSup (fun x : {x // 0 < P x} =>
          ((Real.logb 2 (P x / Q x) : ℝ) : EReal)) ⟨x, hx⟩).trans h
        have hq := hac x hx
        have h'' := (Real.logb_le_iff_le_rpow h2 (div_pos hx hq)).1 (EReal.coe_le_coe_iff.1 h')
        exact (div_le_iff₀ hq).1 h''
    · rw [renyiDiv_top_of_not_absCont hac] at h
      exact absurd (top_le_iff.1 h) (EReal.coe_ne_top d)
  · intro h
    have hac : AbsCont P Q := fun x hx =>
      pos_of_mul_pos_right (hx.trans_le (h x)) hpow.le
    rw [renyiDiv_top_of_absCont hac]
    refine iSup_le ?_
    rintro ⟨x, hx⟩
    have hq := hac x hx
    exact EReal.coe_le_coe_iff.2
      ((Real.logb_le_iff_le_rpow h2 (div_pos hx hq)).2 ((div_le_iff₀ hq).2 (h x)))

end Renyi

/-! ## Entropy of laws supported on a linear source -/

section Source

variable {s : ℕ} {κ : Fin s → Type} [∀ i, Fintype (κ i)] [∀ i, DecidableEq (κ i)]

theorem ncard_eq_card_filter {X : Type*} [Fintype X] (S : Set X) [DecidablePred (· ∈ S)] :
    S.ncard = (univ.filter (· ∈ S)).card := by
  rw [← Set.ncard_coe_finset]
  congr 1
  ext x
  simp

theorem unifOn_isLaw {X : Type*} [Fintype X] {S : Set X} (hS : S.Nonempty) :
    IsLaw (unifOn S) := by
  classical
  constructor
  · intro x
    unfold unifOn
    split
    · positivity
    · exact le_rfl
  · unfold unifOn
    rw [sum_ite, sum_const_zero, add_zero, sum_const, nsmul_eq_mul, ← ncard_eq_card_filter]
    have : (S.ncard : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.2 ((Set.ncard_pos (Set.toFinite S)).2 hS).ne'
    exact mul_inv_cancel₀ this

omit [∀ i, DecidableEq (κ i)] in
theorem ncard_submodule (C : Submodule (ZMod 2) (Blocks κ)) :
    (C : Set (Blocks κ)).ncard = 2 ^ finrank (ZMod 2) C := by
  have h1 : (C : Set (Blocks κ)).ncard = Nat.card C := (Nat.card_coe_set_eq _).symm
  have : Fintype C := Fintype.ofFinite _
  rw [h1, Nat.card_eq_fintype_card, Module.card_eq_pow_finrank (K := ZMod 2), ZMod.card]

theorem srcLaw_isLaw (C : Submodule (ZMod 2) (Blocks κ)) : IsLaw (srcLaw C) :=
  unifOn_isLaw ⟨0, C.zero_mem⟩

omit [∀ i, DecidableEq (κ i)] in
theorem srcLaw_of_mem (C : Submodule (ZMod 2) (Blocks κ)) {x : Blocks κ} (hx : x ∈ C) :
    srcLaw C x = ((2 : ℝ) ^ finrank (ZMod 2) C)⁻¹ := by
  unfold srcLaw unifOn
  rw [ite_eq_left (by exact hx), ncard_submodule]
  push_cast
  rfl

omit [∀ i, Fintype (κ i)] [∀ i, DecidableEq (κ i)] in
theorem mem_of_srcLaw_pos (C : Submodule (ZMod 2) (Blocks κ)) {x : Blocks κ}
    (hx : 0 < srcLaw C x) : x ∈ C := by
  by_contra h
  unfold srcLaw unifOn at hx
  rw [ite_eq_right (by exact h)] at hx
  exact lt_irrefl _ hx

/-- (d) For `R` supported on `C`: `D_1(R‖F) = k - H(R)`. -/
theorem finiteKL_srcLaw (C : Submodule (ZMod 2) (Blocks κ)) {R : Blocks κ → ℝ} (hR : IsLaw R)
    (hac : AbsCont R (srcLaw C)) :
    finiteKL R (srcLaw C) = (finrank (ZMod 2) C : ℝ) - entropyBits R := by
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h := finiteKL_add_entropy hR.nonneg hac
  have hsum : ∑ x, R x * Real.log (srcLaw C x) =
      -((finrank (ZMod 2) C : ℝ) * Real.log 2) := by
    calc ∑ x, R x * Real.log (srcLaw C x)
        = ∑ x, R x * (-((finrank (ZMod 2) C : ℝ) * Real.log 2)) := by
          refine sum_congr rfl fun x _ => ?_
          rcases (hR.nonneg x).eq_or_lt with hx | hx
          · simp [← hx]
          · rw [srcLaw_of_mem C (mem_of_srcLaw_pos C (hac x hx)), Real.log_inv, Real.log_pow]
      _ = _ := by rw [← sum_mul, hR.sum_one, one_mul]
  rw [hsum, neg_neg, mul_div_cancel_right₀ _ h2.ne'] at h
  linarith

/-- Fibers of the projection of `C` to the blocks of `B` have at most `2^(k - r_B)` points. -/
theorem card_fiber_mul_le (C : Submodule (ZMod 2) (Blocks κ)) (B : Finset (Fin s))
    (z : ∀ i : B, κ i → ZMod 2) [DecidablePred fun x : Blocks κ => x ∈ C ∧ projB κ B x = z] :
    (univ.filter fun x : Blocks κ => x ∈ C ∧ projB κ B x = z).card * 2 ^ rankB B C ≤
      2 ^ finrank (ZMod 2) C := by
  set K : Submodule (ZMod 2) (Blocks κ) := C ⊓ LinearMap.ker (projB κ B) with hK
  have hrk : rankB B C + finrank (ZMod 2) K = finrank (ZMod 2) C := by
    have h := LinearMap.finrank_range_add_finrank_ker ((projB κ B).domRestrict C)
    rw [LinearMap.range_domRestrict, LinearMap.ker_domRestrict] at h
    have e := (Submodule.equivMapOfInjective C.subtype C.injective_subtype
      ((LinearMap.ker (projB κ B)).comap C.subtype)).finrank_eq
    rw [Submodule.map_comap_subtype] at e
    rw [hK, ← e]
    exact h
  rcases (univ.filter fun x : Blocks κ => x ∈ C ∧ projB κ B x = z).eq_empty_or_nonempty with he | hne
  · rw [he]
    simp
  · obtain ⟨x₀, hx₀⟩ := hne
    rw [mem_filter] at hx₀
    classical
    have hle : (univ.filter fun x : Blocks κ => x ∈ C ∧ projB κ B x = z).card ≤
        (univ.filter fun x : Blocks κ => x ∈ (K : Set (Blocks κ))).card := by
      refine Finset.card_le_card_of_injOn (fun x => x - x₀) ?_ ?_
      · intro x hx
        rw [Finset.mem_coe, mem_filter] at hx
        rw [Finset.mem_coe, mem_filter]
        refine ⟨mem_univ _, ?_⟩
        show x - x₀ ∈ K
        rw [hK, Submodule.mem_inf, LinearMap.mem_ker, map_sub, hx.2.2, hx₀.2.2, sub_self]
        exact ⟨C.sub_mem hx.2.1 hx₀.2.1, rfl⟩
      · intro x _ x' _ h
        exact sub_left_injective h
    rw [← ncard_eq_card_filter, ncard_submodule] at hle
    calc _ ≤ 2 ^ finrank (ZMod 2) K * 2 ^ rankB B C := Nat.mul_le_mul_right _ hle
      _ = 2 ^ finrank (ZMod 2) C := by rw [← pow_add, add_comm, hrk]

/-- (d) Each projected deficit is at most the total deficit:
`r_B(C) - H_R(Y_B) ≤ k - H_R(Y)`. -/
theorem rankB_sub_entropy_le (C : Submodule (ZMod 2) (Blocks κ)) {R : Blocks κ → ℝ}
    (hR : IsLaw R) (hac : AbsCont R (srcLaw C)) (B : Finset (Fin s)) :
    (rankB B C : ℝ) - entropyBits (margB (Z := Blk κ) B R) ≤
      (finrank (ZMod 2) C : ℝ) - entropyBits R := by
  classical
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set g : Blocks κ → (∀ i : B, κ i → ZMod 2) := fun y i => y i with hg
  have hRB : margB (Z := Blk κ) B R = pushLaw g R := rfl
  rw [hRB]
  set r := rankB B C with hr
  set k := finrank (ZMod 2) C with hk
  set cst : ℝ := (2 : ℝ) ^ r / (2 : ℝ) ^ k with hcst
  have hcpos : 0 < cst := by positivity
  set P' : Blocks κ → ℝ := fun x => if x ∈ C then pushLaw g R (g x) * cst else 0 with hP'
  have hP'nn : ∀ x, 0 ≤ P' x := by
    intro x
    simp only [hP']
    split
    · exact mul_nonneg (pushLaw_nonneg g hR.nonneg _) hcpos.le
    · exact le_rfl
  have hsupp : ∀ x, 0 < R x → 0 < P' x := by
    intro x hx
    simp only [hP', ite_eq_left (mem_of_srcLaw_pos C (hac x hx))]
    exact mul_pos (hx.trans_le (le_pushLaw g hR.nonneg x)) hcpos
  -- total mass of `P'`
  have hfib : ∀ z, pushLaw g (fun x => if x ∈ C then (1 : ℝ) else 0) z ≤ (2 : ℝ) ^ k / 2 ^ r := by
    intro z
    have h1 : pushLaw g (fun x => if x ∈ C then (1 : ℝ) else 0) z =
        ((univ.filter fun x : Blocks κ => x ∈ C ∧ projB κ B x = z).card : ℝ) := by
      unfold pushLaw
      rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one, filter_filter]
      congr 2
      ext x
      simp only [mem_filter, mem_univ, true_and]
      exact and_comm
    rw [h1, le_div_iff₀ (by positivity)]
    exact_mod_cast card_fiber_mul_le C B z
  have hsum : ∑ x, P' x ≤ 1 := by
    have e : ∑ x, P' x =
        cst * ∑ z, pushLaw g (fun x => if x ∈ C then (1 : ℝ) else 0) z * pushLaw g R z := by
      rw [sum_pushLaw_mul, mul_sum]
      refine sum_congr rfl fun x _ => ?_
      simp only [hP']
      split <;> ring
    rw [e]
    calc cst * ∑ z, pushLaw g (fun x => if x ∈ C then (1 : ℝ) else 0) z * pushLaw g R z
        ≤ cst * ∑ z, (2 : ℝ) ^ k / 2 ^ r * pushLaw g R z := by
          refine mul_le_mul_of_nonneg_left (sum_le_sum fun z _ => ?_) hcpos.le
          exact mul_le_mul_of_nonneg_right (hfib z) (pushLaw_nonneg g hR.nonneg z)
      _ = 1 := by
          rw [← mul_sum, sum_pushLaw, hR.sum_one, hcst]
          field_simp
  have hnn := finiteKL_nonneg_of_sum_le hR.nonneg hR.sum_one hP'nn hsum hsupp
  have hadd := finiteKL_add_entropy hR.nonneg hsupp
  have hlog : ∑ x, R x * Real.log (P' x) =
      ∑ z, pushLaw g R z * Real.log (pushLaw g R z) + ((r : ℝ) - k) * Real.log 2 := by
    rw [sum_pushLaw_mul]
    calc ∑ x, R x * Real.log (P' x)
        = ∑ x, (R x * Real.log (pushLaw g R (g x)) + R x * (((r : ℝ) - k) * Real.log 2)) := by
          refine sum_congr rfl fun x _ => ?_
          rcases (hR.nonneg x).eq_or_lt with hx | hx
          · simp [← hx]
          · have hpos := hx.trans_le (le_pushLaw g hR.nonneg x)
            simp only [hP', ite_eq_left (mem_of_srcLaw_pos C (hac x hx))]
            rw [Real.log_mul hpos.ne' hcpos.ne', hcst,
              Real.log_div (by positivity) (by positivity), Real.log_pow, Real.log_pow]
            ring
      _ = _ := by rw [sum_add_distrib, ← sum_mul, hR.sum_one, one_mul]
  rw [hlog] at hadd
  have hH : entropyBits (pushLaw g R) =
      -(∑ z, pushLaw g R z * Real.log (pushLaw g R z)) / Real.log 2 := rfl
  have e3 : -(∑ z, pushLaw g R z * Real.log (pushLaw g R z) + ((r : ℝ) - k) * Real.log 2) /
      Real.log 2 = entropyBits (pushLaw g R) + ((k : ℝ) - r) := by
    rw [hH]
    field_simp
    ring
  rw [e3] at hadd
  linarith

end Source

end AffineMemory

end
