module

public import AffineMem.Lower
public import AffineMem.Upper
public import AffineMem.Separate
public import AffineMem.Sharp

/-! # Theorem 1 (cut price), assembled

`A_N = A_N^aff = N D` for every order `α > 0` with `α ≥ 1 - 1/p` (including `∞`), realized by
one uniform affine enlargement, with prefix-consistent output laws, and sharpness of the
threshold.  The lower bound is `renyiDiv_ge_priceD` (file `Lower`), the upper bound is the
enlargement (file `Upper`), the scaling by `N` is in `Grouping`, sharpness in `Sharp`. -/

@[expose] public section

namespace AffineMemory

open Finset Module

/-! ## Divergence between nested uniform laws -/

section Unif

variable {X : Type*} [Fintype X]

open Classical in
theorem t1_sum_ite_mem (S : Set X) (c : ℝ) :
    ∑ x, (if x ∈ S then c else 0) = (S.ncard : ℝ) * c := by
  rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, add_zero, grp_card_filter_mem,
    nsmul_eq_mul]

/-- divergence between nested uniform laws, every order -/
theorem renyiDiv_unifOn_subset {X : Type*} [Fintype X] {S T : Set X} (hS : S.Nonempty) (hST : S ⊆ T)
    {α : ENNReal} (h0 : 0 < α) :
    renyiDiv α (unifOn S) (unifOn T) = ((Real.logb 2 ((T.ncard : ℝ) / S.ncard) : ℝ) : EReal) := by
  classical
  have ha : (0 : ℝ) < S.ncard := by exact_mod_cast (Set.ncard_pos (Set.toFinite S)).mpr hS
  have hb : (0 : ℝ) < T.ncard := by
    exact_mod_cast (Set.ncard_pos (Set.toFinite T)).mpr (hS.mono hST)
  have hP : ∀ x ∈ S, unifOn S x = (S.ncard : ℝ)⁻¹ := fun x hx => by
    unfold unifOn
    rw [ite_eq_left hx]
  have hP0 : ∀ x, x ∉ S → unifOn S x = 0 := fun x hx => by
    unfold unifOn
    rw [ite_eq_right hx]
  have hQ : ∀ x ∈ S, unifOn T x = (T.ncard : ℝ)⁻¹ := fun x hx => by
    unfold unifOn
    rw [ite_eq_left (hST hx)]
  have hpos : ∀ x, 0 < unifOn S x → x ∈ S := by
    intro x hx
    by_contra h
    rw [hP0 x h] at hx
    exact lt_irrefl _ hx
  have hac : AbsCont (unifOn S) (unifOn T) := by
    intro x hx
    rw [hQ x (hpos x hx)]
    positivity
  have hratio : ∀ x ∈ S, unifOn S x / unifOn T x = (T.ncard : ℝ) / S.ncard := by
    intro x hx
    rw [hP x hx, hQ x hx]
    field_simp
  have haff : ∀ r : ℝ, 0 < r → r ≠ 1 →
      0 < renyiAffinity r (unifOn S) (unifOn T) ∧
      Real.logb 2 (renyiAffinity r (unifOn S) (unifOn T)) / (r - 1) =
        Real.logb 2 ((T.ncard : ℝ) / S.ncard) := by
    intro r hr hr1
    have h : renyiAffinity r (unifOn S) (unifOn T) =
        (S.ncard : ℝ) * (((S.ncard : ℝ)⁻¹) ^ r * ((T.ncard : ℝ)⁻¹) ^ (1 - r)) := by
      unfold renyiAffinity
      rw [← t1_sum_ite_mem]
      refine Finset.sum_congr rfl fun x _ => ?_
      by_cases hx : x ∈ S
      · rw [ite_eq_left hx, hP x hx, hQ x hx]
      · rw [ite_eq_right hx, hP0 x hx, Real.zero_rpow hr.ne', zero_mul]
    have h1 : 0 < ((S.ncard : ℝ)⁻¹) ^ r := Real.rpow_pos_of_pos (inv_pos.2 ha) _
    have h2 : 0 < ((T.ncard : ℝ)⁻¹) ^ (1 - r) := Real.rpow_pos_of_pos (inv_pos.2 hb) _
    refine ⟨by rw [h]; positivity, ?_⟩
    rw [h, Real.logb_mul ha.ne' (mul_pos h1 h2).ne', Real.logb_mul h1.ne' h2.ne',
      Real.logb_rpow_eq_mul_logb_of_pos (inv_pos.2 ha),
      Real.logb_rpow_eq_mul_logb_of_pos (inv_pos.2 hb),
      Real.logb_inv, Real.logb_inv, Real.logb_div hb.ne' ha.ne']
    have : r - 1 ≠ 0 := sub_ne_zero.2 hr1
    field_simp
    ring
  by_cases ht : α = ⊤
  · subst ht
    rw [renyiDiv_top_of_absCont hac]
    obtain ⟨x0, hx0⟩ := hS
    have : Nonempty {x // 0 < unifOn S x} := ⟨⟨x0, by rw [hP x0 hx0]; positivity⟩⟩
    have hc : ∀ x : {x // 0 < unifOn S x},
        ((Real.logb 2 (unifOn S x / unifOn T x) : ℝ) : EReal) =
          ((Real.logb 2 ((T.ncard : ℝ) / S.ncard) : ℝ) : EReal) := fun x => by
      rw [hratio x.1 (hpos x.1 x.2)]
    rw [iSup_congr hc, iSup_const]
  by_cases h1 : α = 1
  · subst h1
    rw [renyiDiv_one, klDiv1_of_absCont hac, finiteKL_eq_sum_logb]
    congr 1
    have hterm : ∀ x, unifOn S x * Real.logb 2 (unifOn S x / unifOn T x) =
        if x ∈ S then (S.ncard : ℝ)⁻¹ * Real.logb 2 ((T.ncard : ℝ) / S.ncard) else 0 := by
      intro x
      by_cases hx : x ∈ S
      · rw [ite_eq_left hx, hratio x hx, hP x hx]
      · rw [ite_eq_right hx, hP0 x hx, zero_mul]
    rw [Finset.sum_congr rfl fun x _ => hterm x, t1_sum_ite_mem, ← mul_assoc,
      mul_inv_cancel₀ ha.ne', one_mul]
  have hr : 0 < α.toReal := ENNReal.toReal_pos h0.ne' ht
  have hr1 : α.toReal ≠ 1 := by
    intro h
    apply h1
    rw [← ENNReal.ofReal_toReal ht, h, ENNReal.ofReal_one]
  obtain ⟨hz, hv⟩ := haff _ hr hr1
  rcases lt_or_gt_of_ne h1 with hlt | hgt
  · rw [renyiDiv_of_lt_one_of_pos hlt hz, hv]
  · rw [renyiDiv_of_one_lt_of_absCont hgt ht hac, hv]

end Unif

/-! ## Theorem 1 -/

section Source

variable {s : ℕ} {κ : Fin s → Type} [∀ i, Fintype (κ i)] [∀ i, DecidableEq (κ i)]
  (C : Submodule (ZMod 2) (Blocks κ)) (w : ℕ → ℕ)

/-- The enlargement of the grouped source is `2^{N D}` times larger than the source. -/
theorem t1_ratio (N : ℕ) :
    (((enlargement (powN N C) (wN N w) : Set (Blocks (κN N κ))).ncard : ℝ) /
      ((powN N C : Set (Blocks (κN N κ))).ncard : ℝ)) =
        (2 : ℝ) ^ ((N : ℝ) * (priceD C w : ℝ)) := by
  rw [ncard_submodule, ncard_submodule]
  have h := finrank_enlargement (powN N C) (wN N w)
  rw [priceD_powN] at h
  have h' : ((finrank (ZMod 2) (enlargement (powN N C) (wN N w)) : ℕ) : ℝ) =
      (finrank (ZMod 2) (powN N C) : ℝ) + (N : ℝ) * (priceD C w : ℝ) := by
    exact_mod_cast h
  push_cast
  rw [← Real.rpow_natCast, ← Real.rpow_natCast, h', Real.rpow_add (by norm_num)]
  have : (0 : ℝ) < (2 : ℝ) ^ ((finrank (ZMod 2) (powN N C) : ℕ) : ℝ) :=
    Real.rpow_pos_of_pos (by norm_num) _
  field_simp

/-- The enlargement of the grouped source is a uniform affine chain law, realizing all orders and the
least pointwise price. -/
theorem theorem1_enlargement_explicit (N : ℕ) :
    unifOn (enlargement (powN N C) (wN N w) : Set (Blocks (κN N κ))) ∈
        chainLaws (Blk (κN N κ)) (wN N w) ∧
      IsUniformAffine (unifOn (enlargement (powN N C) (wN N w) : Set (Blocks (κN N κ)))) ∧
      (∀ y ∈ powN N C, srcLaw (powN N C) y = (2 : ℝ) ^ ((N : ℝ) * (priceD C w : ℝ)) *
        unifOn (enlargement (powN N C) (wN N w) : Set (Blocks (κN N κ))) y) ∧
      (∀ y, srcLaw (powN N C) y ≤ (2 : ℝ) ^ ((N : ℝ) * (priceD C w : ℝ)) *
        unifOn (enlargement (powN N C) (wN N w) : Set (Blocks (κN N κ))) y) ∧
      (∀ α : ENNReal, 0 < α → renyiDiv α (srcLaw (powN N C))
        (unifOn (enlargement (powN N C) (wN N w) : Set (Blocks (κN N κ)))) =
          (((N : ℝ) * (priceD C w : ℝ) : ℝ) : EReal)) ∧
      (∀ Q' ∈ chainLaws (Blk (κN N κ)) (wN N w), ∀ d : ℝ,
        (∀ y, srcLaw (powN N C) y ≤ (2 : ℝ) ^ d * Q' y) → (N : ℝ) * (priceD C w : ℝ) ≤ d) := by
  have hle : powN N C ≤ enlargement (powN N C) (wN N w) := le_enlargement _ _
  have hr := t1_ratio C w N
  have hCpos : (0 : ℝ) < ((powN N C : Set (Blocks (κN N κ))).ncard : ℝ) := by
    rw [ncard_submodule]
    positivity
  have hEpos : (0 : ℝ) <
      ((enlargement (powN N C) (wN N w) : Set (Blocks (κN N κ))).ncard : ℝ) := by
    rw [ncard_submodule]
    positivity
  have hdiv : ∀ α : ENNReal, 0 < α →
      renyiDiv α (srcLaw (powN N C))
          (unifOn (enlargement (powN N C) (wN N w) : Set (Blocks (κN N κ)))) =
        (((N : ℝ) * (priceD C w : ℝ) : ℝ) : EReal) := by
    intro α h0
    unfold srcLaw
    rw [renyiDiv_unifOn_subset ⟨0, (powN N C).zero_mem⟩ hle h0, hr,
      Real.logb_rpow (by norm_num) (by norm_num)]
  have heq : ∀ y ∈ powN N C, srcLaw (powN N C) y =
      (2 : ℝ) ^ ((N : ℝ) * (priceD C w : ℝ)) *
        unifOn (enlargement (powN N C) (wN N w) : Set (Blocks (κN N κ))) y := by
    intro y hy
    unfold srcLaw unifOn
    rw [ite_eq_left (show y ∈ (powN N C : Set (Blocks (κN N κ))) from hy),
      ite_eq_left (show y ∈ (enlargement (powN N C) (wN N w) : Set (Blocks (κN N κ))) from hle hy),
      ← hr]
    field_simp
  refine ⟨enlargement_mem_chainLaws _ _, ⟨enlargement (powN N C) (wN N w), 0, ?_⟩, heq, ?_, hdiv, ?_⟩
  · congr 1
    ext y
    simp
  · intro y
    by_cases hy : y ∈ powN N C
    · exact (heq y hy).le
    · have h0 : srcLaw (powN N C) y = 0 := by
        unfold srcLaw unifOn
        rw [ite_eq_right (show y ∉ (powN N C : Set (Blocks (κN N κ))) from hy)]
      rw [h0]
      exact mul_nonneg (Real.rpow_nonneg (by norm_num) _) (unifOn_nonneg _ _)
  · rintro Q' ⟨c, rfl⟩ d h
    have h1 := pointwise_price_ge (powN N C) (wN N w) c h
    rw [priceD_powN, Int.cast_mul, Int.cast_natCast] at h1
    exact h1

/-- One uniform affine enlargement realizes all orders and the least pointwise price. -/
theorem theorem1_enlargement (N : ℕ) :
    ∃ Q ∈ chainLaws (Blk (κN N κ)) (wN N w), IsUniformAffine Q ∧
      (∀ y ∈ powN N C, srcLaw (powN N C) y = (2 : ℝ) ^ ((N : ℝ) * (priceD C w : ℝ)) * Q y) ∧
      (∀ y, srcLaw (powN N C) y ≤ (2 : ℝ) ^ ((N : ℝ) * (priceD C w : ℝ)) * Q y) ∧
      (∀ α : ENNReal, 0 < α →
        renyiDiv α (srcLaw (powN N C)) Q = (((N : ℝ) * (priceD C w : ℝ) : ℝ) : EReal)) ∧
      (∀ Q' ∈ chainLaws (Blk (κN N κ)) (wN N w), ∀ d : ℝ,
        (∀ y, srcLaw (powN N C) y ≤ (2 : ℝ) ^ d * Q' y) → (N : ℝ) * (priceD C w : ℝ) ≤ d) :=
  ⟨_, theorem1_enlargement_explicit C w N⟩

/-- The lower bound of Theorem 1 for the grouped source: every chain with the pooled budgets
pays at least `N D`. -/
theorem theorem1_lower (N : ℕ) {J : Finset ℕ} (hJ : J ∈ cutSets s)
    (hJmax : gapJ J C - (wsum w J : ℤ) = priceD C w)
    {α : ENNReal} (h0 : 0 < α) (hα : α = ⊤ ∨ (1 : ℝ) - 1 / ((parts s J).card : ℝ) ≤ α.toReal) :
    ∀ Q ∈ chainLaws (Blk (κN N κ)) (wN N w),
      (((N : ℝ) * (priceD C w : ℝ) : ℝ) : EReal) ≤ renyiDiv α (srcLaw (powN N C)) Q := by
  rintro Q ⟨c, rfl⟩
  have hJ' : gapJ J (powN N C) - (wsum (wN N w) J : ℤ) = priceD (powN N C) (wN N w) := by
    rw [gapJ_powN, wsum_wN, priceD_powN, ← hJmax]
    push_cast
    ring
  have h := renyiDiv_ge_priceD (powN N C) (wN N w) c hJ hJ' h0 hα
  rw [priceD_powN, Int.cast_mul, Int.cast_natCast] at h
  exact h

/-- Theorem 1: A_N = A_N^aff = N D for every order α > 0 with α ≥ 1 - 1/p, including ∞, where p is the
number of parts of any partition attaining D. -/
theorem theorem1_cut_price (N : ℕ) {J : Finset ℕ} (hJ : J ∈ cutSets s)
    (hJmax : gapJ J C - (wsum w J : ℤ) = priceD C w)
    {α : ENNReal} (h0 : 0 < α) (hα : α = ⊤ ∨ (1 : ℝ) - 1 / ((parts s J).card : ℝ) ≤ α.toReal) :
    costA α C w N = (((N : ℝ) * (priceD C w : ℝ) : ℝ) : EReal) ∧
    costAaff α C w N = (((N : ℝ) * (priceD C w : ℝ) : ℝ) : EReal) := by
  obtain ⟨Q, hQ, hQaff, -, -, hdiv, -⟩ := theorem1_enlargement C w N
  have hlow := theorem1_lower C w N hJ hJmax h0 hα
  constructor
  · unfold costA
    apply le_antisymm
    · exact (sInf_le (Set.mem_image_of_mem _ hQ)).trans (hdiv α h0).le
    · apply le_sInf
      rintro _ ⟨Q', hQ', rfl⟩
      exact hlow Q' hQ'
  · unfold costAaff
    apply le_antisymm
    · exact (sInf_le (Set.mem_image_of_mem _ (And.intro hQ hQaff))).trans (hdiv α h0).le
    · apply le_sInf
      rintro _ ⟨Q', hQ', rfl⟩
      exact hlow Q' hQ'.1

/-- The minima `A_N` and `A_N^aff` are attained, by one uniform affine chain law. -/
theorem theorem1_attained (N : ℕ) {J : Finset ℕ} (hJ : J ∈ cutSets s)
    (hJmax : gapJ J C - (wsum w J : ℤ) = priceD C w)
    {α : ENNReal} (h0 : 0 < α) (hα : α = ⊤ ∨ (1 : ℝ) - 1 / ((parts s J).card : ℝ) ≤ α.toReal) :
    ∃ Q, Q ∈ chainLaws (Blk (κN N κ)) (wN N w) ∧ IsUniformAffine Q ∧
      renyiDiv α (srcLaw (powN N C)) Q = costA α C w N ∧
      renyiDiv α (srcLaw (powN N C)) Q = costAaff α C w N := by
  obtain ⟨Q, hQ, hQaff, -, -, hdiv, -⟩ := theorem1_enlargement C w N
  obtain ⟨h1, h2⟩ := theorem1_cut_price C w N hJ hJmax h0 hα
  exact ⟨Q, hQ, hQaff, (hdiv α h0).trans h1.symm, (hdiv α h0).trans h2.symm⟩

/-- Prefix consistency of the output laws. -/
theorem theorem1_prefix {s' : ℕ} (h : s' ≤ s) :
    pushLaw (prefixProj κ h) (unifOn (enlargement C w : Set (Blocks κ))) =
      unifOn (enlargement (C.map (prefixProj κ h)) w : Set _) := by
  rw [enlargement_prefix]
  exact pushLaw_unifOn_submodule (prefixProj κ h) (enlargement C w)

end Source

/-- Sharpness of the threshold for each p ≥ 2. -/
theorem theorem1_sharp {p : ℕ} (hp : 2 ≤ p) {a : ℝ} (h0 : 0 < a) (h1 : a < 1 - 1 / (p : ℝ))
    (N : ℕ) (hN : 1 ≤ N) :
    (∃ J ∈ cutSets p, gapJ J (repC p) - (wsum (fun _ => 0) J : ℤ) = priceD (repC p) (fun _ => 0) ∧
        (parts p J).card = p) ∧
    costA (ENNReal.ofReal a) (repC p) (fun _ => 0) N <
      (((N : ℝ) * (priceD (repC p) (fun _ => 0) : ℝ) : ℝ) : EReal) :=
  ⟨repC_max_parts hp, sharp_threshold hp h0 h1 N hN⟩

end AffineMemory

end
