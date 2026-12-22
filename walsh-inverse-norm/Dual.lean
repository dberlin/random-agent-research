import Walsh

/-!
# Descriptions of public frequencies and the local dual functionals

Regular tags are indexed by a finite type `ι`. Each tag carries a linear map
`A i : 𝔽₂^d → 𝔽₂^b`, given together with its transpose `At i : 𝔽₂^b →+ 𝔽₂^d`
(`dot v (A i x) = dot (At i v) x`). A *description* is a tuple `c : ι → 𝔽₂^b`; its value is
`dval At c = ∑ i, At i (c i)` and its length `dlen c` is the number of nonzero blocks. The stack
condition `StackRank At h` says that no nonzero description of length at most `h` has value zero
(equivalently: the stacked maps on any `h` distinct tags have full row rank).

Given weights `Φ` on descriptions, `descF` assigns to a frequency the weight of its (unique)
description of length at most `t` and zero if there is none, and `dualF` is the linear functional
`P ↦ ∑ ξ, P̂(ξ) descF(ξ)`.

* `desc_unique`: under `StackRank At (2t+2)`, descriptions of length `≤ t+1` are unique.
* `sub_dual_bound` (the product-weight inequality of the paper): for the product weights `∏ ψ(c_i)`, with
  `ψ` the character means of a signed law `ν` (total mass one) and `|ψ(c)| ≤ ρ` for `c ≠ 0`,
  and any `h` vanishing on the support of `ν`: `|F(P · h(A_i ·))| ≤ ρ^t A(h) A(P)`.
* `signed_weights` (Theorem B, on the zero-tag slice): if `∑_j W_j = 1` and each `W_j` is
  supported where `H(A_{τ j} ·) ≠ 0`, then `1 ≤ ρ^t A(H) ∑_j A(W_j)`.
-/

namespace WalshInverseNorm

open Finset

section Descriptions

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {b d : ℕ}

/-- The length of a description: the number of nonzero blocks. -/
def dlen (c : ι → Cube b) : ℕ := (Finset.univ.filter fun i => c i ≠ 0).card

/-- The value `∑ i, At i (c i)` of a description. -/
def dval (At : ι → Cube b →+ Cube d) (c : ι → Cube b) : Cube d := ∑ i, At i (c i)

/-- The stack condition: no nonzero description of length at most `h` has value zero. -/
def StackRank (At : ι → Cube b →+ Cube d) (h : ℕ) : Prop :=
  ∀ c : ι → Cube b, dlen c ≤ h → dval At c = 0 → c = 0

lemma dlen_add_le (c c' : ι → Cube b) : dlen (c + c') ≤ dlen c + dlen c' := by
  unfold dlen
  refine (Finset.card_le_card ?_).trans (Finset.card_union_le _ _)
  intro i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, Pi.add_apply]
  intro h
  by_contra h'
  simp only [not_or, not_not] at h'
  exact h (by rw [h'.1, h'.2, add_zero])

lemma dval_add (At : ι → Cube b →+ Cube d) (c c' : ι → Cube b) :
    dval At (c + c') = dval At c + dval At c' := by
  simp [dval, map_add, Finset.sum_add_distrib]

lemma dval_zero (At : ι → Cube b →+ Cube d) : dval At (0 : ι → Cube b) = 0 := by simp [dval]

lemma dlen_zero : dlen (0 : ι → Cube b) = 0 := by simp [dlen]

/-- **Uniqueness of short descriptions** through length `t + 1`. -/
theorem desc_unique {At : ι → Cube b →+ Cube d} {t : ℕ} (hS : StackRank At (2 * t + 2))
    {c c' : ι → Cube b} (hc : dlen c ≤ t + 1) (hc' : dlen c' ≤ t + 1)
    (h : dval At c = dval At c') : c = c' := by
  have h0 : dval At (c + c') = 0 := by rw [dval_add, h, add_self_cube]
  have hl : dlen (c + c') ≤ 2 * t + 2 := (dlen_add_le c c').trans (by omega)
  have h1 := hS _ hl h0
  funext i
  have := congrFun h1 i
  simp only [Pi.add_apply, Pi.zero_apply] at this
  exact (add_eq_zero_iff_eq' _ _).mp this

lemma dval_update (At : ι → Cube b →+ Cube d) (c : ι → Cube b) (i : ι) (x : Cube b) :
    dval At (Function.update c i x) = dval At c + At i (c i) + At i x := by
  unfold dval
  have h1 : ∑ l, At l (Function.update c i x l) = At i x + ∑ l ∈ univ \ {i}, At l (c l) := by
    rw [← Finset.sum_update_of_mem (Finset.mem_univ i) (fun l => At l (c l)) (At i x)]
    refine Finset.sum_congr rfl (fun l _ => ?_)
    by_cases hl : l = i
    · subst hl; simp
    · simp [hl]
  have h2 : ∑ l, At l (c l) = At i (c i) + ∑ l ∈ univ \ {i}, At l (c l) := by
    rw [← Finset.sum_update_of_mem (Finset.mem_univ i) (fun l => At l (c l)) (At i (c i))]
    refine Finset.sum_congr rfl (fun l _ => ?_)
    by_cases hl : l = i
    · subst hl; simp
    · simp [hl]
  rw [h1, h2]
  generalize (∑ l ∈ univ \ {i}, At l (c l)) = R
  generalize At i (c i) = y
  generalize At i x = z
  calc z + R = (y + y) + (z + R) := by rw [add_self_cube, zero_add]
    _ = y + R + y + z := by abel

lemma dlen_update (c : ι → Cube b) (i : ι) (y : Cube b) :
    dlen (Function.update c i y) = dlen (Function.update c i 0) + if y = 0 then 0 else 1 := by
  by_cases hy : y = 0
  · subst hy; simp
  · rw [ite_eq_right hy]
    unfold dlen
    have : (univ.filter fun l => Function.update c i y l ≠ 0) =
        insert i (univ.filter fun l => Function.update c i 0 l ≠ 0) := by
      ext l
      by_cases hl : l = i
      · subst hl; simp [hy]
      · simp [hl]
    rw [this, Finset.card_insert_of_notMem (by simp)]

lemma dlen_update_zero_le (c : ι → Cube b) (i : ι) :
    dlen (Function.update c i 0) ≤ dlen c := by
  unfold dlen
  refine Finset.card_le_card (fun l => ?_)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  by_cases hl : l = i
  · subst hl; simp
  · simp [hl]

/-- The weight of the unique description of length `≤ t` of `ξ`, or zero if there is none. -/
noncomputable def descF (At : ι → Cube b →+ Cube d) (t : ℕ) (Φ : (ι → Cube b) → ℝ)
    (ξ : Cube d) : ℝ :=
  open Classical in
  if h : ∃ c, dlen c ≤ t ∧ dval At c = ξ then Φ h.choose else 0

/-- The linear functional `P ↦ ∑ ξ, P̂(ξ) descF(ξ)`. -/
noncomputable def dualF (At : ι → Cube b →+ Cube d) (t : ℕ) (Φ : (ι → Cube b) → ℝ)
    (P : Cube d → ℝ) : ℝ :=
  ∑ ξ, wc P ξ * descF At t Φ ξ

variable {At : ι → Cube b →+ Cube d} {t : ℕ}

lemma descF_of_short (hS : StackRank At (2 * t + 2)) (Φ : (ι → Cube b) → ℝ)
    (c : ι → Cube b) (hc : dlen c ≤ t) : descF At t Φ (dval At c) = Φ c := by
  have h : ∃ c', dlen c' ≤ t ∧ dval At c' = dval At c := ⟨c, hc, rfl⟩
  unfold descF
  rw [dite_eq_left h]
  congr 1
  exact desc_unique hS (by have := h.choose_spec.1; omega) (by omega) h.choose_spec.2

lemma descF_of_rim (hS : StackRank At (2 * t + 2)) (Φ : (ι → Cube b) → ℝ)
    (c : ι → Cube b) (hc : dlen c = t + 1) : descF At t Φ (dval At c) = 0 := by
  unfold descF
  rw [dite_eq_right]
  rintro ⟨c', hc', hv⟩
  have := desc_unique hS (by omega) (by omega) hv
  subst this; omega

lemma descF_of_none (Φ : (ι → Cube b) → ℝ) (ξ : Cube d)
    (h : ¬ ∃ c, dlen c ≤ t ∧ dval At c = ξ) : descF At t Φ ξ = 0 := by
  unfold descF; rw [dite_eq_right h]

lemma descF_abs_le (Φ : (ι → Cube b) → ℝ) (hΦ : ∀ c, dlen c ≤ t → |Φ c| ≤ 1) (ξ : Cube d) :
    |descF At t Φ ξ| ≤ 1 := by
  unfold descF; split_ifs with h
  · exact hΦ _ h.choose_spec.1
  · simp

/-- `|F(P)| ≤ A(P)` when the weights of short descriptions are at most one in absolute value. -/
theorem dualF_abs_le (Φ : (ι → Cube b) → ℝ) (hΦ : ∀ c, dlen c ≤ t → |Φ c| ≤ 1)
    (P : Cube d → ℝ) : |dualF At t Φ P| ≤ wnorm P := by
  unfold dualF wnorm
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun ξ _ => ?_))
  rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (descF_abs_le Φ hΦ ξ)

/-- `F(κ) = κ` for constants, when the empty description has weight one. -/
theorem dualF_const (hS : StackRank At (2 * t + 2)) (Φ : (ι → Cube b) → ℝ) (hΦ0 : Φ 0 = 1)
    (κ : ℝ) : dualF At t Φ (fun _ => κ) = κ := by
  simp only [dualF, wc_const, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [← dval_zero At, descF_of_short hS Φ 0 (by rw [dlen_zero]; omega), hΦ0, mul_one]

lemma dualF_add (Φ : (ι → Cube b) → ℝ) (P Q : Cube d → ℝ) :
    dualF At t Φ (fun x => P x + Q x) = dualF At t Φ P + dualF At t Φ Q := by
  simp only [dualF, wc_add, add_mul, Finset.sum_add_distrib]

lemma dualF_smul (Φ : (ι → Cube b) → ℝ) (c : ℝ) (P : Cube d → ℝ) :
    dualF At t Φ (fun x => c * P x) = c * dualF At t Φ P := by
  simp only [dualF, wc_smul, Finset.mul_sum]
  exact Finset.sum_congr rfl (fun _ _ => by ring)

lemma dualF_sum {κ : Type*} [Fintype κ] (Φ : (ι → Cube b) → ℝ) (F : κ → Cube d → ℝ) :
    dualF At t Φ (fun x => ∑ k, F k x) = ∑ k, dualF At t Φ (F k) := by
  simp only [dualF, wc_sum, Finset.sum_mul]
  rw [Finset.sum_comm]

lemma wc_mul_chi (P : Cube d → ℝ) (w ξ : Cube d) :
    wc (fun x => P x * chi w x) ξ = wc P (ξ + w) := by
  unfold wc; congr 1
  exact Finset.sum_congr rfl (fun x _ => by rw [chi_add_left]; ring)

lemma wc_mul_pull (P : Cube d → ℝ) (h : Cube b → ℝ) (A : Cube d → Cube b)
    (At : Cube b →+ Cube d) (hadj : ∀ v x, dot v (A x) = dot (At v) x) (ξ : Cube d) :
    wc (fun x => P x * h (A x)) ξ = ∑ v, wc h v * wc P (ξ + At v) := by
  have e : (fun x => P x * h (A x)) = fun x => ∑ v, wc h v * (P x * chi (At v) x) := by
    funext x
    rw [← inversion h (A x), Finset.mul_sum]
    refine Finset.sum_congr rfl (fun v _ => ?_)
    rw [show chi v (A x) = chi (At v) x by simp [chi, hadj]]; ring
  rw [e, wc_sum]
  simp only [wc_smul, wc_mul_chi]

/-- Expansion of the functional on `P · h(A_i ·)` over cosets of the image of `At i`. -/
theorem dualF_pull (A : ι → Cube d → Cube b) (hadj : ∀ i v x, dot v (A i x) = dot (At i v) x)
    (Φ : (ι → Cube b) → ℝ) (h : Cube b → ℝ) (i : ι) (P : Cube d → ℝ) :
    dualF At t Φ (fun x => P x * h (A i x)) =
      ∑ a, wc P a * ∑ v, wc h v * descF At t Φ (a + At i v) := by
  unfold dualF
  simp_rw [wc_mul_pull P h (A i) (At i) (hadj i), Finset.sum_mul]
  rw [Finset.sum_comm]
  have hre : ∀ v, ∑ ξ, wc h v * wc P (ξ + At i v) * descF At t Φ ξ =
      ∑ a, wc h v * wc P a * descF At t Φ (a + At i v) := by
    intro v
    refine Fintype.sum_equiv (Equiv.addRight (At i v)) _ _ (fun ξ => ?_)
    simp only [Equiv.coe_addRight]
    rw [add_assoc ξ (At i v) (At i v), add_self_cube, add_zero]
  simp_rw [hre]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl (fun v _ => by ring)

theorem dualF_pull_le (A : ι → Cube d → Cube b)
    (hadj : ∀ i v x, dot v (A i x) = dot (At i v) x) (Φ : (ι → Cube b) → ℝ) (h : Cube b → ℝ)
    (i : ι) (P : Cube d → ℝ) (K0 : ℝ)
    (hcore : ∀ a, |∑ v, wc h v * descF At t Φ (a + At i v)| ≤ K0) :
    |dualF At t Φ (fun x => P x * h (A i x))| ≤ K0 * wnorm P := by
  rw [dualF_pull A hadj]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [wnorm, Finset.mul_sum]
  refine Finset.sum_le_sum (fun a _ => ?_)
  rw [abs_mul, mul_comm K0]
  exact mul_le_mul_of_nonneg_left (hcore a) (abs_nonneg _)

/-! ### Product weights -/

/-- The product weight `∏ i, ψ(c i)` of a description. -/
noncomputable def prodW (ψ : Cube b → ℝ) (c : ι → Cube b) : ℝ := ∏ i, ψ (c i)

lemma prodW_update (ψ : Cube b → ℝ) (hψ0 : ψ 0 = 1) (c : ι → Cube b) (i : ι) (y : Cube b) :
    prodW ψ (Function.update c i y) = ψ y * prodW ψ (Function.update c i 0) := by
  unfold prodW
  have key : ∀ z, ∏ l, ψ (Function.update c i z l) = ψ z * ∏ l ∈ univ \ {i}, ψ (c l) := by
    intro z
    rw [← Finset.prod_update_of_mem (Finset.mem_univ i) (fun l => ψ (c l)) (ψ z)]
    refine Finset.prod_congr rfl (fun l _ => ?_)
    by_cases hl : l = i
    · subst hl; simp
    · simp [hl]
  rw [key, key, hψ0, one_mul]

lemma prodW_abs_le (ψ : Cube b → ℝ) (hψ0 : ψ 0 = 1) (ρ : ℝ)
    (hρ : ∀ c, c ≠ 0 → |ψ c| ≤ ρ) (c : ι → Cube b) : |prodW ψ c| ≤ ρ ^ dlen c := by
  unfold prodW dlen
  rw [Finset.abs_prod]
  calc ∏ l, |ψ (c l)| ≤ ∏ l, (if c l ≠ 0 then ρ else 1) := by
        refine Finset.prod_le_prod₀ (fun l _ => abs_nonneg _) (fun l _ => ?_)
        split_ifs with h
        · exact hρ _ h
        · rw [not_not.mp h, hψ0, abs_one]
    _ = ρ ^ (univ.filter fun l => c l ≠ 0).card := by
        rw [Finset.prod_ite]; simp

/-- **The coset computation behind the product-weight inequality.** -/
theorem core_prod (hS : StackRank At (2 * t + 2)) (ψ : Cube b → ℝ) (hψ0 : ψ 0 = 1) (ρ : ℝ)
    (hρ0 : 0 ≤ ρ) (hρ : ∀ c, c ≠ 0 → |ψ c| ≤ ρ) (h : Cube b → ℝ)
    (hcancel : ∀ e, ∑ v, wc h v * ψ (e + v) = 0) (i : ι) (a : Cube d) :
    |∑ v, wc h v * descF At t (prodW ψ) (a + At i v)| ≤ ρ ^ t * wnorm h := by
  have hrhs : 0 ≤ ρ ^ t * wnorm h := mul_nonneg (pow_nonneg hρ0 _) (wnorm_nonneg _)
  by_cases hex : ∃ v0 c, dlen c ≤ t ∧ dval At c = a + At i v0
  · obtain ⟨v0, c, hc, hcv⟩ := hex
    have hjle : dlen (Function.update c i 0) ≤ t := (dlen_update_zero_le c i).trans hc
    have hval : ∀ v, dval At (Function.update c i (c i + v0 + v)) = a + At i v := by
      intro v
      rw [dval_update, hcv, map_add, map_add]
      generalize At i v0 = p
      generalize At i (c i) = q
      generalize At i v = r
      calc a + p + q + (q + p + r) = a + r + (p + p) + (q + q) := by abel
        _ = a + r := by rw [add_self_cube, add_self_cube, add_zero, add_zero]
    have hterm : ∀ v, descF At t (prodW ψ) (a + At i v) =
        if dlen (Function.update c i (c i + v0 + v)) ≤ t
        then ψ (c i + v0 + v) * prodW ψ (Function.update c i 0) else 0 := by
      intro v
      rw [← hval v]
      split_ifs with hl
      · rw [descF_of_short hS _ _ hl, prodW_update ψ hψ0]
      · apply descF_of_rim hS
        have := dlen_update c i (c i + v0 + v)
        split_ifs at this <;> omega
    simp_rw [hterm]
    rcases Nat.lt_or_ge (dlen (Function.update c i 0)) t with hlt | hge
    · have hall : ∀ v, dlen (Function.update c i (c i + v0 + v)) ≤ t := by
        intro v; have := dlen_update c i (c i + v0 + v); split_ifs at this <;> omega
      simp only [hall, ite_true]
      have : ∑ v, wc h v * (ψ (c i + v0 + v) * prodW ψ (Function.update c i 0)) =
          prodW ψ (Function.update c i 0) * ∑ v, wc h v * ψ (c i + v0 + v) := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun v _ => by ring)
      rw [this, hcancel, mul_zero, abs_zero]; exact hrhs
    · have hjt : dlen (Function.update c i 0) = t := le_antisymm hjle hge
      have hsel : ∀ v, (if dlen (Function.update c i (c i + v0 + v)) ≤ t
          then ψ (c i + v0 + v) * prodW ψ (Function.update c i 0) else 0) =
          if v = c i + v0 then prodW ψ (Function.update c i 0) else 0 := by
        intro v
        have hd := dlen_update c i (c i + v0 + v)
        by_cases hv : v = c i + v0
        · rw [ite_eq_left hv, hv, add_self_cube, ite_eq_left (by omega), hψ0, one_mul]
        · have hne : c i + v0 + v ≠ 0 := fun h0 => hv ((add_eq_zero_iff_eq' _ _).mp h0).symm
          rw [ite_eq_right hne] at hd
          rw [ite_eq_right hv, ite_eq_right]
          omega
      simp_rw [hsel, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      rw [abs_mul]
      have h1 : |prodW ψ (Function.update c i 0)| ≤ ρ ^ t := by
        have := prodW_abs_le ψ hψ0 ρ hρ (Function.update c i 0)
        rwa [hjt] at this
      have h2 : |wc h (c i + v0)| ≤ wnorm h :=
        Finset.single_le_sum (f := fun u => |wc h u|) (fun _ _ => abs_nonneg _)
          (Finset.mem_univ _)
      calc |wc h (c i + v0)| * |prodW ψ (Function.update c i 0)| ≤ wnorm h * ρ ^ t :=
            mul_le_mul h2 h1 (abs_nonneg _) (wnorm_nonneg _)
        _ = ρ ^ t * wnorm h := mul_comm _ _
  · have : ∀ v, descF At t (prodW ψ) (a + At i v) = 0 := by
      intro v; apply descF_of_none
      rintro ⟨c, hc, hcv⟩; exact hex ⟨v, c, hc, hcv⟩
    simp_rw [this, mul_zero, Finset.sum_const_zero, abs_zero]; exact hrhs

/-- Character means `ψ(c) = ∑ y, ν(y) χ_c(y)` of a signed law `ν`. -/
noncomputable def cmean (ν : Cube b → ℝ) (c : Cube b) : ℝ := ∑ y, ν y * chi c y

/-- **The product-weight inequality.** -/
theorem sub_dual_bound (A : ι → Cube d → Cube b)
    (hadj : ∀ i v x, dot v (A i x) = dot (At i v) x) (hS : StackRank At (2 * t + 2))
    (ν : Cube b → ℝ) (hν : ∑ y, ν y = 1) (ρ : ℝ) (hρ0 : 0 ≤ ρ)
    (hρ : ∀ c, c ≠ 0 → |cmean ν c| ≤ ρ) (h : Cube b → ℝ) (hsupp : ∀ y, ν y * h y = 0)
    (i : ι) (P : Cube d → ℝ) :
    |dualF At t (prodW (cmean ν)) (fun x => P x * h (A i x))| ≤ ρ ^ t * wnorm h * wnorm P := by
  have hψ0 : cmean ν 0 = 1 := by simp [cmean, chi_zero_left, hν]
  have hcancel : ∀ e, ∑ v, wc h v * cmean ν (e + v) = 0 := by
    intro e
    have : ∀ v, wc h v * cmean ν (e + v) = ∑ y, (ν y * chi e y) * (wc h v * chi v y) := by
      intro v; rw [cmean, Finset.mul_sum]
      exact Finset.sum_congr rfl (fun y _ => by rw [chi_add_left]; ring)
    simp_rw [this]
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, inversion]
    exact Finset.sum_eq_zero (fun y _ => by rw [mul_right_comm, hsupp y, zero_mul])
  exact dualF_pull_le A hadj _ h i P _ (core_prod hS _ hψ0 ρ hρ0 hρ h hcancel i)

/-- **Theorem B on the zero-tag slice.** If real weights `W_j` sum to one and each is supported
where `H(A_{τ j} ·) ≠ 0` (here `H` vanishes on the support of `ν`), then
`1 ≤ ρ^t A(H) ∑_j A(W_j)`. -/
theorem signed_weights (A : ι → Cube d → Cube b)
    (hadj : ∀ i v x, dot v (A i x) = dot (At i v) x) (hS : StackRank At (2 * t + 2))
    (ν : Cube b → ℝ) (hν : ∑ y, ν y = 1) (ρ : ℝ) (hρ0 : 0 ≤ ρ)
    (hρ : ∀ c, c ≠ 0 → |cmean ν c| ≤ ρ) (H : Cube b → ℝ) (hsupp : ∀ y, ν y * H y = 0)
    {J : Type*} [Fintype J] (τ : J → ι) (W : J → Cube d → ℝ) (hsum : ∀ z, ∑ j, W j z = 1)
    (hloc : ∀ j z, W j z = W j z * H (A (τ j) z)) :
    1 ≤ ρ ^ t * wnorm H * ∑ j, wnorm (W j) := by
  have hψ0 : prodW (ι := ι) (cmean ν) 0 = 1 := by
    simp [prodW, cmean, chi_zero_left, hν]
  have e : (fun _ : Cube d => (1:ℝ)) = fun z => ∑ j, W j z := by funext z; rw [hsum]
  have h1 := dualF_const hS (prodW (cmean ν)) hψ0 (1 : ℝ)
  rw [e, dualF_sum] at h1
  have hW : ∀ j, W j = fun z => W j z * H (A (τ j) z) := fun j => funext (hloc j)
  calc (1:ℝ) = |∑ j, dualF At t (prodW (cmean ν)) (W j)| := by rw [h1, abs_one]
    _ ≤ ∑ j, |dualF At t (prodW (cmean ν)) (W j)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j, ρ ^ t * wnorm H * wnorm (W j) := by
        refine Finset.sum_le_sum (fun j _ => ?_)
        rw [hW j]
        refine (sub_dual_bound A hadj hS ν hν ρ hρ0 hρ H hsupp (τ j) (W j)).trans (le_of_eq ?_)
        rw [← hW j]
    _ = ρ ^ t * wnorm H * ∑ j, wnorm (W j) := by rw [Finset.mul_sum]

end Descriptions

end WalshInverseNorm
