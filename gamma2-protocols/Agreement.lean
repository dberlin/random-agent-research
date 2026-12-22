import Walsh

/-!
# The dual functional and the price of agreement (Theorem 4)

Indices form a finite type `ι`. Each index carries a linear map `A i : 𝔽₂^d → 𝔽₂^b`, given with its
transpose `At i : 𝔽₂^b →+ 𝔽₂^d` (`dot v (A i x) = dot (At i v) x`). A *description* is a tuple
`c : ι → 𝔽₂^b`; its value is `dval At c = ∑ i, At i (c i)` and its weight `dlen c` is the number of
nonzero blocks. The stack condition `StackRank At h` says that no nonzero description of weight at
most `h` has value zero (the stacked maps on any `h` distinct indices have full row rank).

`descF` assigns to a frequency the weight `Φ` of its (unique) description of weight at most `t`, or
zero if there is none, and `dualF` is the linear functional `T ↦ ∑ ξ, T̂(ξ) descF(ξ)`.

* `desc_unique`: under `StackRank At (2t+2)`, descriptions of weight `≤ t+1` are unique.
* `core_prod`: the coset computation, for product weights `∏ ψ(c_i)` and a function `h` with
  `∑_v ĥ(v) ψ(e+v) = 0` for every `e`.
* `dual_bound` (inequality (7.2)): for `b = 2`, `ψ(c) = -1/3` (`c ≠ 0`) and the indicator `1_{0}`,
  `|F(T · 1_{0}(A_i ·))| ≤ 3^(-t) A(T)/4`.
* `agreement_price` (the price bound of Theorem 4, conditional on the stack condition): if real
  tables `W_j` sum to one and each vanishes off the kernel of `A_{τ j}`, then
  `4 · 3^t ≤ ∑_j A(W_j)`.
-/

namespace Gamma2Protocols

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
  · rw [if_neg hy]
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
  rw [dif_pos h]
  congr 1
  exact desc_unique hS (by have := h.choose_spec.1; omega) (by omega) h.choose_spec.2

lemma descF_of_rim (hS : StackRank At (2 * t + 2)) (Φ : (ι → Cube b) → ℝ)
    (c : ι → Cube b) (hc : dlen c = t + 1) : descF At t Φ (dval At c) = 0 := by
  unfold descF
  rw [dif_neg]
  rintro ⟨c', hc', hv⟩
  have := desc_unique hS (by omega) (by omega) hv
  subst this; omega

lemma descF_of_none (Φ : (ι → Cube b) → ℝ) (ξ : Cube d)
    (h : ¬ ∃ c, dlen c ≤ t ∧ dval At c = ξ) : descF At t Φ ξ = 0 := by
  unfold descF; rw [dif_neg h]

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
  simp only [dualF, wc_const, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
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

/-- **The coset computation** behind the functional inequality (7.2). -/
theorem core_prod (hS : StackRank At (2 * t + 2)) (ψ : Cube b → ℝ) (hψ0 : ψ 0 = 1) (ρ : ℝ)
    (hρ0 : 0 ≤ ρ) (hρ : ∀ c, c ≠ 0 → |ψ c| ≤ ρ) (h : Cube b → ℝ) (K : ℝ) (hK0 : 0 ≤ K)
    (hK : ∀ v, |wc h v| ≤ K)
    (hcancel : ∀ e, ∑ v, wc h v * ψ (e + v) = 0) (i : ι) (a : Cube d) :
    |∑ v, wc h v * descF At t (prodW ψ) (a + At i v)| ≤ ρ ^ t * K := by
  have hrhs : 0 ≤ ρ ^ t * K := mul_nonneg (pow_nonneg hρ0 _) hK0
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
      simp only [hall, if_true]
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
        · rw [if_pos hv, hv, add_self_cube, if_pos (by omega), hψ0, one_mul]
        · have hne : c i + v0 + v ≠ 0 := fun h0 => hv ((add_eq_zero_iff_eq' _ _).mp h0).symm
          rw [if_neg hne] at hd
          rw [if_neg hv, if_neg]
          omega
      simp_rw [hsel, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
      rw [abs_mul]
      have h1 : |prodW ψ (Function.update c i 0)| ≤ ρ ^ t := by
        have := prodW_abs_le ψ hψ0 ρ hρ (Function.update c i 0)
        rwa [hjt] at this
      calc |wc h (c i + v0)| * |prodW ψ (Function.update c i 0)| ≤ K * ρ ^ t :=
            mul_le_mul (hK _) h1 (abs_nonneg _) hK0
        _ = ρ ^ t * K := mul_comm _ _
  · have : ∀ v, descF At t (prodW ψ) (a + At i v) = 0 := by
      intro v; apply descF_of_none
      rintro ⟨c, hc, hcv⟩; exact hex ⟨v, c, hc, hcv⟩
    simp_rw [this, mul_zero, Finset.sum_const_zero, abs_zero]; exact hrhs

end Descriptions

/-! ### The functional of Theorem 4 (`b = 2`) -/

section Agreement

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {d : ℕ}

/-- The block weight: `1` at zero and `-1/3` elsewhere; the description weight is
`prodW psi3 c = (-1/3)^(dlen c)`. -/
noncomputable def psi3 (c : Cube 2) : ℝ := if c = 0 then 1 else -1 / 3

/-- The indicator of zero in `𝔽₂²`; `1_{0}(A_i z) = 1` exactly when `z ∈ ker A_i`. -/
noncomputable def ind0 (v : Cube 2) : ℝ := if v = 0 then 1 else 0

lemma wc_ind0 (v : Cube 2) : wc ind0 v = 1 / 4 := by
  rw [show ind0 = fun z : Cube 2 => if z = 0 then (1:ℝ) else 0 from rfl, wc_delta]; norm_num

lemma sum_psi3 : ∑ w, psi3 w = 0 := by
  rw [show (∑ w, psi3 w) = ∑ w : Cube 2, (if w = 0 then (1:ℝ) else -1 / 3) from rfl,
    sum_ite_zero]
  norm_num

lemma prodW_psi3 (c : ι → Cube 2) : prodW psi3 c = (-1 / 3) ^ dlen c := by
  unfold prodW dlen psi3
  rw [Finset.prod_ite]
  simp [div_pow]

/-- `∑_v 1̂_{0}(v) ψ(e + v) = 0`. -/
lemma cancel_psi3 (e : Cube 2) : ∑ v, wc ind0 v * psi3 (e + v) = 0 := by
  simp_rw [wc_ind0]
  rw [← Finset.mul_sum,
    show (∑ v, psi3 (e + v)) = ∑ w, psi3 w from
      Fintype.sum_equiv (Equiv.addLeft e) _ _ (fun v => rfl), sum_psi3, mul_zero]

variable {At : ι → Cube 2 →+ Cube d} {t : ℕ}

/-- **Inequality (7.2).** `|F(T · 1_{0}(A_i ·))| ≤ 3^(-t) A(T)/4`. -/
theorem dual_bound (A : ι → Cube d → Cube 2) (hadj : ∀ i v x, dot v (A i x) = dot (At i v) x)
    (hS : StackRank At (2 * t + 2)) (i : ι) (T : Cube d → ℝ) :
    |dualF At t (prodW psi3) (fun x => T x * ind0 (A i x))| ≤ (1 / 3) ^ t * (1 / 4) * wnorm T := by
  have hψ0 : psi3 0 = 1 := by simp [psi3]
  have hρ : ∀ c, c ≠ 0 → |psi3 c| ≤ 1 / 3 := by
    intro c hc; rw [psi3, if_neg hc]; norm_num [abs_div]
  exact dualF_pull_le A hadj _ ind0 i T _ (core_prod hS psi3 hψ0 (1 / 3) (by norm_num) hρ ind0
    (1 / 4) (by norm_num) (fun v => by rw [wc_ind0]; norm_num) cancel_psi3 i)

/-- **The price of agreement** (conditional on the stack condition through `2t + 2` blocks): real
tables `W_j` that sum to one, each vanishing off the kernel of `A_{τ j}`, have total Walsh norm at
least `4 · 3^t`. -/
theorem agreement_price (A : ι → Cube d → Cube 2)
    (hadj : ∀ i v x, dot v (A i x) = dot (At i v) x) (hS : StackRank At (2 * t + 2))
    {J : Type*} [Fintype J] (τ : J → ι) (W : J → Cube d → ℝ) (hsum : ∀ z, ∑ j, W j z = 1)
    (hloc : ∀ j z, W j z = W j z * ind0 (A (τ j) z)) :
    4 * 3 ^ t ≤ ∑ j, wnorm (W j) := by
  have hψ0 : prodW (ι := ι) psi3 0 = 1 := by rw [prodW_psi3, dlen_zero, pow_zero]
  have e : (fun _ : Cube d => (1:ℝ)) = fun z => ∑ j, W j z := by funext z; rw [hsum]
  have h1 := dualF_const hS (prodW psi3) hψ0 (1 : ℝ)
  rw [e, dualF_sum] at h1
  have hW : ∀ j, W j = fun z => W j z * ind0 (A (τ j) z) := fun j => funext (hloc j)
  have key : (1:ℝ) ≤ (1 / 3) ^ t * (1 / 4) * ∑ j, wnorm (W j) := by
    calc (1:ℝ) = |∑ j, dualF At t (prodW psi3) (W j)| := by rw [h1, abs_one]
      _ ≤ ∑ j, |dualF At t (prodW psi3) (W j)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j, (1 / 3) ^ t * (1 / 4) * wnorm (W j) := by
          refine Finset.sum_le_sum (fun j _ => ?_)
          rw [hW j]
          refine (dual_bound A hadj hS (τ j) (W j)).trans (le_of_eq ?_)
          rw [← hW j]
      _ = (1 / 3) ^ t * (1 / 4) * ∑ j, wnorm (W j) := by rw [Finset.mul_sum]
  have h3 : (0:ℝ) < 3 ^ t := by positivity
  rw [show (1 / 3 : ℝ) ^ t * (1 / 4) * ∑ j, wnorm (W j) = (∑ j, wnorm (W j)) / (4 * 3 ^ t) by
    rw [one_div_pow]; field_simp] at key
  rwa [one_le_div (by positivity)] at key

end Agreement

end Gamma2Protocols
