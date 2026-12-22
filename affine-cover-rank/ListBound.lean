import Interp
import Bounds

/-!
# Finite cores of the list argument (Theorems 5 and 6 of the paper)

* `abs_chi`, `walsh_sq_sum`, `uncertainty`: Lemma 17, `2^d ≤ |{g ≠ 0}| · sp(g)` for `g ≠ 0`.
* `vanish_of_sparse`: a function of sparsity `σ` that vanishes outside a set `F` with
  `|F| σ < 2^d` is zero (the two uses of Lemma 17 in Lemma 20).
* `completion`: Lemma 19 (extension of two success strips to one table).
* `intersection_arith`: the erasure, discrepancy and list-size constants of Lemma 20.
* `markov_finset`, `initial_miss`, `pair_failure`, `failure_amplify`: Markov's inequality in finite
  form, the miss probability of the initial disjunction, and the union, conditioning and
  amplification constants of Lemma 21.
* `list_step`, `list_ratio`: the recursion arithmetic in the proof of Theorem 5.
* `sixtyfive_le`, `initial_a`, `initial_list`, `final_bound`: the initial list bound and the final
  constant of Theorem 5.
* `terminal_accepts`: the terminal counting step (a nonempty union of fibers of mass at least
  `2^(-d)` has mass at least `2^(-d)`).
* `cover_P_bound`, `onelog_input`, `logb_le_four_rpow`, `onelog_poly`: the arithmetic of Theorem 6.
-/

namespace AffineCoverRank

open Finset Real

variable {d : ℕ}

/-! ## Lemma 17: the uncertainty inequality -/

lemma abs_chi (u x : Cube d) : |chi u x| = 1 := by
  unfold chi sgn; split_ifs <;> simp

/-- Parseval for the unnormalized transform: `∑_u (walsh g u)^2 = 2^d ∑_x g(x)^2`. -/
theorem walsh_sq_sum (g : Cube d → ℝ) : ∑ u, walsh g u ^ 2 = 2 ^ d * ∑ x, g x ^ 2 := by
  have e : ∀ v, walsh g v = ∑ u, g u * chi u v := by
    intro v; simp only [walsh]; exact sum_congr rfl (fun x _ => by rw [chi_comm])
  simp_rw [e]; exact parseval g

/-- **Lemma 17 (uncertainty).** A nonzero `g : 𝔽₂^d → ℝ` satisfies
`2^d ≤ |{x : g x ≠ 0}| · sp(g)`, i.e. `sp(g) Pr[g ≠ 0] ≥ 1`. -/
theorem uncertainty (g : Cube d → ℝ) (hg : g ≠ 0) :
    (2 : ℝ) ^ d ≤ ((univ.filter fun x => g x ≠ 0).card : ℝ) * sp g := by
  classical
  obtain ⟨x0, -, hx0⟩ := Finset.exists_max_image univ (fun x => |g x|) univ_nonempty
  set m := |g x0| with hm_def
  have hm : 0 < m := by
    obtain ⟨y, hy⟩ : ∃ y, g y ≠ 0 := by
      by_contra h
      exact hg (funext fun y => by
        by_contra hy; exact h ⟨y, hy⟩)
    exact lt_of_lt_of_le (abs_pos.mpr hy) (hx0 y (mem_univ _))
  set Z := univ.filter fun x => g x ≠ 0
  set S := wsupp g
  have h2d : (0 : ℝ) < 2 ^ d := by positivity
  -- inversion at the maximizer
  have hinv : 2 ^ d * m ≤ ∑ u ∈ S, |walsh g u| := by
    have h1 := walsh_inversion g x0
    have e1 : 2 ^ d * m = |∑ u, walsh g u * chi u x0| := by
      rw [h1, abs_mul, abs_of_pos h2d]
    rw [e1]
    calc |∑ u, walsh g u * chi u x0| ≤ ∑ u, |walsh g u * chi u x0| := abs_sum_le_sum_abs _ _
      _ = ∑ u, |walsh g u| := by
          refine sum_congr rfl (fun u _ => ?_)
          rw [abs_mul, abs_chi, mul_one]
      _ = ∑ u ∈ S, |walsh g u| := by
          refine (sum_subset (subset_univ _) (fun u _ hu => ?_)).symm
          simp only [S, wsupp, mem_filter, mem_univ, true_and, not_not] at hu
          simp [hu]
  -- Cauchy–Schwarz
  have hcs : (∑ u ∈ S, |walsh g u|) ^ 2 ≤ (S.card : ℝ) * ∑ u ∈ S, |walsh g u| ^ 2 :=
    sq_sum_le_card_mul_sum_sq
  have hS2 : ∑ u ∈ S, |walsh g u| ^ 2 = ∑ u, walsh g u ^ 2 := by
    refine (sum_subset (subset_univ _) (fun u _ hu => ?_)).trans (sum_congr rfl ?_)
    · simp only [S, wsupp, mem_filter, mem_univ, true_and, not_not] at hu
      simp [hu]
    · intro u _; exact sq_abs _
  -- the mass bound
  have hmass : ∑ x, g x ^ 2 ≤ (Z.card : ℝ) * m ^ 2 := by
    calc ∑ x, g x ^ 2 = ∑ x ∈ Z, g x ^ 2 := by
          refine (sum_subset (subset_univ _) (fun x _ hx => ?_)).symm
          simp only [Z, mem_filter, mem_univ, true_and, not_not] at hx
          simp [hx]
      _ ≤ ∑ x ∈ Z, m ^ 2 := by
          refine sum_le_sum (fun x _ => ?_)
          have := hx0 x (mem_univ _)
          rw [← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) this 2
      _ = (Z.card : ℝ) * m ^ 2 := by rw [sum_const, nsmul_eq_mul]
  have hchain : (2 ^ d * m) ^ 2 ≤ (S.card : ℝ) * (2 ^ d * ((Z.card : ℝ) * m ^ 2)) := by
    calc (2 ^ d * m) ^ 2 ≤ (∑ u ∈ S, |walsh g u|) ^ 2 :=
          pow_le_pow_left₀ (by positivity) hinv 2
      _ ≤ (S.card : ℝ) * ∑ u ∈ S, |walsh g u| ^ 2 := hcs
      _ = (S.card : ℝ) * (2 ^ d * ∑ x, g x ^ 2) := by rw [hS2, walsh_sq_sum]
      _ ≤ (S.card : ℝ) * (2 ^ d * ((Z.card : ℝ) * m ^ 2)) := by gcongr
  have hpos : 0 < (2 : ℝ) ^ d * m ^ 2 := by positivity
  have : (2 : ℝ) ^ d * ((2 : ℝ) ^ d * m ^ 2) ≤ ((Z.card : ℝ) * S.card) * ((2 : ℝ) ^ d * m ^ 2) := by
    nlinarith
  have h3 := le_of_mul_le_mul_right this hpos
  simpa [sp, S] using h3

/-- A function of sparsity `σ` vanishing outside a set `F` with `|F| σ < 2^d` is zero. -/
theorem vanish_of_sparse (g : Cube d → ℝ) (F : Finset (Cube d)) (hF : ∀ x, x ∉ F → g x = 0)
    (hsmall : (F.card : ℝ) * sp g < 2 ^ d) : g = 0 := by
  classical
  by_contra hg
  have h := uncertainty g hg
  have hsub : (univ.filter fun x => g x ≠ 0) ⊆ F := by
    intro x hx
    simp only [mem_filter, mem_univ, true_and] at hx
    by_contra hxF; exact hx (hF x hxF)
  have hc : ((univ.filter fun x => g x ≠ 0).card : ℝ) ≤ F.card := by
    exact_mod_cast card_le_card hsub
  have : ((univ.filter fun x => g x ≠ 0).card : ℝ) * sp g ≤ F.card * sp g :=
    mul_le_mul_of_nonneg_right hc (by positivity)
  linarith

/-! ## Lemma 19: completion of two success strips -/

/-- **Lemma 19 (completion).** Let `E ⊆ ℝ^α`, `F ⊆ ℝ^β` be subspaces whose restrictions to
`GX ⊆ α` and `GY ⊆ β` are injective. If every column `f(·, y)`, `y ∈ GY`, lies in `E` and every
row `f(x, ·)`, `x ∈ GX`, lies in `F`, then some `f₀` has all columns in `E`, all rows in `F`, and
agrees with `f` on `(GX × β) ∪ (α × GY)`. -/
theorem completion {α β : Type*} [Fintype α] [DecidableEq α] (E : Submodule ℝ (α → ℝ))
    (F : Submodule ℝ (β → ℝ)) (GX : Finset α) (GY : Set β)
    (hE : ∀ e ∈ E, (∀ x ∈ GX, e x = 0) → e = 0) (hF : ∀ e ∈ F, (∀ y ∈ GY, e y = 0) → e = 0)
    (f : α → β → ℝ) (hcol : ∀ y ∈ GY, (fun x => f x y) ∈ E) (hrow : ∀ x ∈ GX, f x ∈ F) :
    ∃ f₀ : α → β → ℝ, (∀ y, (fun x => f₀ x y) ∈ E) ∧ (∀ x, f₀ x ∈ F) ∧
      ∀ x y, (x ∈ GX ∨ y ∈ GY) → f₀ x y = f x y := by
  classical
  -- restriction of `E` to `GX`
  let ρ : E →ₗ[ℝ] (GX → ℝ) :=
    { toFun := fun e x => (e : α → ℝ) x.1
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hker : LinearMap.ker ρ = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro e he
    have h0 : (e : α → ℝ) = 0 := hE e e.2 (fun x hx => congrFun he ⟨x, hx⟩)
    exact Subtype.ext h0
  obtain ⟨ι, hι⟩ := ρ.exists_leftInverse_of_injective hker
  have hιρ : ∀ e : E, ι (ρ e) = e := fun e => congrArg (fun φ => φ e) hι
  let v : β → (GX → ℝ) := fun y x => f x.1 y
  let f₀ : α → β → ℝ := fun x y => ((ι (v y) : E) : α → ℝ) x
  -- columns at `GY` are unchanged
  have hcolGY : ∀ y ∈ GY, ∀ x, f₀ x y = f x y := by
    intro y hy x
    have : v y = ρ ⟨fun x => f x y, hcol y hy⟩ := rfl
    simp only [f₀, this, hιρ]
  -- each row of `f₀` is a combination of the rows `f x'`, `x' ∈ GX`
  have hrowF : ∀ x, f₀ x ∈ F := by
    intro x
    have hexp : f₀ x = ∑ x' : GX,
        (((ι (fun j => if x' = j then (1 : ℝ) else 0)) : E) : α → ℝ) x • f x'.1 := by
      funext y
      have hv : v y = ∑ x' : GX, v y x' • (fun j => if x' = j then (1 : ℝ) else 0) :=
        pi_eq_sum_univ (v y)
      simp only [f₀]
      rw [hv, map_sum]
      simp only [map_smul, Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply,
        Pi.smul_apply, smul_eq_mul, v]
      exact sum_congr rfl (fun x' _ => by ring)
    rw [hexp]
    exact Submodule.sum_mem _ (fun x' _ => Submodule.smul_mem _ _ (hrow x'.1 x'.2))
  refine ⟨f₀, fun y => (ι (v y)).2, hrowF, ?_⟩
  intro x y hxy
  rcases hxy with hx | hy
  · have hdiff : f₀ x - f x ∈ F := Submodule.sub_mem _ (hrowF x) (hrow x hx)
    have h0 := hF _ hdiff (fun y' hy' => by
      simp only [Pi.sub_apply]; rw [hcolGY y' hy' x]; ring)
    have := congrFun h0 y
    simp only [Pi.sub_apply, Pi.zero_apply] at this
    linarith
  · exact hcolGY y hy x

/-! ## The constants of Lemma 20 -/

/-- **Constants of Lemma 20.** For `a ≥ 10`, `0 ≤ M ≤ 2^a` and `w ≤ a`: the erasure products
`2^a · 2^(-4a) < 1`; the two discrepancy prices `M + 2^(2a) 2^w` and `M² + M 2^(2a)` are at most
`2^(3a+1)`; `2^(3a+1) · 2^(-8a) < 1`; and eight lists of size `2^(2a)` have size at most
`2^(4a)`. -/
theorem intersection_arith {a M w : ℝ} (ha : 10 ≤ a) (hM0 : 0 ≤ M) (hM : M ≤ (2 : ℝ) ^ a)
    (hw : w ≤ a) :
    (2 : ℝ) ^ a * (2 : ℝ) ^ (-(4 * a)) < 1 ∧
    M + (2 : ℝ) ^ (2 * a) * (2 : ℝ) ^ w ≤ (2 : ℝ) ^ (3 * a + 1) ∧
    M ^ 2 + M * (2 : ℝ) ^ (2 * a) ≤ (2 : ℝ) ^ (3 * a + 1) ∧
    (2 : ℝ) ^ (3 * a + 1) * (2 : ℝ) ^ (-(8 * a)) < 1 ∧
    8 * (2 : ℝ) ^ (2 * a) ≤ (2 : ℝ) ^ (4 * a) := by
  have two : (1 : ℝ) < 2 := by norm_num
  have mono : ∀ x y : ℝ, x ≤ y → (2 : ℝ) ^ x ≤ (2 : ℝ) ^ y :=
    fun x y h => rpow_le_rpow_of_exponent_le two.le h
  have add : ∀ x y : ℝ, (2 : ℝ) ^ x * (2 : ℝ) ^ y = (2 : ℝ) ^ (x + y) :=
    fun x y => (rpow_add (by norm_num) x y).symm
  have e31 : (2 : ℝ) ^ (3 * a + 1) = 2 * (2 : ℝ) ^ (3 * a) := by
    rw [← add, rpow_one]; ring
  have h3a : (2 : ℝ) ^ a ≤ (2 : ℝ) ^ (3 * a) := mono _ _ (by linarith)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [add]; exact rpow_lt_one_of_one_lt_of_neg two (by linarith)
  · have : (2 : ℝ) ^ (2 * a) * (2 : ℝ) ^ w ≤ (2 : ℝ) ^ (3 * a) := by
      rw [add]; exact mono _ _ (by linarith)
    rw [e31]; linarith
  · have h2a : 0 ≤ (2 : ℝ) ^ (2 * a) := by positivity
    have hsq : M ^ 2 ≤ (2 : ℝ) ^ (2 * a) := by
      have : (2 : ℝ) ^ (2 * a) = ((2 : ℝ) ^ a) ^ 2 := by
        rw [← rpow_natCast, ← rpow_mul (by norm_num)]; ring_nf
      rw [this]; exact pow_le_pow_left₀ hM0 hM 2
    have hm : M * (2 : ℝ) ^ (2 * a) ≤ (2 : ℝ) ^ (3 * a) := by
      calc M * (2 : ℝ) ^ (2 * a) ≤ (2 : ℝ) ^ a * (2 : ℝ) ^ (2 * a) :=
            mul_le_mul_of_nonneg_right hM h2a
        _ = (2 : ℝ) ^ (3 * a) := by rw [add]; ring_nf
    have : (2 : ℝ) ^ (2 * a) ≤ (2 : ℝ) ^ (3 * a) := mono _ _ (by linarith)
    rw [e31]; linarith
  · rw [add]; exact rpow_lt_one_of_one_lt_of_neg two (by linarith)
  · have e8 : (8 : ℝ) = (2 : ℝ) ^ (3 : ℝ) := by norm_num
    rw [e8, add]; exact mono _ _ (by linarith)

/-! ## Probability constants -/

/-- **Markov's inequality** for finitely many weighted values. -/
theorem markov_finset {ι : Type*} (I : Finset ι) (μ q : ι → ℝ) (hμ : ∀ i ∈ I, 0 ≤ μ i)
    (hq : ∀ i ∈ I, 0 ≤ q i) {θ : ℝ} (hθ : 0 < θ) :
    ∑ i ∈ I.filter (fun i => θ ≤ q i), μ i ≤ (∑ i ∈ I, μ i * q i) / θ := by
  classical
  rw [le_div_iff₀ hθ, sum_mul]
  calc ∑ i ∈ I.filter (fun i => θ ≤ q i), μ i * θ
      ≤ ∑ i ∈ I.filter (fun i => θ ≤ q i), μ i * q i := by
        refine sum_le_sum (fun i hi => ?_)
        rw [mem_filter] at hi
        exact mul_le_mul_of_nonneg_left hi.2 (hμ i hi.1)
    _ ≤ ∑ i ∈ I, μ i * q i :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
          (fun i hi _ => mul_nonneg (hμ i hi) (hq i hi))

lemma exp_neg_le_two_rpow_neg {x : ℝ} (hx : 0 ≤ x) : exp (-x) ≤ (2 : ℝ) ^ (-x) := by
  rw [rpow_def_of_pos (by norm_num)]
  apply exp_le_exp.mpr
  have := log_two_lt_d9
  nlinarith

/-- **Initial miss probability (Theorem 5).** If `0 < γ ≤ 1`, `a ≥ 0` and `t ≥ 32 a / γ`, then
`(1 - γ)^t ≤ 2^(-32 a)`. -/
theorem initial_miss {γ a : ℝ} {t : ℕ} (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) (ha : 0 ≤ a)
    (ht : 32 * a / γ ≤ t) : (1 - γ) ^ t ≤ (2 : ℝ) ^ (-(32 * a)) := by
  have h1 : (1 - γ) ^ t ≤ (exp (-γ)) ^ t :=
    pow_le_pow_left₀ (by linarith) (by linarith [add_one_le_exp (-γ)]) t
  have h2 : (exp (-γ)) ^ t = exp (-(γ * t)) := by
    rw [← exp_nat_mul]; ring_nf
  have h3 : 32 * a ≤ γ * t := by
    rw [div_le_iff₀ hγ0] at ht; linarith
  calc (1 - γ) ^ t ≤ exp (-(γ * t)) := h1.trans h2.le
    _ ≤ exp (-(32 * a)) := exp_le_exp.mpr (by linarith)
    _ ≤ (2 : ℝ) ^ (-(32 * a)) := exp_neg_le_two_rpow_neg (by linarith)

/-- **Union and conditioning (Lemma 21).** If each side fails with probability at most
`2^(-28a)` and the event `J` has probability at least `1/2`, the conditioned failure probability
is at most `2^(2-28a)`. -/
theorem pair_failure {pA pB pJ a : ℝ} (hA : pA ≤ (2 : ℝ) ^ (-(28 * a)))
    (hB : pB ≤ (2 : ℝ) ^ (-(28 * a))) (hJ : 1 / 2 ≤ pJ) :
    (pA + pB) / pJ ≤ (2 : ℝ) ^ (2 - 28 * a) := by
  have hJ0 : 0 < pJ := by linarith
  have e : (2 : ℝ) ^ (2 - 28 * a) = 4 * (2 : ℝ) ^ (-(28 * a)) := by
    rw [show (2 : ℝ) - 28 * a = 2 + (-(28 * a)) by ring, rpow_add (by norm_num)]
    norm_num
  rw [e, div_le_iff₀ hJ0]
  have : 0 ≤ (2 : ℝ) ^ (-(28 * a)) := by positivity
  nlinarith

/-- **Amplification (Lemma 21).** For `a ≥ 1/6`, `(2^(2-28a))^8 = 2^(16-224a) ≤ 2^(-32·(4a))`. -/
theorem failure_amplify {a : ℝ} (ha : 1 / 6 ≤ a) :
    ((2 : ℝ) ^ (2 - 28 * a)) ^ 8 ≤ (2 : ℝ) ^ (-(32 * (4 * a))) := by
  rw [← rpow_natCast, ← rpow_mul (by norm_num)]
  apply rpow_le_rpow_of_exponent_le (by norm_num)
  push_cast
  linarith

/-! ## The recursion of Theorem 5 -/

/-- **One resampling step (Theorem 5).** If `ℓ ≥ 1024 d`, `0 < a < d` and `ℓ' ≥ 3ℓ/4`, then
`d' = 128 d²/ℓ` satisfies `d' ≤ d/8`, `ℓ' ≥ 1024 d'`, `ℓ' > 2 a'` with `a' = 4a`, and the ratio
`d/a` drops by a factor at least `32`. -/
theorem list_step {l d a l' : ℝ} (ha : 0 < a) (hl : 1024 * d ≤ l) (hda : a < d)
    (hl' : 3 * l / 4 ≤ l') :
    128 * d ^ 2 / l ≤ d / 8 ∧ 1024 * (128 * d ^ 2 / l) ≤ l' ∧ 2 * (4 * a) < l' ∧
      (128 * d ^ 2 / l) / (4 * a) ≤ (d / a) / 32 := by
  have hd : 0 < d := ha.trans hda
  have hl0 : 0 < l := by linarith
  have h1 : 128 * d ^ 2 / l ≤ d / 8 := by
    rw [div_le_iff₀ hl0]; nlinarith
  refine ⟨h1, ?_, ?_, ?_⟩
  · have : 768 * d ≤ l' := by linarith
    linarith
  · linarith
  · rw [div_le_iff₀ (by positivity : (0 : ℝ) < 4 * a)]
    have : d / a / 32 * (4 * a) = d / 8 := by field_simp; ring
    rw [this]; exact h1

/-- The ratio after a step: `(3ℓ/4) / (128 d²/ℓ) = (3/512) (ℓ/d)²`. -/
theorem list_ratio {l d : ℝ} (hl : 0 < l) (hd : 0 < d) :
    (3 * l / 4) / (128 * d ^ 2 / l) = 3 / 512 * (l / d) ^ 2 := by
  field_simp; ring

/-! ## The initial list and the final constant of Theorem 5 -/

/-- `65 P ≤ 2^P` for `P ≥ 10`. -/
theorem sixtyfive_le {P : ℝ} (hP : 10 ≤ P) : 65 * P ≤ (2 : ℝ) ^ P := by
  have e : (2 : ℝ) ^ P = 2 ^ (10 : ℝ) * 2 ^ (P - 10) := by
    rw [← rpow_add (by norm_num)]; ring_nf
  have h10 : (2 : ℝ) ^ (10 : ℝ) = 1024 := by norm_num
  have hb : 1 + (P - 10) / 2 ≤ (2 : ℝ) ^ (P - 10) := by
    rw [rpow_def_of_pos (by norm_num)]
    have := add_one_le_exp (log 2 * (P - 10))
    have hl := log_two_gt_d9
    nlinarith
  rw [e, h10]; nlinarith

/-- `a = 2P` satisfies `a ≥ 10 + log₂ M + w` when `P = 10 + log₂(M/γ) + w`, `M ≥ 1`,
`0 < γ ≤ 1`, `w ≥ 0`. -/
theorem initial_a {P M γ w : ℝ} (hP : P = 10 + logb 2 (M / γ) + w) (hM : 1 ≤ M) (hγ0 : 0 < γ)
    (hγ1 : γ ≤ 1) (hw : 0 ≤ w) : 10 + logb 2 M + w ≤ 2 * P := by
  have h1 : logb 2 M ≤ logb 2 (M / γ) :=
    logb_le_logb_of_le (by norm_num) (by linarith) (le_div_self (by linarith) hγ0 hγ1)
  have h2 : 0 ≤ logb 2 M := logb_nonneg (by norm_num) hM
  linarith

/-- **Initial list bound (Theorem 5).** With `P = 10 + log₂(M/γ) + w ≥ 10`, `M ≥ 1`,
`0 < γ ≤ 1`, `w ≥ 0` and `t ≤ 64P/γ + 1`, the list of `t` tests has size `t M ≤ 2^(2P)`. -/
theorem initial_list {P M γ w t : ℝ} (hP : P = 10 + logb 2 (M / γ) + w) (hP10 : 10 ≤ P)
    (hM : 1 ≤ M) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) (hw : 0 ≤ w)
    (ht : t ≤ 64 * P / γ + 1) : t * M ≤ (2 : ℝ) ^ (2 * P) := by
  have hMγ0 : 0 < M / γ := div_pos (by linarith) hγ0
  have hMγ : M / γ = (2 : ℝ) ^ (P - 10 - w) := by
    have : logb 2 (M / γ) = P - 10 - w := by linarith
    rw [← this, rpow_logb (by norm_num) (by norm_num) hMγ0]
  have ht65 : t ≤ 65 * P / γ := by
    have : 1 ≤ P / γ := by rw [le_div_iff₀ hγ0]; linarith
    calc t ≤ 64 * P / γ + 1 := ht
      _ ≤ 64 * P / γ + P / γ := by linarith
      _ = 65 * P / γ := by ring
  have hpow : (2 : ℝ) ^ (P - 10 - w) ≤ (2 : ℝ) ^ (P - 10) :=
    rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  have h65 := sixtyfive_le hP10
  have e2 : (2 : ℝ) ^ (2 * P) = 2 ^ P * 2 ^ (P - 10) * 2 ^ (10 : ℝ) := by
    rw [← rpow_add (by norm_num), ← rpow_add (by norm_num)]; ring_nf
  have h10 : (2 : ℝ) ^ (10 : ℝ) = 1024 := by norm_num
  have hP0 : 0 ≤ (2 : ℝ) ^ (P - 10) := by positivity
  calc t * M ≤ 65 * P / γ * M := mul_le_mul_of_nonneg_right ht65 (by linarith)
    _ = 65 * P * (M / γ) := by ring
    _ ≤ 65 * P * (2 : ℝ) ^ (P - 10) := by rw [hMγ]; gcongr
    _ ≤ 2 ^ P * 2 ^ (P - 10) := by gcongr
    _ ≤ 2 ^ P * 2 ^ (P - 10) * 1024 := by
        have : 0 ≤ (2 : ℝ) ^ P * 2 ^ (P - 10) := by positivity
        linarith
    _ = (2 : ℝ) ^ (2 * P) := by rw [e2, h10]

/-- **Final constant (Theorem 5).** If `γ ≤ P`, `0 < γ`, `w ≥ 0` and
`log K < 1024 w ⌈64P/γ⌉`, then `log K < 2^17 (w/γ) P`. The ceiling step needs only `P/γ ≥ 1`. -/
theorem final_bound {lK w γ P : ℝ} (hγ0 : 0 < γ) (hγP : γ ≤ P) (hw : 0 ≤ w)
    (hK : lK < 1024 * w * (⌈64 * P / γ⌉₊ : ℝ)) : lK < 2 ^ 17 * (w / γ) * P := by
  have hP0 : 0 < P := lt_of_lt_of_le hγ0 hγP
  have hc : (⌈64 * P / γ⌉₊ : ℝ) ≤ 65 * P / γ := by
    have h1 : (⌈64 * P / γ⌉₊ : ℝ) < 64 * P / γ + 1 := Nat.ceil_lt_add_one (by positivity)
    have : 1 ≤ P / γ := by rw [le_div_iff₀ hγ0]; linarith
    have e : 65 * P / γ = 64 * P / γ + P / γ := by ring
    linarith
  calc lK < 1024 * w * (⌈64 * P / γ⌉₊ : ℝ) := hK
    _ ≤ 1024 * w * (65 * P / γ) := by gcongr
    _ = 66560 * (w / γ) * P := by ring
    _ ≤ 2 ^ 17 * (w / γ) * P := by
        have : 0 ≤ (w / γ) * P := by positivity
        nlinarith

/-! ## The terminal step -/

/-- **Terminal counting step (Theorem 5).** Let the failure set of a test be the preimage of a set
`bad` of answers under the answer map `φ`, and let every fiber of `φ` have at least
`2^(-d) |Ω|` points. If the failure set has fewer than `2^(-d) |Ω|` points, it is empty. -/
theorem terminal_accepts {Ω α : Type*} [Fintype Ω] [DecidableEq α] (φ : Ω → α) (bad : Finset α)
    {δd : ℝ} (hfib : ∀ x, δd * Fintype.card Ω ≤ (univ.filter fun y => φ y = φ x).card)
    (hfail : ((univ.filter fun y => φ y ∈ bad).card : ℝ) < δd * Fintype.card Ω) :
    ∀ x, φ x ∉ bad := by
  intro x hx
  have hsub : (univ.filter fun y => φ y = φ x) ⊆ univ.filter fun y => φ y ∈ bad := by
    intro y hy
    simp only [mem_filter, mem_univ, true_and] at hy ⊢
    rw [hy]; exact hx
  have : ((univ.filter fun y => φ y = φ x).card : ℝ) ≤ (univ.filter fun y => φ y ∈ bad).card := by
    exact_mod_cast card_le_card hsub
  linarith [hfib x]

/-! ## Theorem 6 -/

/-- **The parameter `P` for affine pieces (Theorem 6).** With `w ≥ 3`, `s ≥ 1`, `δ > 0`,
`2^w ≥ 8s/δ`, `r ≥ 1`, `τ = δ²/(128 s)`, `M = 2^w r/τ` and `γ = δ/2`:
`P = 10 + log₂(M/γ) + w ≤ 8w + log₂ r`, and `2^17 (w/γ) P ≤ 2^18 (w/δ)(8w + log₂ r)`. -/
theorem cover_P_bound {w s δ r : ℝ} (hw : 3 ≤ w) (hs : 1 ≤ s) (hδ0 : 0 < δ)
    (hW : 8 * s / δ ≤ (2 : ℝ) ^ w) (hr : 1 ≤ r) :
    10 + logb 2 ((2 : ℝ) ^ w * r / (δ ^ 2 / (128 * s)) / (δ / 2)) + w ≤ 8 * w + logb 2 r ∧
    2 ^ 17 * (w / (δ / 2)) * (10 + logb 2 ((2 : ℝ) ^ w * r / (δ ^ 2 / (128 * s)) / (δ / 2)) + w)
      ≤ 2 ^ 18 * (w / δ) * (8 * w + logb 2 r) := by
  have hs0 : 0 < s := by linarith
  have hr0 : 0 < r := by linarith
  have h2w : 0 < (2 : ℝ) ^ w := by positivity
  -- `s/δ ≤ 2^(w-3)` and `1/δ ≤ 2^(w-3)`
  have e3 : (2 : ℝ) ^ w = 8 * 2 ^ (w - 3) := by
    rw [show (8 : ℝ) = 2 ^ (3 : ℝ) by norm_num, ← rpow_add (by norm_num)]; ring_nf
  set c := (2 : ℝ) ^ (w - 3) with hc
  have hc0 : 0 < c := by positivity
  have hsδ : s / δ ≤ c := by
    have : 8 * (s / δ) ≤ 8 * c := by rw [← e3]; rw [mul_div_assoc'] ; exact hW
    linarith
  have hδc : 1 / δ ≤ c := by
    have : 1 / δ ≤ s / δ := div_le_div_of_nonneg_right hs hδ0.le
    linarith
  -- the argument of the logarithm
  have eM : (2 : ℝ) ^ w * r / (δ ^ 2 / (128 * s)) / (δ / 2) = 2 ^ w * r * (256 * (s / δ) * (1 / δ) ^ 2) := by
    field_simp; ring
  have hbound : (2 : ℝ) ^ w * r * (256 * (s / δ) * (1 / δ) ^ 2) ≤ 2 ^ (4 * w - 1) * r := by
    have h1 : (s / δ) * (1 / δ) ^ 2 ≤ c * c ^ 2 := by
      have hsd0 : 0 ≤ s / δ := by positivity
      have hid0 : 0 ≤ 1 / δ := by positivity
      exact mul_le_mul hsδ (pow_le_pow_left₀ hid0 hδc 2) (by positivity) hc0.le
    have e4 : (2 : ℝ) ^ (4 * w - 1) = 2 ^ w * (256 * (c * c ^ 2)) := by
      rw [hc, show (256 : ℝ) = 2 ^ (8 : ℝ) by norm_num, ← rpow_natCast, ← rpow_mul (by norm_num),
        ← rpow_add (by norm_num), ← rpow_add (by norm_num), ← rpow_add (by norm_num)]
      ring_nf
    rw [e4]
    have : 0 ≤ (2 : ℝ) ^ w * r := by positivity
    nlinarith
  have harg0 : 0 < (2 : ℝ) ^ w * r * (256 * (s / δ) * (1 / δ) ^ 2) := by positivity
  have hlog : logb 2 ((2 : ℝ) ^ w * r / (δ ^ 2 / (128 * s)) / (δ / 2)) ≤ 4 * w - 1 + logb 2 r := by
    rw [eM]
    calc logb 2 ((2 : ℝ) ^ w * r * (256 * (s / δ) * (1 / δ) ^ 2))
        ≤ logb 2 ((2 : ℝ) ^ (4 * w - 1) * r) := logb_le_logb_of_le (by norm_num) harg0 hbound
      _ = 4 * w - 1 + logb 2 r := by
          rw [logb_mul (by positivity) (by positivity), logb_rpow (by norm_num) (by norm_num)]
  have hP : 10 + logb 2 ((2 : ℝ) ^ w * r / (δ ^ 2 / (128 * s)) / (δ / 2)) + w ≤ 8 * w + logb 2 r := by
    linarith
  refine ⟨hP, ?_⟩
  have e5 : 2 ^ 17 * (w / (δ / 2)) = 2 ^ 18 * (w / δ) := by field_simp
  rw [e5]
  exact mul_le_mul_of_nonneg_left hP (by positivity)

/-- **Input of the consequence of Theorem 6.** If `w₀ ≤ 1 + log₂(8s/δ)`, `s ≤ C L^B`, `L ≥ 1`,
`r ≥ 1`, then `2^18 (w₀/δ)(8w₀ + log₂ r) ≤ Q q (q + y)` with `E = 1 + B + |log₂(8C/δ)|`,
`Q = 2^21 E²/δ`, `q = log₂(2L)` and `y = log₂(2 + r)`. -/
theorem onelog_input {δ C B L s w r : ℝ} (hδ : 0 < δ) (hC : 0 < C) (hB : 0 ≤ B) (hL : 1 ≤ L)
    (hs : 0 < s) (hsC : s ≤ C * L ^ B) (hw0 : 0 ≤ w) (hw : w ≤ 1 + logb 2 (8 * s / δ))
    (hr : 1 ≤ r) :
    2 ^ 18 * (w / δ) * (8 * w + logb 2 r) ≤
      (2 ^ 21 * (1 + B + |logb 2 (8 * C / δ)|) ^ 2 / δ) * logb 2 (2 * L) *
        (logb 2 (2 * L) + logb 2 (2 + r)) := by
  set E := 1 + B + |logb 2 (8 * C / δ)| with hE
  set q := logb 2 (2 * L) with hq
  set y := logb 2 (2 + r) with hy
  have hL0 : 0 < L := by linarith
  have hlogL0 : 0 ≤ logb 2 L := logb_nonneg (by norm_num) hL
  have hqL : q = 1 + logb 2 L := by
    rw [hq, logb_mul (by norm_num) hL0.ne', logb_self_eq_one (by norm_num)]
  have hq1 : 1 ≤ q := by linarith
  have habs : 0 ≤ |logb 2 (8 * C / δ)| := abs_nonneg _
  have hE1 : 1 ≤ E := by linarith
  -- `log₂(8s/δ) ≤ log₂(8C/δ) + B log₂ L`
  have hLB : 0 < L ^ B := rpow_pos_of_pos hL0 B
  have h8 : logb 2 (8 * s / δ) ≤ logb 2 (8 * C / δ) + B * logb 2 L := by
    have hle : 8 * s / δ ≤ (8 * C / δ) * L ^ B := by
      rw [div_mul_eq_mul_div, mul_assoc]
      exact div_le_div_of_nonneg_right (by nlinarith) hδ.le
    have h1 := logb_le_logb_of_le (b := 2) (by norm_num) (by positivity) hle
    rw [logb_mul (by positivity) hLB.ne'] at h1
    have h2 : logb 2 (L ^ B) = B * logb 2 L := by
      simp only [logb, log_rpow hL0]; ring
    linarith
  have hwE : w ≤ E * q := by
    have hBq : B * logb 2 L ≤ B * q := mul_le_mul_of_nonneg_left (by linarith) hB
    have : logb 2 (8 * C / δ) ≤ |logb 2 (8 * C / δ)| := le_abs_self _
    have : (1 + |logb 2 (8 * C / δ)|) ≤ (1 + |logb 2 (8 * C / δ)|) * q := by nlinarith
    calc w ≤ 1 + |logb 2 (8 * C / δ)| + B * q := by linarith
      _ ≤ E * q := by rw [hE]; nlinarith
  have hlr0 : 0 ≤ logb 2 r := logb_nonneg (by norm_num) hr
  have hry : logb 2 r ≤ y := logb_le_logb_of_le (by norm_num) (by linarith) (by linarith)
  have hy0 : 0 ≤ y := le_trans hlr0 hry
  have h8w : 8 * w + logb 2 r ≤ 8 * E * (q + y) := by nlinarith
  have hq0 : 0 ≤ q := by linarith
  calc 2 ^ 18 * (w / δ) * (8 * w + logb 2 r)
      ≤ 2 ^ 18 * (E * q / δ) * (8 * E * (q + y)) := by
        apply mul_le_mul _ h8w (by positivity) (by positivity)
        exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hwE hδ.le) (by norm_num)
    _ = (2 ^ 21 * E ^ 2 / δ) * q * (q + y) := by field_simp; ring

/-- `log₂ x ≤ 4 x^(1/4)` for `x ≥ 1`. -/
theorem logb_le_four_rpow {x : ℝ} (hx : 1 ≤ x) : logb 2 x ≤ 4 * x ^ ((1 : ℝ) / 4) := by
  have hx0 : 0 < x := by linarith
  set y := x ^ ((1 : ℝ) / 4) with hy
  have hy0 : 0 < y := by positivity
  have hy4 : y ^ 4 = x := by
    rw [hy, ← rpow_natCast, ← rpow_mul hx0.le]; norm_num
  -- `log y ≤ y / e`
  have he := exp_one_gt_d9
  have hlog : log y ≤ y / exp 1 := by
    have := log_le_sub_one_of_pos (show 0 < y / exp 1 by positivity)
    rw [log_div hy0.ne' (exp_pos 1).ne', log_exp] at this
    linarith
  have hlx : log x = 4 * log y := by rw [← hy4, log_pow]; norm_num
  have hl := log_two_gt_d9
  rw [logb, hlx, div_le_iff₀ (by linarith)]
  have h1 : y / exp 1 ≤ y / 2.7 := div_le_div_of_nonneg_left hy0.le (by norm_num) (by linarith)
  have h2 : y / 2.7 ≤ y * log 2 := by
    have hk : 0 ≤ y * (log 2 * 2.7 - 1) := mul_nonneg hy0.le (by linarith)
    rw [div_le_iff₀ (by norm_num)]; nlinarith
  linarith

/-- **Polynomially many pieces (Theorem 6).** If `L ≥ 1`, `Q ≥ 1`, `y ≥ log₂ 3` and
`L ≤ 1 + Q q (q + y)` with `q = log₂(2L)`, then `L / q ≤ 5700 Q² y`. -/
theorem onelog_poly {L Q y : ℝ} (hL : 1 ≤ L) (hQ : 1 ≤ Q) (hy : logb 2 3 ≤ y)
    (h : L ≤ 1 + Q * logb 2 (2 * L) * (logb 2 (2 * L) + y)) :
    L / logb 2 (2 * L) ≤ 5700 * Q ^ 2 * y := by
  set q := logb 2 (2 * L) with hq
  have hq1 : 1 ≤ q := by
    rw [hq, logb_mul (by norm_num) (by linarith), logb_self_eq_one (by norm_num)]
    linarith [logb_nonneg (b := 2) (by norm_num) hL]
  have hq0 : 0 < q := by linarith
  have hl3 := logb_three_bounds
  have hy0 : 3 / 2 ≤ y := by linarith [hl3.1]
  have h2 : L ≤ 2 * Q * q * (q + y) := by
    have h3 : 1 ≤ q * (q + y) := by nlinarith
    have : 1 ≤ Q * q * (q + y) := by nlinarith
    nlinarith
  rw [div_le_iff₀ hq0]
  rcases le_or_gt (4 * Q * q ^ 2) L with hbig | hsmall
  · -- `L / q ≤ 4 Q y`
    have : L ≤ 4 * Q * y * q := by nlinarith
    have : 4 * Q * y * q ≤ 5700 * Q ^ 2 * y * q := by
      have : 4 * Q ≤ 5700 * Q ^ 2 := by nlinarith
      have hyq : 0 ≤ y * q := by positivity
      nlinarith
    linarith
  · -- `L < 8464 Q²`
    have hq4 : q ≤ 4 * (2 * L) ^ ((1 : ℝ) / 4) := logb_le_four_rpow (by linarith)
    set σ := sqrt L with hσ
    have hσ0 : 0 ≤ σ := sqrt_nonneg L
    have hσ2 : σ ^ 2 = L := sq_sqrt (by linarith)
    have hsq : ((2 * L) ^ ((1 : ℝ) / 4)) ^ 2 = sqrt (2 * L) := by
      rw [← rpow_natCast, ← rpow_mul (by linarith), sqrt_eq_rpow]; norm_num
    have hs2 : sqrt (2 * L) ≤ 1.4143 * σ := by
      rw [hσ, sqrt_mul (by norm_num)]
      have : sqrt 2 ≤ 1.4143 := by
        rw [sqrt_le_left (by norm_num)]; norm_num
      exact mul_le_mul_of_nonneg_right this (sqrt_nonneg L)
    have hq2 : q ^ 2 ≤ 23 * σ := by
      have h0 : 0 ≤ (2 * L) ^ ((1 : ℝ) / 4) := by positivity
      have : q ^ 2 ≤ 16 * ((2 * L) ^ ((1 : ℝ) / 4)) ^ 2 := by
        have := pow_le_pow_left₀ hq0.le hq4 2
        nlinarith
      rw [hsq] at this
      nlinarith
    have hσQ : σ < 92 * Q := by
      have : σ ^ 2 < 92 * Q * σ := by nlinarith
      have hσpos : 0 < σ := by
        rw [hσ]; exact sqrt_pos.mpr (by linarith)
      nlinarith
    have hL8464 : L < 8464 * Q ^ 2 := by nlinarith
    have : L ≤ L * q := by nlinarith
    have : 8464 * Q ^ 2 ≤ 5700 * Q ^ 2 * y * q := by
      have hyq : 3 / 2 ≤ y * q := by nlinarith
      nlinarith
    linarith

end AffineCoverRank
