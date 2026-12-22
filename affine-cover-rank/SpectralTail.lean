import Entropy

/-!
# The tail inequality and the spectral entropy bound without pieces (Lemma 24, Theorem 9)

* `sum_translate`, `walsh_conv`, `parseval_walsh`, `conv_energy_le`: the Walsh transform of
  `y ↦ ∑ₓ a(x) g(x+y)` is `â ĝ`, so the full XOR matrix of `g` has operator norm at most
  `max |ĝ|` (unnormalized transform).
* `sum_table_eq`: the squared Frobenius norm of a restricted XOR table counts each sum `z` with
  its number of representations.
* `rank_add_le'`, `tbl`: subadditivity of rank, the restricted table.
* `tail_rank` (Lemma 24): `δ ∑_{u ∉ T} ĝ(u)² ≤ m (rank + |T|)` whenever `ĝ(u)² ≤ m` off `T`.
* `tail_decay`: from `δ T(t) ≤ (r + t) p_t` and `T(t+1) = T(t) - p_t` to `T(t) ≤ (r/(r+t))^δ`.
* `gibbs`: `∑ p log₂(1/p) ≤ ∑ p log₂(1/q)` for a probability vector `p` and `∑ q ≤ 1`.
* `entropy_of_tails`: the shell argument, from the tail bound to
  `H(p) ≤ log₂ r + μ - 1 + log₂(e(μ+1))`, `μ = 1/(1 - 2^{-δ})`.
* `ent_const`: `μ - 1 + log₂(e(μ+1)) ≤ 3/δ + 2` for `0 < δ ≤ 1`.
* `ent_power`, `ent_comm`: the arithmetic of Corollary 5.
-/

namespace AffineCoverRank

open Finset Real Matrix

variable {d : ℕ}

/-! ## The operator and Frobenius norms of a restricted XOR table -/

lemma sum_translate (h : Cube d → ℝ) (x : Cube d) : ∑ y, h (x + y) = ∑ z, h z :=
  Fintype.sum_equiv (Equiv.addLeft x) _ _ (fun _ => rfl)

/-- The Walsh transform of a correlation is the product of the transforms. -/
lemma walsh_conv (a g : Cube d → ℝ) (u : Cube d) :
    walsh (fun y => ∑ x, a x * g (x + y)) u = walsh a u * walsh g u := by
  simp only [walsh, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  have h : ∀ y, a x * g (x + y) * chi u y = a x * chi u x * (g (x + y) * chi u (x + y)) := by
    intro y
    rw [chi_add_right]
    have hs := chi_mul_self u x
    linear_combination (-(a x * g (x + y) * chi u y)) * hs
  rw [Finset.sum_congr rfl (fun y _ => h y), ← Finset.mul_sum,
    sum_translate (fun z => g z * chi u z) x]

/-- Parseval for the unnormalized transform: `∑ ĝ² = 2^d ∑ g²`. -/
lemma parseval_walsh (h : Cube d → ℝ) : ∑ u, walsh h u ^ 2 = 2 ^ d * ∑ z, h z ^ 2 := by
  have e : ∀ v, walsh h v = ∑ u, h u * chi u v := fun v => by
    simp only [walsh]
    exact Finset.sum_congr rfl (fun u _ => by rw [chi_comm])
  simp_rw [e]
  exact parseval h

/-- **Operator norm of the full XOR matrix.** If `ĝ(u)² ≤ m` for all `u`, then
`∑_y (∑_x a(x) g(x+y))² ≤ m ∑ a²`. -/
lemma conv_energy_le (a g : Cube d → ℝ) {m : ℝ} (hm : ∀ u, walsh g u ^ 2 ≤ m) :
    ∑ y, (∑ x, a x * g (x + y)) ^ 2 ≤ m * ∑ x, a x ^ 2 := by
  have h1 := parseval_walsh (fun y => ∑ x, a x * g (x + y))
  have h2 := parseval_walsh a
  simp only [walsh_conv] at h1
  have hpos : (0 : ℝ) < 2 ^ d := by positivity
  have h3 : ∑ u, (walsh a u * walsh g u) ^ 2 ≤ m * ∑ u, walsh a u ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum (fun u _ => ?_)
    have := mul_le_mul_of_nonneg_left (hm u) (sq_nonneg (walsh a u))
    rw [mul_pow]; linarith
  rw [h1, h2] at h3
  have h4 : 2 ^ d * ∑ y, (∑ x, a x * g (x + y)) ^ 2 ≤ 2 ^ d * (m * ∑ x, a x ^ 2) := by
    linarith
  exact le_of_mul_le_mul_left h4 hpos

/-- **Frobenius norm of a restricted XOR table.** -/
lemma sum_table_eq (h : Cube d → ℝ) (X Y : Finset (Cube d)) :
    ∑ x ∈ X, ∑ y ∈ Y, h (x + y) = ∑ z, h z * ((X.filter fun x => x + z ∈ Y).card : ℝ) := by
  have e1 : ∀ x, ∑ y ∈ Y, h (x + y) = ∑ z, if x + z ∈ Y then h z else 0 := by
    intro x
    rw [← Finset.sum_filter]
    refine Finset.sum_nbij' (fun y => x + y) (fun z => x + z) ?_ ?_ ?_ ?_ ?_
    · intro y hy
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [← add_assoc, add_self_cube, zero_add]; exact hy
    · intro z hz
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz
      exact hz
    · intro y _; rw [← add_assoc, add_self_cube, zero_add]
    · intro z _; rw [← add_assoc, add_self_cube, zero_add]
    · intro y _; rfl
  simp_rw [e1]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun z _ => ?_)
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]

/-- Subadditivity of matrix rank. -/
lemma rank_add_le' {m n : Type*} [Fintype m] [Fintype n] (A B : Matrix m n ℝ) :
    (A + B).rank ≤ A.rank + B.rank := by
  unfold Matrix.rank
  rw [Matrix.mulVecLin_add]
  calc Module.finrank ℝ (LinearMap.range (A.mulVecLin + B.mulVecLin))
      ≤ Module.finrank ℝ
          (LinearMap.range A.mulVecLin ⊔ LinearMap.range B.mulVecLin : Submodule ℝ (m → ℝ)) :=
        Submodule.finrank_mono (LinearMap.range_add_le _ _)
    _ ≤ _ := Submodule.finrank_add_le_finrank_add_finrank _ _

/-- The restricted XOR table `(g(x+y))_{x ∈ X, y ∈ Y}`. -/
def tbl (g : Cube d → ℝ) (X Y : Finset (Cube d)) : Matrix X Y ℝ :=
  Matrix.of fun x y => g (x.1 + y.1)

lemma walsh_chi (v u : Cube d) : walsh (chi v) u = if u = v then 2 ^ d else 0 := by
  simp only [walsh]
  have : ∀ x, chi v x * chi u x = chi (v + u) x := fun x => (chi_add_left v u x).symm
  simp_rw [this, sum_chi, add_eq_zero_iff_eq']
  by_cases h : u = v
  · simp [h]
  · simp [h, Ne.symm h]

/-- **Lemma 24 (tail inequality).** Let `X, Y` satisfy the floor `|X ∩ (z + Y)| ≥ δ 2^d` for
every `z`, let `T` be a set of frequencies and `m ≥ ĝ(u)²` for `u ∉ T`. Then
`δ ∑_{u ∉ T} ĝ(u)² ≤ m (rank + |T|)` (unnormalized transform, so this is
`rank + |T| ≥ δ ∑_{u∉T} f̂(u)² / max_{u∉T} f̂(u)²`). -/
theorem tail_rank (f : Cube d → ℝ) (X Y T : Finset (Cube d)) {δ m : ℝ}
    (hfloor : ∀ z, δ * 2 ^ d ≤ ((X.filter fun x => x + z ∈ Y).card : ℝ))
    (hm : ∀ u, u ∉ T → walsh f u ^ 2 ≤ m) (hm0 : 0 ≤ m) :
    δ * ∑ u ∈ univ.filter (· ∉ T), walsh f u ^ 2 ≤ m * ((tbl f X Y).rank + T.card) := by
  have hN : (0 : ℝ) < 2 ^ d := by positivity
  set c : Cube d → ℝ := fun v => walsh f v / 2 ^ d
  set g : Cube d → ℝ := fun z => f z + ∑ v ∈ T, (-c v) * chi v z with hg
  -- the transform of `g` is that of `f` with the frequencies of `T` removed
  have hw : ∀ u, walsh g u = if u ∈ T then 0 else walsh f u := by
    intro u
    have : walsh g u = walsh f u + ∑ v ∈ T, (-c v) * walsh (chi v) u := by
      simp only [walsh, hg, add_mul, Finset.sum_add_distrib, Finset.sum_mul, Finset.mul_sum]
      congr 1
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl (fun v _ => Finset.sum_congr rfl (fun x _ => by ring))
    rw [this]
    simp_rw [walsh_chi]
    by_cases hu : u ∈ T
    · simp only [hu, ite_true, mul_ite, mul_zero, Finset.sum_ite_eq, c]
      field_simp; ring
    · simp only [hu, ite_false]
      have : ∑ v ∈ T, (-c v) * (if u = v then (2 : ℝ) ^ d else 0) = 0 := by
        refine Finset.sum_eq_zero (fun v hv => ?_)
        have : u ≠ v := fun h => hu (h ▸ hv)
        simp [this]
      rw [this, add_zero]
  have hmg : ∀ u, walsh g u ^ 2 ≤ m := by
    intro u; rw [hw u]; split_ifs with hu
    · simpa using hm0
    · exact hm u hu
  -- Frobenius norm from below
  have hfrob : δ * ∑ u ∈ univ.filter (· ∉ T), walsh f u ^ 2 ≤
      ∑ i, ∑ j, (tbl g X Y) i j ^ 2 := by
    have e1 : ∑ i, ∑ j, (tbl g X Y) i j ^ 2 = ∑ x ∈ X, ∑ y ∈ Y, g (x + y) ^ 2 := by
      rw [← Finset.sum_coe_sort X]
      refine Finset.sum_congr rfl (fun x _ => ?_)
      rw [← Finset.sum_coe_sort Y]
      rfl
    have e2 : ∑ u ∈ univ.filter (· ∉ T), walsh f u ^ 2 = ∑ u, walsh g u ^ 2 := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl (fun u _ => ?_)
      rw [hw u]; split_ifs <;> simp_all
    rw [e1, sum_table_eq (fun z => g z ^ 2), e2, parseval_walsh, ← mul_assoc, Finset.mul_sum]
    refine Finset.sum_le_sum (fun z _ => ?_)
    have := mul_le_mul_of_nonneg_left (hfloor z) (sq_nonneg (g z))
    nlinarith [this]
  -- Gram form from above
  have hgram : ∀ a : X → ℝ, a ⬝ᵥ (tbl g X Y * (tbl g X Y)ᴴ) *ᵥ a ≤ m * (a ⬝ᵥ a) := by
    intro a
    set A : Cube d → ℝ := fun x => if hx : x ∈ X then a ⟨x, hx⟩ else 0 with hA
    have hsumA : ∀ y : Cube d, ∑ x : X, a x * g (x.1 + y) = ∑ x, A x * g (x + y) := by
      intro y
      rw [← Finset.sum_subset (Finset.subset_univ X) (fun x _ hx => by simp [hA, hx])]
      rw [← Finset.sum_coe_sort X]
      refine Finset.sum_congr rfl (fun x _ => ?_)
      simp [hA, x.2]
    have hnormA : ∑ x, A x ^ 2 = a ⬝ᵥ a := by
      rw [← Finset.sum_subset (Finset.subset_univ X) (fun x _ hx => by simp [hA, hx])]
      rw [← Finset.sum_coe_sort X]
      simp only [dotProduct, sq]
      refine Finset.sum_congr rfl (fun x _ => ?_)
      simp [hA, x.2]
    have h1 : a ⬝ᵥ (tbl g X Y * (tbl g X Y)ᴴ) *ᵥ a = ∑ y : Y, (∑ x : X, a x * g (x.1 + y.1)) ^ 2 := by
      rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec]
      simp only [dotProduct, Matrix.mulVec, Matrix.vecMul, tbl, Matrix.conjTranspose_apply,
        Matrix.of_apply, star_trivial, sq]
      refine Finset.sum_congr rfl (fun v _ => ?_)
      congr 1
      exact Finset.sum_congr rfl (fun _ _ => mul_comm _ _)
    rw [h1, ← hnormA]
    calc ∑ y : Y, (∑ x : X, a x * g (x.1 + y.1)) ^ 2
        = ∑ y ∈ Y, (∑ x, A x * g (x + y)) ^ 2 := by
          rw [← Finset.sum_coe_sort Y]
          exact Finset.sum_congr rfl (fun y _ => by rw [hsumA])
      _ ≤ ∑ y, (∑ x, A x * g (x + y)) ^ 2 :=
          Finset.sum_le_univ_sum_of_nonneg (fun _ => sq_nonneg _)
      _ ≤ m * ∑ x, A x ^ 2 := conv_energy_le A g hmg
  have hrg := rank_ge_frobenius (tbl g X Y) hgram
  -- rank of the table of `g`
  have hsplit : tbl g X Y = tbl f X Y +
      (Matrix.of fun (x : X) (v : T) => chi v.1 x.1) *
        (Matrix.of fun (v : T) (y : Y) => (-c v.1) * chi v.1 y.1) := by
    ext x y
    simp only [tbl, hg, Matrix.add_apply, Matrix.of_apply, Matrix.mul_apply]
    congr 1
    rw [← Finset.sum_coe_sort T]
    refine Finset.sum_congr rfl (fun v _ => ?_)
    rw [chi_add_right]; ring
  have hrank : ((tbl g X Y).rank : ℝ) ≤ (tbl f X Y).rank + T.card := by
    have h1 := rank_add_le' (tbl f X Y) ((Matrix.of fun (x : X) (v : T) => chi v.1 x.1) *
        (Matrix.of fun (v : T) (y : Y) => (-c v.1) * chi v.1 y.1))
    have h2 := Matrix.rank_mul_le_left (Matrix.of fun (x : X) (v : T) => chi v.1 x.1)
        (Matrix.of fun (v : T) (y : Y) => (-c v.1) * chi v.1 y.1)
    have h3 := Matrix.rank_le_card_width (Matrix.of fun (x : X) (v : T) => chi v.1 x.1)
    rw [Fintype.card_coe] at h3
    rw [← hsplit] at h1
    exact_mod_cast (h1.trans (Nat.add_le_add_left (h2.trans h3) _))
  calc δ * ∑ u ∈ univ.filter (· ∉ T), walsh f u ^ 2 ≤ ∑ i, ∑ j, (tbl g X Y) i j ^ 2 := hfrob
    _ ≤ m * (tbl g X Y).rank := hrg
    _ ≤ m * ((tbl f X Y).rank + T.card) := mul_le_mul_of_nonneg_left hrank hm0

/-! ## Theorem 9: from the tail inequality to the entropy bound -/

/-- **Tail decay.** If `δ T(t) ≤ (r + t) p_t` for the tails `T(t) = ∑_{t ≤ s < n} p_s` of a
sequence with total at most one (Lemma 24 for the top `t` frequencies of a sorted
spectrum), then `T(t) ≤ (r/(r+t))^δ`. -/
theorem tail_decay (p : ℕ → ℝ) (n : ℕ) {r δ : ℝ} (hr : 1 ≤ r) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hsum : ∑ t ∈ range n, p t ≤ 1)
    (htail : ∀ t, t < n → δ * ∑ s ∈ Ico t n, p s ≤ (r + t) * p t) :
    ∀ t : ℕ, ∑ s ∈ Ico t n, p s ≤ (r / (r + t)) ^ δ := by
  intro t
  induction t with
  | zero =>
    simp only [CharP.cast_eq_zero, add_zero, div_self (by linarith : r ≠ 0), Real.one_rpow]
    rwa [Finset.range_eq_Ico] at hsum
  | succ t ih =>
    have hrt : 0 < r + t := by positivity
    have hB : 0 ≤ (r / (r + t)) ^ δ := Real.rpow_nonneg (by positivity) _
    by_cases htn : t < n
    · have hsplit : ∑ s ∈ Ico t n, p s = p t + ∑ s ∈ Ico (t + 1) n, p s :=
        Finset.sum_eq_sum_Ico_succ_bot htn p
      set S := ∑ s ∈ Ico (t + 1) n, p s
      set x := δ / (r + t)
      have hx0 : 0 ≤ x := by positivity
      have hx1 : x ≤ 1 := by
        rw [div_le_one hrt]; have : (0 : ℝ) ≤ t := Nat.cast_nonneg t; linarith
      -- `S ≤ (S + p t)(1 - x)`
      have h1 : S ≤ (p t + S) * (1 - x) := by
        have h := htail t htn
        rw [hsplit] at h
        have : δ * (p t + S) / (r + t) ≤ p t := by rw [div_le_iff₀ hrt]; linarith
        have e : (p t + S) * (1 - x) = p t + S - δ * (p t + S) / (r + t) := by
          simp only [x]; field_simp
        rw [e]; linarith
      have h2 : (p t + S) * (1 - x) ≤ (r / (r + t)) ^ δ * Real.exp (-x) := by
        rw [← hsplit]
        calc (∑ s ∈ Ico t n, p s) * (1 - x) ≤ (r / (r + t)) ^ δ * (1 - x) :=
              mul_le_mul_of_nonneg_right ih (by linarith)
          _ ≤ (r / (r + t)) ^ δ * Real.exp (-x) := by
              apply mul_le_mul_of_nonneg_left _ hB
              have := Real.add_one_le_exp (-x); linarith
      have h3 : (r / (r + t)) ^ δ * Real.exp (-x) ≤ (r / (r + ((t + 1 : ℕ) : ℝ))) ^ δ := by
        have hr0 : 0 < r := by linarith
        have hrt1 : 0 < r + ((t + 1 : ℕ) : ℝ) := by positivity
        rw [Real.rpow_def_of_pos (div_pos hr0 hrt), Real.rpow_def_of_pos (div_pos hr0 hrt1),
          ← Real.exp_add, Real.exp_le_exp, Real.log_div (by linarith) (by linarith),
          Real.log_div (by linarith) (by linarith)]
        have hlog : Real.log (r + ((t + 1 : ℕ) : ℝ)) - Real.log (r + t) ≤ 1 / (r + t) := by
          rw [← Real.log_div (by linarith) (by linarith)]
          have := Real.log_le_sub_one_of_pos (div_pos hrt1 hrt)
          have e : (r + ((t + 1 : ℕ) : ℝ)) / (r + t) - 1 = 1 / (r + t) := by
            push_cast; field_simp; ring
          linarith
        have : δ * (Real.log (r + ((t + 1 : ℕ) : ℝ)) - Real.log (r + t)) ≤ x := by
          have := mul_le_mul_of_nonneg_left hlog hδ0.le
          simpa [x, div_eq_mul_inv] using this
        nlinarith
      linarith
    · rw [Finset.Ico_eq_empty_of_le (by omega), Finset.sum_empty]
      exact Real.rpow_nonneg (by positivity) _

/-- **Gibbs' inequality** in bits. -/
theorem gibbs {ι : Type*} (I : Finset ι) (p q : ι → ℝ) (hp : ∀ i ∈ I, 0 ≤ p i)
    (hq : ∀ i ∈ I, 0 < q i) (hp1 : ∑ i ∈ I, p i = 1) (hq1 : ∑ i ∈ I, q i ≤ 1) :
    ∑ i ∈ I, p i * logb 2 (1 / p i) ≤ ∑ i ∈ I, p i * logb 2 (1 / q i) := by
  have hl : (0 : ℝ) < Real.log 2 := Real.log_pos one_lt_two
  have key : ∀ i ∈ I, p i * Real.log (1 / p i) ≤ p i * Real.log (1 / q i) + (q i - p i) := by
    intro i hi
    rcases (hp i hi).eq_or_lt with h0 | hpos
    · rw [← h0]; simp; linarith [hq i hi]
    · have hqi := hq i hi
      have := Real.log_le_sub_one_of_pos (div_pos hqi hpos)
      rw [Real.log_div hqi.ne' hpos.ne'] at this
      rw [one_div, one_div, Real.log_inv, Real.log_inv]
      have h2 := mul_le_mul_of_nonneg_left this hpos.le
      have e : p i * (q i / p i - 1) = q i - p i := by field_simp
      rw [e] at h2
      linarith
  have hs := Finset.sum_le_sum key
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, hp1] at hs
  simp only [Real.logb, ← mul_div_assoc, ← Finset.sum_div]
  apply div_le_div_of_nonneg_right _ hl.le
  linarith

/-- The shell index: `0` on the first `r` positions, `j` on `[r 2^{j-1}, r 2^j)`. -/
def shell (r t : ℕ) : ℕ := if t < r then 0 else Nat.log 2 (t / r) + 1

lemma shell_iff {r n t : ℕ} (hr : 1 ≤ r) (ht : t < n) (i : ℕ) :
    (i < n ∧ r * 2 ^ i ≤ t) ↔ i < shell r t := by
  unfold shell
  split_ifs with h
  · constructor
    · rintro ⟨_, h2⟩
      have : r ≤ r * 2 ^ i := Nat.le_mul_of_pos_right r (Nat.two_pow_pos i)
      omega
    · intro h; omega
  · have hq : t / r ≠ 0 := by
      have : 1 ≤ t / r := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
      omega
    have e : r * 2 ^ i ≤ t ↔ i < Nat.log 2 (t / r) + 1 := by
      rw [Nat.lt_succ_iff, Nat.le_log_iff_pow_le (by norm_num) hq, Nat.le_div_iff_mul_le (by omega),
        mul_comm]
    rw [← e]
    constructor
    · exact fun h => h.2
    · intro h2
      refine ⟨?_, h2⟩
      have : 2 ^ i ≤ t := le_trans (Nat.le_mul_of_pos_left _ (by omega)) h2
      have := Nat.lt_two_pow_self (n := i)
      omega

lemma shell_count {r n t : ℕ} (hr : 1 ≤ r) (ht : t < n) :
    ((range n).filter fun i => r * 2 ^ i ≤ t).card = shell r t ∧
    ((Ico 1 n).filter fun i => r * 2 ^ i ≤ t).card = shell r t - 1 := by
  constructor
  · have : (range n).filter (fun i => r * 2 ^ i ≤ t) = range (shell r t) := by
      ext i; simp only [Finset.mem_filter, Finset.mem_range]; exact shell_iff hr ht i
    rw [this, Finset.card_range]
  · have : (Ico 1 n).filter (fun i => r * 2 ^ i ≤ t) = Ico 1 (shell r t) := by
      ext i; simp only [Finset.mem_filter, Finset.mem_Ico]
      have := shell_iff hr ht i
      constructor
      · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨h1, this.mp ⟨h2, h3⟩⟩
      · rintro ⟨h1, h2⟩; have := this.mpr h2; exact ⟨⟨h1, this.1⟩, this.2⟩
    rw [this, Nat.card_Ico]

lemma shell_fiber_card {r n : ℕ} (hr : 1 ≤ r) (J : ℕ) :
    ((range n).filter fun t => shell r t = J).card ≤ r * 2 ^ (J - 1) := by
  rcases J with _ | K
  · have : (range n).filter (fun t => shell r t = 0) ⊆ range r := by
      intro t ht
      rw [Finset.mem_filter] at ht
      obtain ⟨_, ht⟩ := ht
      unfold shell at ht
      rw [Finset.mem_range]
      by_contra h
      simp [h] at ht
    simpa using Finset.card_le_card this
  · have : (range n).filter (fun t => shell r t = K + 1) ⊆ Ico (r * 2 ^ K) (r * 2 ^ (K + 1)) := by
      intro t ht
      rw [Finset.mem_filter] at ht
      obtain ⟨_, ht⟩ := ht
      unfold shell at ht
      have h : ¬ t < r := by intro h; simp [h] at ht
      simp only [h, ↓reduceIte] at ht
      have hlog : Nat.log 2 (t / r) = K := by omega
      have hq : t / r ≠ 0 := by
        have : 1 ≤ t / r := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
        omega
      have h1 := Nat.pow_log_le_self 2 hq
      have h2 := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) (t / r)
      rw [hlog] at h1 h2
      rw [Finset.mem_Ico]
      constructor
      · rw [mul_comm]; exact (Nat.le_div_iff_mul_le (by omega)).mp h1
      · rw [mul_comm]; exact (Nat.div_lt_iff_lt_mul (by omega)).mp h2
    have h := Finset.card_le_card this
    rw [Nat.card_Ico] at h
    have e2 : r * 2 ^ (K + 1) = r * 2 ^ K + r * 2 ^ K := by ring
    have e : r * 2 ^ (K + 1) - r * 2 ^ K = r * 2 ^ K := by omega
    simpa [e] using h

/-- **The shell argument (Theorem 9).** If a probability vector `p_0, …, p_{n-1}` has tails
`T(t) ≤ (r/(r+t))^δ`, then `H(p) ≤ log₂ r + μ - 1 + log₂(e(μ+1))` with `μ = 1/(1 - 2^{-δ})`. -/
theorem entropy_of_tails (p : ℕ → ℝ) (n r : ℕ) (hr : 1 ≤ r) {δ : ℝ} (hδ0 : 0 < δ)
    (hp : ∀ t, 0 ≤ p t) (hsum : ∑ t ∈ range n, p t = 1)
    (htail : ∀ t : ℕ, ∑ s ∈ Ico t n, p s ≤ ((r : ℝ) / (r + t)) ^ δ) :
    ∑ t ∈ range n, p t * logb 2 (1 / p t) ≤
      logb 2 r + (1 / (1 - (2 : ℝ) ^ (-δ)) - 1) + logb 2 (exp 1 * (1 / (1 - (2 : ℝ) ^ (-δ)) + 1)) := by
  set ρ : ℝ := (2 : ℝ) ^ (-δ) with hρ
  have hρ0 : 0 < ρ := Real.rpow_pos_of_pos two_pos _
  have hρ1 : ρ < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith)
  set μ : ℝ := 1 / (1 - ρ) with hμ
  have hμ1 : 1 < μ := by rw [hμ, lt_div_iff₀ (by linarith)]; linarith
  have hμ0 : 0 < μ := by linarith
  have hn : 1 ≤ n := by
    rcases Nat.eq_zero_or_pos n with h | h
    · subst h; simp at hsum
    · exact h
  have hl2 : (0 : ℝ) < Real.log 2 := Real.log_pos one_lt_two
  have hrR : (1 : ℝ) ≤ r := by exact_mod_cast hr
  -- the reference distribution
  set g : ℕ → ℝ := fun j => (1 / (μ + 1)) * (μ / (μ + 1)) ^ j with hg
  set q : ℕ → ℝ := fun t => g (shell r t) / ((r : ℝ) * 2 ^ (shell r t - 1)) with hq
  have hg0 : ∀ j, 0 < g j := fun j => by positivity
  have hq0 : ∀ t ∈ range n, 0 < q t := fun t _ => by
    have := hg0 (shell r t); positivity
  have hgsum : ∀ M, ∑ j ∈ range M, g j ≤ 1 := by
    intro M
    have hz : μ / (μ + 1) ≠ 1 := by
      intro h; rw [div_eq_one_iff_eq (by linarith)] at h; linarith
    rw [hg, ← Finset.mul_sum, geom_sum_eq hz]
    have hz0 : 0 ≤ (μ / (μ + 1)) ^ M := by positivity
    have e : 1 / (μ + 1) * (((μ / (μ + 1)) ^ M - 1) / (μ / (μ + 1) - 1)) =
        1 - (μ / (μ + 1)) ^ M := by
      field_simp
      ring
    rw [e]; linarith
  have hqsum : ∑ t ∈ range n, q t ≤ 1 := by
    have hmaps : ∀ t ∈ range n, shell r t ∈ range (n + 1) := by
      intro t ht
      simp only [Finset.mem_range] at ht ⊢
      have := (shell_count hr ht).1
      have := Finset.card_le_card (Finset.filter_subset (fun i => r * 2 ^ i ≤ t) (range n))
      simp only [Finset.card_range] at this
      omega
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    refine le_trans (Finset.sum_le_sum (fun J _ => ?_)) (hgsum (n + 1))
    rw [Finset.sum_congr rfl (fun t ht => by
      show g (shell r t) / ((r : ℝ) * 2 ^ (shell r t - 1)) = _
      rw [(Finset.mem_filter.mp ht).2] : ∀ t ∈ (range n).filter (fun t => shell r t = J),
        q t = g J / ((r : ℝ) * 2 ^ (J - 1)))]
    rw [Finset.sum_const, nsmul_eq_mul]
    have hc : (((range n).filter fun t => shell r t = J).card : ℝ) ≤ (r : ℝ) * 2 ^ (J - 1) := by
      exact_mod_cast shell_fiber_card (n := n) hr J
    have hpos : (0 : ℝ) < (r : ℝ) * 2 ^ (J - 1) := by positivity
    rw [mul_div_assoc', div_le_iff₀ hpos]
    have := hg0 J
    nlinarith
  have hG := gibbs (range n) p q (fun t _ => hp t) hq0 hsum hqsum
  -- the cost of each position
  set lam : ℝ := logb 2 ((μ + 1) / μ) with hlam
  have hcost : ∀ t, logb 2 (1 / q t) =
      logb 2 r + (shell r t - 1 : ℕ) + logb 2 (μ + 1) + shell r t * lam := by
    intro t
    have e : 1 / q t = (r : ℝ) * (2 : ℝ) ^ (shell r t - 1) * (μ + 1) * ((μ + 1) / μ) ^ shell r t := by
      simp only [hq, hg]
      have h1 : μ / (μ + 1) * ((μ + 1) / μ) = 1 := by field_simp
      field_simp
      rw [← mul_pow, h1, one_pow]
    rw [e, Real.logb_mul (by positivity) (by positivity), Real.logb_mul (by positivity) (by positivity),
      Real.logb_mul (by positivity) (by positivity), Real.logb_pow, Real.logb_pow,
      Real.logb_self_eq_one one_lt_two, hlam]
    ring
  -- the two tail sums
  have hgeom : ∀ i : ℕ, ∑ s ∈ Ico (r * 2 ^ i) n, p s ≤ ρ ^ i := by
    intro i
    refine (htail _).trans ?_
    have e1 : ((r : ℝ) / (r + ((r * 2 ^ i : ℕ) : ℝ))) ≤ (1 / 2) ^ i := by
      push_cast
      rw [div_le_iff₀ (by positivity)]
      have : (1 / 2 : ℝ) ^ i * 2 ^ i = 1 := by rw [← mul_pow]; norm_num
      nlinarith [pow_pos (two_pos : (0 : ℝ) < 2) i, pow_pos (by norm_num : (0 : ℝ) < 1 / 2) i]
    calc ((r : ℝ) / (r + ((r * 2 ^ i : ℕ) : ℝ))) ^ δ ≤ ((1 / 2 : ℝ) ^ i) ^ δ :=
          Real.rpow_le_rpow (by positivity) e1 hδ0.le
      _ = ((1 / 2 : ℝ) ^ δ) ^ i := by
          rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
            ← Real.rpow_mul (by norm_num)]
          congr 1; ring
      _ = ρ ^ i := by
          rw [hρ, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), one_div,
            Real.inv_rpow (by norm_num : (0 : ℝ) ≤ 2)]
  have hρsum : ∑ i ∈ range n, ρ ^ i ≤ μ := by
    rw [geom_sum_eq hρ1.ne, hμ]
    have e : (ρ ^ n - 1) / (ρ - 1) = (1 - ρ ^ n) / (1 - ρ) := by
      rw [show ρ ^ n - 1 = -(1 - ρ ^ n) by ring, show ρ - 1 = -(1 - ρ) by ring, neg_div_neg_eq]
    rw [e]
    apply div_le_div_of_nonneg_right _ (by linarith)
    linarith [pow_pos hρ0 n]
  have hcount : ∀ (I : Finset ℕ), ∑ t ∈ range n, p t * ((I.filter fun i => r * 2 ^ i ≤ t).card : ℝ) =
      ∑ i ∈ I, ∑ s ∈ Ico (r * 2 ^ i) n, p s := by
    intro I
    simp only [Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero,
      Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    have e : (range n).filter (fun t => r * 2 ^ i ≤ t) = Ico (r * 2 ^ i) n := by
      ext t; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]; omega
    simp only [mul_ite, mul_one, mul_zero]
    rw [← Finset.sum_filter, e]
  have hA : ∑ t ∈ range n, p t * (shell r t : ℝ) ≤ μ := by
    have := hcount (range n)
    rw [Finset.sum_congr rfl (fun t ht => by
      rw [(shell_count hr (Finset.mem_range.mp ht)).1])] at this
    rw [this]
    exact (Finset.sum_le_sum (fun i _ => hgeom i)).trans hρsum
  have hB : ∑ t ∈ range n, p t * ((shell r t - 1 : ℕ) : ℝ) ≤ μ - 1 := by
    have := hcount (Ico 1 n)
    rw [Finset.sum_congr rfl (fun t ht => by
      rw [(shell_count hr (Finset.mem_range.mp ht)).2])] at this
    rw [this]
    refine (Finset.sum_le_sum (fun i _ => hgeom i)).trans ?_
    have hsplit := Finset.sum_range_succ_comm (fun i => ρ ^ i) 0
    have : ∑ i ∈ range n, ρ ^ i = 1 + ∑ i ∈ Ico 1 n, ρ ^ i := by
      rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (by omega), pow_zero]
    linarith
  -- assembly
  have hlam0 : 0 ≤ lam := Real.logb_nonneg one_lt_two (by rw [le_div_iff₀ hμ0]; linarith)
  have hlamμ : lam * μ ≤ logb 2 (exp 1) := by
    rw [hlam, Real.logb, Real.logb, Real.log_exp, div_mul_eq_mul_div, div_le_div_iff_of_pos_right hl2]
    have := Real.log_le_sub_one_of_pos (div_pos (by linarith : (0 : ℝ) < μ + 1) hμ0)
    have e : (μ + 1) / μ - 1 = 1 / μ := by field_simp; ring
    rw [e] at this
    have := mul_le_mul_of_nonneg_right this hμ0.le
    rwa [one_div_mul_cancel hμ0.ne'] at this
  have hsum_cost : ∑ t ∈ range n, p t * logb 2 (1 / q t) =
      (logb 2 r + logb 2 (μ + 1)) + ∑ t ∈ range n, p t * ((shell r t - 1 : ℕ) : ℝ) +
        lam * ∑ t ∈ range n, p t * (shell r t : ℝ) := by
    simp_rw [hcost]
    have : ∀ t, p t * (logb 2 r + ((shell r t - 1 : ℕ) : ℝ) + logb 2 (μ + 1) + shell r t * lam) =
        p t * (logb 2 r + logb 2 (μ + 1)) + p t * ((shell r t - 1 : ℕ) : ℝ) +
          lam * (p t * shell r t) := fun t => by ring
    simp_rw [this, Finset.sum_add_distrib, ← Finset.sum_mul, hsum, ← Finset.mul_sum]
    ring
  rw [Real.logb_mul (by positivity) (by positivity)]
  have := mul_le_mul_of_nonneg_left hA hlam0
  linarith

/-- **The constant of Theorem 9.** For `0 < δ ≤ 1`, `μ - 1 + log₂(e(μ+1)) ≤ 3/δ + 2`. -/
theorem ent_const {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    (1 / (1 - (2 : ℝ) ^ (-δ)) - 1) + logb 2 (exp 1 * (1 / (1 - (2 : ℝ) ^ (-δ)) + 1)) ≤
      3 / δ + 2 := by
  have hl2 : 0.6931471803 < Real.log 2 := Real.log_two_gt_d9
  have hl2p : 0 < Real.log 2 := by linarith
  set c : ℝ := 1 / Real.log 2 with hc
  have hc0 : 0 < c := by positivity
  have hc1 : c ≤ 1.4428 := by rw [hc, div_le_iff₀ hl2p]; linarith
  set y : ℝ := 1 / δ with hy
  have hy1 : 1 ≤ y := by rw [hy, le_div_iff₀ hδ0]; linarith
  set a : ℝ := δ * Real.log 2 with ha
  have ha0 : 0 < a := by positivity
  have hρ : (2 : ℝ) ^ (-δ) = (Real.exp a)⁻¹ := by
    rw [Real.rpow_def_of_pos two_pos, ← Real.exp_neg, ha]; ring_nf
  have hE : 1 + a ≤ Real.exp a := by linarith [Real.add_one_le_exp a]
  have hμ1 : 1 / (1 - (2 : ℝ) ^ (-δ)) - 1 ≤ c * y := by
    rw [hρ]
    have hE1 : 0 < Real.exp a - 1 := by linarith
    have e : 1 / (1 - (Real.exp a)⁻¹) - 1 = 1 / (Real.exp a - 1) := by
      have : Real.exp a ≠ 0 := (Real.exp_pos a).ne'
      have h2 : 1 - (Real.exp a)⁻¹ ≠ 0 := by
        rw [sub_ne_zero]; intro h
        have := congrArg (· * Real.exp a) h
        simp [this] at this
        field_simp at h; linarith
      field_simp
      ring
    rw [e]
    have : c * y = 1 / a := by rw [hc, hy, ha]; field_simp
    rw [this]
    exact one_div_le_one_div_of_le ha0 (by linarith)
  set μ : ℝ := 1 / (1 - (2 : ℝ) ^ (-δ))
  have hρ1 : (2 : ℝ) ^ (-δ) < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith)
  have hρ0 : 0 < (2 : ℝ) ^ (-δ) := Real.rpow_pos_of_pos two_pos _
  have hμ0 : 0 < μ := by positivity
  have hlogb_le : ∀ z : ℝ, 0 < z → logb 2 z ≤ 0.5308 * z := by
    intro z hz
    have := mul_logb_inv_le (β := 1 / z) (by positivity)
    rw [one_div_one_div] at this
    have h := mul_le_mul_of_nonneg_left this hz.le
    rw [← mul_assoc, mul_one_div_cancel hz.ne', one_mul] at h
    linarith
  rw [Real.logb_mul (by positivity) (by positivity)]
  have he : logb 2 (exp 1) = c := by rw [Real.logb, Real.log_exp, hc]
  rw [he]
  have h1 : logb 2 (μ + 1) ≤ logb 2 (2 + c * y) :=
    Real.logb_le_logb_of_le one_lt_two (by positivity) (by linarith)
  have h2 := hlogb_le (2 + c * y) (by positivity)
  have h3 : c * y ≤ 1.4428 * y := mul_le_mul_of_nonneg_right hc1 (by linarith)
  have h4 : 3 / δ = 3 * y := by rw [hy]; ring
  rw [h4]
  nlinarith

/-- **Corollary 5 (power bound).** From `α L ≤ log₂ r + E` with `r ≥ 1`:
`2^L ≤ 2^{E/α} r^{1/α}`. -/
theorem ent_power {α L r E : ℝ} (hα : 0 < α) (hr : 1 ≤ r) (h : α * L ≤ logb 2 r + E) :
    (2 : ℝ) ^ L ≤ (2 : ℝ) ^ (E / α) * r ^ (1 / α) := by
  have hL : L ≤ (logb 2 r + E) / α := by rw [le_div_iff₀ hα]; linarith
  have hr0 : 0 < r := by linarith
  calc (2 : ℝ) ^ L ≤ (2 : ℝ) ^ ((logb 2 r + E) / α) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) hL
    _ = (2 : ℝ) ^ (E / α) * r ^ (1 / α) := by
        rw [add_div, Real.rpow_add two_pos, mul_comm]
        congr 1
        rw [div_eq_mul_one_div (logb 2 r), Real.rpow_mul (by norm_num), Real.rpow_logb two_pos
          (by norm_num) hr0]

/-- **Corollary 5 (communication).** If `n ≤ (log₂ r + E)/α` with `log₂ r ≤ y`, `1 ≤ y` and
`E ≥ 0`, then `n + 1 ≤ ((E + 1)/α + 1) y`. -/
theorem ent_comm {α n lr y E : ℝ} (hα : 0 < α) (hn : n ≤ (lr + E) / α) (hlr : lr ≤ y)
    (hy : 1 ≤ y) (hE : 0 ≤ E) : n + 1 ≤ ((E + 1) / α + 1) * y := by
  have h1 : (lr + E) / α ≤ (E + 1) / α * y := by
    rw [div_mul_eq_mul_div, div_le_div_iff_of_pos_right hα]; nlinarith
  nlinarith

/-- **Theorem 9 from the tail inequality.** If a probability vector `p_0, …, p_{n-1}` satisfies
`δ T(t) ≤ (r + t) p_t` for its tails (Lemma 24 applied to the top `t` frequencies of the sorted
spectrum), then `H(p) ≤ log₂ r + μ - 1 + log₂(e(μ+1)) ≤ log₂ r + 3/δ + 2`. -/
theorem entropy_of_tail_ineq (p : ℕ → ℝ) (n r : ℕ) (hr : 1 ≤ r) {δ : ℝ} (hδ0 : 0 < δ)
    (hδ1 : δ ≤ 1) (hp : ∀ t, 0 ≤ p t) (hsum : ∑ t ∈ range n, p t = 1)
    (htail : ∀ t, t < n → δ * ∑ s ∈ Ico t n, p s ≤ (r + t) * p t) :
    ∑ t ∈ range n, p t * logb 2 (1 / p t) ≤
      logb 2 r + (1 / (1 - (2 : ℝ) ^ (-δ)) - 1) + logb 2 (exp 1 * (1 / (1 - (2 : ℝ) ^ (-δ)) + 1))
    ∧ ∑ t ∈ range n, p t * logb 2 (1 / p t) ≤ logb 2 r + 3 / δ + 2 := by
  have hdec := tail_decay p n (r := (r : ℝ)) (by exact_mod_cast hr) hδ0 hδ1 hsum.le htail
  have h := entropy_of_tails p n r hr hδ0 hp hsum hdec
  exact ⟨h, by linarith [ent_const hδ0 hδ1]⟩

end AffineCoverRank
