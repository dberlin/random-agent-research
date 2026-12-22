import Strong
import ListBound

/-!
# Finite cores of the spectral-entropy bound (Theorem 8 of the paper)

* `rank_ge_frobenius`, `orthonormal_restrict_rank`: a real matrix whose Gram form is bounded by
  `c` has squared Frobenius norm at most `c · rank`; restricting an orthonormal family of rows to a
  set of columns gives a matrix of rank at least its squared Frobenius norm (the rank step of
  Lemma 22).
* `heavy_energy`, `heavy_markov`, `heavy_card`, `heavy_mass`: the counting core of Lemma 23
  (from the energy bound to `∑ q_h/q ≤ 2r/β'`; Markov's inequality `q_h({q < θ}) ≤ θ R`; the count
  `|{q ≥ θ}| ≤ 1/θ`; the mass of the heavy list).
* `light_le_five_kl`: the light fraction of a distribution is at most five times its divergence
  from uniform in bits (Lemma 13 restated).
* `bad_fiber_mass`: Markov's inequality for the divergences of the column fibers.
* `bad_sums`: the owner count, the fraction of bad sums is at most `4β/(3Tδ)`.
* `slice_arith`, `entropy_assembly`: the slice bound and the assembly of the general form (9.6).
* `mul_logb_inv_le`: `β log₂(1/β) ≤ 0.5308`.
* `entropy_main_form`, `entropy_theta_form`, `entropy_theta_const`, `entropy_eighth`: the final
  forms of Theorem 8, from the general form.
* `logb_le_three_quarters`, `logb_le_lin`, `entropy_rank_cor`, `entropy_power`, `entropy_half`,
  `entropy_comm_arith`: the arithmetic of Corollary 4.
-/

namespace AffineCoverRank

open Finset Real Matrix

/-! ## Lemma 22: rank and Frobenius norm -/

/-- If `xᵀ (M Mᵀ) x ≤ c xᵀx` for all `x`, then `∑ M_ij² ≤ c · rank M`. -/
theorem rank_ge_frobenius {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m]
    (M : Matrix m n ℝ) {c : ℝ}
    (hle : ∀ x : m → ℝ, x ⬝ᵥ (M * Mᴴ) *ᵥ x ≤ c * (x ⬝ᵥ x)) :
    ∑ i, ∑ j, M i j ^ 2 ≤ c * M.rank := by
  set G : Matrix m m ℝ := M * Mᴴ
  have hG : G.IsHermitian := Matrix.isHermitian_mul_conjTranspose_self M
  have hrank : G.rank = M.rank := Matrix.rank_self_mul_conjTranspose M
  have htrace : G.trace = ∑ i, ∑ j, M i j ^ 2 := by
    simp only [G, Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
      star_trivial, sq]
  have heig : ∀ i, hG.eigenvalues i ≤ c := by
    intro i
    set e : m → ℝ := (hG.eigenvectorBasis i).ofLp
    have hev : G *ᵥ e = hG.eigenvalues i • e := hG.mulVec_eigenvectorBasis i
    have hne : e ≠ 0 := by
      intro h0
      have := (hG.eigenvectorBasis.orthonormal).ne_zero i
      apply this
      ext j
      simpa [e] using congrFun h0 j
    have hpos : 0 < e ⬝ᵥ e := by
      obtain ⟨j, hj⟩ := Function.ne_iff.mp hne
      have : 0 < ∑ k, e k * e k :=
        Finset.sum_pos' (fun k _ => mul_self_nonneg _) ⟨j, Finset.mem_univ _, by
          simpa using mul_self_pos.mpr hj⟩
      simpa [dotProduct] using this
    have h := hle e
    rw [hev, dotProduct_smul, smul_eq_mul] at h
    exact le_of_mul_le_mul_right h hpos
  have hsum : G.trace = ∑ i, hG.eigenvalues i := by
    rw [hG.trace_eq_sum_eigenvalues]; simp
  rw [← htrace, hsum, ← hrank, hG.rank_eq_card_non_zero_eigs, Fintype.card_subtype]
  calc ∑ i, hG.eigenvalues i
      ≤ ∑ i, (if hG.eigenvalues i ≠ 0 then c else 0) := by
        refine Finset.sum_le_sum (fun i _ => ?_)
        split_ifs with h
        · exact heig i
        · push Not at h; rw [h]
    _ = c * ((Finset.univ.filter fun i => hG.eigenvalues i ≠ 0).card : ℝ) := by
        rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
          mul_comm]

/-- **The rank step of Lemma 22.** For an orthonormal family of rows `φ_c` on a finite set `Ω`
and a set `T ⊆ Ω` of columns, the restricted matrix has rank at least `∑_c ∑_{y ∈ T} φ_c(y)²`. -/
theorem orthonormal_restrict_rank {ι Ω : Type*} [Fintype ι] [Fintype Ω] [DecidableEq ι]
    (φ : ι → Ω → ℝ) (hφ : ∀ c c', ∑ z, φ c z * φ c' z = if c = c' then 1 else 0)
    (T : Finset Ω) :
    ∑ c, ∑ y ∈ T, φ c y ^ 2 ≤ (Matrix.of fun (c : ι) (y : T) => φ c y.1).rank := by
  set M : Matrix ι T ℝ := Matrix.of fun c y => φ c y.1
  have key := rank_ge_frobenius M (c := 1) (fun x => ?_)
  · have e : ∑ c, ∑ y ∈ T, φ c y ^ 2 = ∑ i, ∑ j, M i j ^ 2 := by
      refine Finset.sum_congr rfl (fun c _ => ?_)
      rw [← Finset.sum_coe_sort T]
      rfl
    rw [e]; simpa using key
  · have h1 : x ⬝ᵥ (M * Mᴴ) *ᵥ x = ∑ y : T, (∑ c, x c * φ c y.1) ^ 2 := by
      rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec]
      simp only [dotProduct, Matrix.mulVec, Matrix.vecMul, M, Matrix.conjTranspose_apply,
        Matrix.of_apply, star_trivial, sq]
      refine Finset.sum_congr rfl (fun v _ => ?_)
      congr 1
      exact Finset.sum_congr rfl (fun _ _ => mul_comm _ _)
    have h2 : ∑ z, (∑ c, x c * φ c z) ^ 2 = x ⬝ᵥ x := by
      have : ∀ z, (∑ c, x c * φ c z) ^ 2 = ∑ c, ∑ c', x c * x c' * (φ c z * φ c' z) := by
        intro z
        rw [sq, Finset.sum_mul_sum]
        exact Finset.sum_congr rfl (fun _ _ => Finset.sum_congr rfl (fun _ _ => by ring))
      simp_rw [this]
      rw [Finset.sum_comm]
      simp_rw [Finset.sum_comm (s := (Finset.univ : Finset Ω)), ← Finset.mul_sum, hφ]
      simp [dotProduct]
    rw [h1, one_mul, ← h2]
    calc ∑ y : T, (∑ c, x c * φ c y.1) ^ 2 = ∑ y ∈ T, (∑ c, x c * φ c y) ^ 2 :=
          Finset.sum_coe_sort T (fun y => (∑ c, x c * φ c y) ^ 2)
      _ ≤ ∑ z, (∑ c, x c * φ c z) ^ 2 :=
          Finset.sum_le_univ_sum_of_nonneg (fun _ => sq_nonneg _)

/-! ## Lemma 23: the heavy list -/

/-- **From the energy bound to the ratio sum (Lemma 23).** If `r ≥ ∑_b y_b ∑_c p_b(c)/q(c)`, the
heavy fibers have `y_b ≥ β'/(2Q)`, and `q_h = Q⁻¹ ∑_{heavy b} p_b`, then
`∑_c q_h(c)/q(c) ≤ 2r/β'`. -/
theorem heavy_energy {ι κ : Type*} (I : Finset ι) (B heavy : Finset κ) (hsub : heavy ⊆ B)
    (y : κ → ℝ) (p : κ → ι → ℝ) (q : ι → ℝ) {r β Q : ℝ} (hβ : 0 < β) (hQ : 0 < Q)
    (hy : ∀ b ∈ B, 0 ≤ y b) (hp : ∀ b ∈ B, ∀ c ∈ I, 0 ≤ p b c) (hq : ∀ c ∈ I, 0 ≤ q c)
    (hheavy : ∀ b ∈ heavy, β / (2 * Q) ≤ y b)
    (henergy : ∑ b ∈ B, y b * ∑ c ∈ I, p b c / q c ≤ r) :
    ∑ c ∈ I, (Q⁻¹ * ∑ b ∈ heavy, p b c) / q c ≤ 2 * r / β := by
  have hinner : ∀ b ∈ B, 0 ≤ ∑ c ∈ I, p b c / q c :=
    fun b hb => Finset.sum_nonneg (fun c hc => div_nonneg (hp b hb c hc) (hq c hc))
  have e : ∑ c ∈ I, (Q⁻¹ * ∑ b ∈ heavy, p b c) / q c =
      Q⁻¹ * ∑ b ∈ heavy, ∑ c ∈ I, p b c / q c := by
    calc ∑ c ∈ I, (Q⁻¹ * ∑ b ∈ heavy, p b c) / q c
        = ∑ c ∈ I, ∑ b ∈ heavy, Q⁻¹ * (p b c / q c) := by
          refine Finset.sum_congr rfl (fun c _ => ?_)
          rw [Finset.mul_sum, Finset.sum_div]
          exact Finset.sum_congr rfl (fun b _ => by ring)
      _ = ∑ b ∈ heavy, ∑ c ∈ I, Q⁻¹ * (p b c / q c) := Finset.sum_comm
      _ = Q⁻¹ * ∑ b ∈ heavy, ∑ c ∈ I, p b c / q c := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl (fun b _ => by rw [Finset.mul_sum])
  rw [e]
  have h1 : ∑ b ∈ heavy, β / (2 * Q) * ∑ c ∈ I, p b c / q c ≤ r := by
    calc ∑ b ∈ heavy, β / (2 * Q) * ∑ c ∈ I, p b c / q c
        ≤ ∑ b ∈ heavy, y b * ∑ c ∈ I, p b c / q c :=
          Finset.sum_le_sum (fun b hb =>
            mul_le_mul_of_nonneg_right (hheavy b hb) (hinner b (hsub hb)))
      _ ≤ ∑ b ∈ B, y b * ∑ c ∈ I, p b c / q c :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub
            (fun b hb _ => mul_nonneg (hy b hb) (hinner b hb))
      _ ≤ r := henergy
  rw [← Finset.mul_sum] at h1
  have h2 : Q⁻¹ * ∑ b ∈ heavy, ∑ c ∈ I, p b c / q c =
      (2 / β) * (β / (2 * Q) * ∑ b ∈ heavy, ∑ c ∈ I, p b c / q c) := by
    field_simp
  rw [h2]
  calc 2 / β * (β / (2 * Q) * ∑ b ∈ heavy, ∑ c ∈ I, p b c / q c) ≤ 2 / β * r :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = 2 * r / β := by ring

/-- **Markov's inequality for the heavy list (Lemma 23).** If `0 ≤ q_h ≤ q` and
`∑ q_h/q ≤ R`, then `q_h({q < θ}) ≤ θ R`. -/
theorem heavy_markov {ι : Type*} (I : Finset ι) (q qh : ι → ℝ) (hqh : ∀ c ∈ I, 0 ≤ qh c)
    (hle : ∀ c ∈ I, qh c ≤ q c) {R θ : ℝ} (hθ : 0 < θ) (hR : ∑ c ∈ I, qh c / q c ≤ R) :
    ∑ c ∈ I.filter (fun c => q c < θ), qh c ≤ θ * R := by
  have hrat : ∀ c ∈ I, 0 ≤ qh c / q c :=
    fun c hc => div_nonneg (hqh c hc) ((hqh c hc).trans (hle c hc))
  calc ∑ c ∈ I.filter (fun c => q c < θ), qh c
      ≤ ∑ c ∈ I.filter (fun c => q c < θ), θ * (qh c / q c) := by
        refine Finset.sum_le_sum (fun c hc => ?_)
        rw [Finset.mem_filter] at hc
        rcases (hqh c hc.1).eq_or_lt with h0 | hpos
        · rw [← h0]; simp
        · have hq : 0 < q c := hpos.trans_le (hle c hc.1)
          rw [mul_div_assoc', le_div_iff₀ hq]
          nlinarith [hc.2]
    _ = θ * ∑ c ∈ I.filter (fun c => q c < θ), qh c / q c := by rw [Finset.mul_sum]
    _ ≤ θ * ∑ c ∈ I, qh c / q c := by
        refine mul_le_mul_of_nonneg_left ?_ hθ.le
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          (fun c hc _ => hrat c hc)
    _ ≤ θ * R := mul_le_mul_of_nonneg_left hR hθ.le

/-- **The size of the heavy list (Lemma 23).** If `q ≥ 0` has total mass at most one, then
`|{q ≥ θ}| ≤ 1/θ`. -/
theorem heavy_card {ι : Type*} (I : Finset ι) (q : ι → ℝ) (hq : ∀ c ∈ I, 0 ≤ q c)
    (hsum : ∑ c ∈ I, q c ≤ 1) {θ : ℝ} (hθ : 0 < θ) :
    ((I.filter (fun c => θ ≤ q c)).card : ℝ) ≤ 1 / θ := by
  have h := markov_finset I (fun _ => (1 : ℝ)) q (fun _ _ => zero_le_one) hq hθ
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one, one_mul] at h
  exact h.trans (div_le_div_of_nonneg_right hsum hθ.le)

/-- **The mass of the heavy list (Lemma 23).** If `0 ≤ q_h ≤ q` and `∑ q_h/q ≤ R`, then
`q({q ≥ θ}) ≥ ∑ q_h - θ R`. -/
theorem heavy_mass {ι : Type*} (I : Finset ι) (q qh : ι → ℝ) (hqh : ∀ c ∈ I, 0 ≤ qh c)
    (hle : ∀ c ∈ I, qh c ≤ q c) {R θ : ℝ} (hθ : 0 < θ) (hR : ∑ c ∈ I, qh c / q c ≤ R) :
    ∑ c ∈ I, qh c - θ * R ≤ ∑ c ∈ I.filter (fun c => θ ≤ q c), q c := by
  have hsplit := Finset.sum_filter_add_sum_filter_not I (fun c => θ ≤ q c) qh
  have hlow : ∑ c ∈ I.filter (fun c => ¬ θ ≤ q c), qh c ≤ θ * R := by
    have := heavy_markov I q qh hqh hle hθ hR
    simpa [not_le] using this
  have hhigh : ∑ c ∈ I.filter (fun c => θ ≤ q c), qh c ≤
      ∑ c ∈ I.filter (fun c => θ ≤ q c), q c :=
    Finset.sum_le_sum (fun c hc => hle c (Finset.mem_filter.mp hc).1)
  linarith

/-- **Light answers (Lemma 13 restated).** The fraction of answers of probability at most
`1/(2Q)` is at most five times the divergence from uniform in bits. -/
theorem light_le_five_kl {α : Type*} [Fintype α] [Nonempty α] (p : α → ℝ) (hp : ∀ v, 0 ≤ p v)
    (hsum : ∑ v, p v = 1) (Bad : Finset α)
    (hbad : ∀ v ∈ Bad, (Fintype.card α : ℝ) * p v ≤ 1 / 2) :
    (Bad.card : ℝ) / Fintype.card α ≤
      5 * ∑ v, p v * logb 2 ((Fintype.card α : ℝ) * p v) := by
  have h := kl_bad_atoms_bits p hp hsum Bad hbad
  have hQ : (0 : ℝ) < Fintype.card α := by exact_mod_cast Fintype.card_pos
  rw [div_le_iff₀ (by positivity)] at h
  rw [div_le_iff₀ hQ]
  nlinarith

/-- **Bad fibers (proof of Theorem 8).** If the weighted mean of the divergences `D_v` is at most
`λu > 0`, the fibers with `D_v ≥ Tλu` have weight at most `1/T`. -/
theorem bad_fiber_mass {ι : Type*} (I : Finset ι) (μ D : ι → ℝ) (hμ : ∀ v ∈ I, 0 ≤ μ v)
    (hD : ∀ v ∈ I, 0 ≤ D v) {lu T : ℝ} (hlu : 0 < lu) (hT : 0 < T)
    (hmean : ∑ v ∈ I, μ v * D v ≤ lu) :
    ∑ v ∈ I.filter (fun v => T * lu ≤ D v), μ v ≤ 1 / T := by
  have h := markov_finset I μ D hμ hD (mul_pos hT hlu)
  refine h.trans ?_
  rw [div_le_div_iff₀ (mul_pos hT hlu) hT]
  nlinarith

/-- **The owner count (proof of Theorem 8).** If every sum in `Z` has at least `δN`
representations, fewer than `δN/8` of each of the first two kinds and none that is good, and the
bad pairs total at most `|X| |Y| / T` with `|X| ≤ N`, `|Y| = βN`, then `|Z|/N ≤ 4β/(3Tδ)`. -/
theorem bad_sums {ι : Type*} (Z : Finset ι) (tot t1 t2 t3 : ι → ℝ) {N δ β T X : ℝ}
    (hN : 0 < N) (hδ : 0 < δ) (hT : 0 < T) (hX : X ≤ N) (hβ : 0 ≤ β)
    (htot : ∀ z ∈ Z, δ * N ≤ tot z) (h1 : ∀ z ∈ Z, t1 z < δ * N / 8)
    (h2 : ∀ z ∈ Z, t2 z < δ * N / 8) (hsplit : ∀ z ∈ Z, tot z ≤ t1 z + t2 z + t3 z)
    (hpairs : ∑ z ∈ Z, t3 z ≤ X * (β * N) / T) :
    (Z.card : ℝ) / N ≤ 4 * β / (3 * T * δ) := by
  have hz : ∀ z ∈ Z, 3 * (δ * N) / 4 ≤ t3 z := by
    intro z hz'
    linarith [htot z hz', h1 z hz', h2 z hz', hsplit z hz']
  have hc : (Z.card : ℝ) * (3 * (δ * N) / 4) ≤ X * (β * N) / T := by
    calc (Z.card : ℝ) * (3 * (δ * N) / 4) = ∑ _z ∈ Z, 3 * (δ * N) / 4 := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ z ∈ Z, t3 z := Finset.sum_le_sum hz
      _ ≤ _ := hpairs
  have hXN : X * (β * N) / T ≤ N * (β * N) / T :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hX (by positivity)) hT.le
  rw [div_le_div_iff₀ hN (by positivity)]
  have := hc.trans hXN
  rw [le_div_iff₀ hT] at this
  nlinarith [this]

/-- **The slice bound (proof of Theorem 8).** With `u ≤ w`, `η = 1/L`, `β' ≥ δ/8`,
`ε ≤ 5Tλw` and `log₂ sp(f_e) ≤ L`, the bound of Lemma 23 is at most
`w + log₂(16 r L/δ) + 2 + 5Tλ w L`. -/
theorem slice_arith {u w r L β' δ ε lk T lam : ℝ} (hu : u ≤ w) (hr : 1 ≤ r) (hL : 1 ≤ L)
    (hδ : 0 < δ) (hβ' : δ / 8 ≤ β') (hε0 : 0 ≤ ε) (hε : ε ≤ 5 * T * lam * w) (hlk : lk ≤ L) :
    1 + u + logb 2 (2 * r / ((1 / L) * β')) + (ε + 1 / L) * lk ≤
      w + logb 2 (16 * r * L / δ) + 2 + 5 * T * lam * w * L := by
  have hL0 : 0 < L := by linarith
  have hβ0 : 0 < β' := lt_of_lt_of_le (by positivity) hβ'
  have hlog : logb 2 (2 * r / ((1 / L) * β')) ≤ logb 2 (16 * r * L / δ) := by
    apply logb_le_logb_of_le (by norm_num) (by positivity)
    rw [div_le_div_iff₀ (by positivity) hδ]
    have : 2 * r * δ ≤ 16 * r * β' := by nlinarith
    have e : 16 * r * L * (1 / L * β') = 16 * r * β' := by field_simp
    rw [e]; linarith
  have h1 : (ε + 1 / L) * lk ≤ ε * L + 1 := by
    have : 1 / L * lk ≤ 1 := by rw [div_mul_eq_mul_div, one_mul, div_le_one hL0]; exact hlk
    nlinarith [mul_le_mul_of_nonneg_left hlk hε0]
  have h2 : ε * L ≤ 5 * T * lam * w * L := mul_le_mul_of_nonneg_right hε hL0.le
  linarith

/-- **Assembly of the general form (9.6).** From `H ≤ 2 dim W + ((1 - ℓ) G + ℓ L)` with a lost
fraction `ℓ ≤ 4β/(3Tδ)`, `G ≥ 0` and `λ dim W ≤ A`. -/
theorem entropy_assembly {H dW G ℓ L lam A T β δ : ℝ} (hH : H ≤ 2 * dW + ((1 - ℓ) * G + ℓ * L))
    (hℓ0 : 0 ≤ ℓ) (hℓ : ℓ ≤ 4 * β / (3 * T * δ)) (hL : 0 ≤ L) (hG : 0 ≤ G)
    (hlam : 0 < lam) (hdW : lam * dW ≤ A) :
    H ≤ 2 * A / lam + 4 * β / (3 * T * δ) * L + G := by
  have h1 : 2 * dW ≤ 2 * A / lam := by
    rw [le_div_iff₀ hlam]; linarith
  have h2 : ℓ * L ≤ 4 * β / (3 * T * δ) * L := mul_le_mul_of_nonneg_right hℓ hL
  nlinarith [mul_nonneg hℓ0 hG]

/-! ## The final forms of Theorem 8 -/

/-- `β log₂(1/β) ≤ 0.5308` for `β > 0` (the maximum is `1/(e ln 2) ≈ 0.53074`). -/
theorem mul_logb_inv_le {β : ℝ} (hβ : 0 < β) : β * logb 2 (1 / β) ≤ 0.5308 := by
  have he := exp_one_gt_d9
  have hl2 := log_two_gt_d9
  have hl0 : 0 < log 2 := log_pos (by norm_num)
  have hepos : 0 < exp 1 := exp_pos 1
  -- `log(1/β) ≤ 1/(e β)`
  have h1 : log (1 / (exp 1 * β)) ≤ 1 / (exp 1 * β) - 1 :=
    log_le_sub_one_of_pos (by positivity)
  have e1 : log (1 / (exp 1 * β)) = log (1 / β) - 1 := by
    rw [one_div, log_inv, log_mul hepos.ne' hβ.ne', log_exp, one_div, log_inv]; ring
  rw [e1] at h1
  have h2 : β * log (1 / β) ≤ 1 / exp 1 := by
    have : β * log (1 / β) ≤ β * (1 / (exp 1 * β)) := by
      apply mul_le_mul_of_nonneg_left (by linarith) hβ.le
    calc β * log (1 / β) ≤ β * (1 / (exp 1 * β)) := this
      _ = 1 / exp 1 := by field_simp
  have e2 : β * logb 2 (1 / β) = β * log (1 / β) / log 2 := by rw [logb]; ring
  rw [e2, div_le_iff₀ hl0]
  calc β * log (1 / β) ≤ 1 / exp 1 := h2
    _ ≤ 0.5308 * log 2 := by
        rw [div_le_iff₀ hepos]
        nlinarith [mul_lt_mul'' he hl2 (by norm_num) (by norm_num)]

/-- The general form with `log₂(1/β)` replaced by `0.5308/β`. -/
lemma gen_upper {H β δ w L R0 : ℝ} (hβ0 : 0 < β)
    (hgen : ∀ lam T : ℝ, 0 < lam → 0 < T →
      H ≤ 2 * logb 2 (1 / β) / lam + 4 * β / (3 * T * δ) * L + 5 * T * lam * w * L + R0)
    {lam T : ℝ} (hlam : 0 < lam) (hT : 0 < T) :
    H ≤ 2 * (0.5308 / β) / lam + 4 * β / (3 * T * δ) * L + 5 * T * lam * w * L + R0 := by
  have hA : logb 2 (1 / β) ≤ 0.5308 / β := by
    rw [le_div_iff₀ hβ0, mul_comm]; exact mul_logb_inv_le hβ0
  have : 2 * logb 2 (1 / β) / lam ≤ 2 * (0.5308 / β) / lam :=
    div_le_div_of_nonneg_right (by linarith) hlam.le
  linarith [hgen lam T hlam hT]

/-- **Theorem 8, main form.** If the general form (9.6) holds for all `λ, T > 0`, then
`H ≤ R0 + 5.76 (w L²/δ)^(1/3)` (the choice `λ = a/(1.92 m)`, `T = b/(1.92 m)` with
`m = (wL²/δ)^(1/3)`, an instance of the three-term AM–GM inequality). -/
theorem entropy_main_form {H β δ w L R0 : ℝ} (hβ0 : 0 < β) (hδ : 0 < δ) (hw : 0 < w)
    (hL : 0 < L)
    (hgen : ∀ lam T : ℝ, 0 < lam → 0 < T →
      H ≤ 2 * logb 2 (1 / β) / lam + 4 * β / (3 * T * δ) * L + 5 * T * lam * w * L + R0) :
    H ≤ R0 + 5.76 * (w * L ^ 2 / δ) ^ ((1 : ℝ) / 3) := by
  set X := w * L ^ 2 / δ with hX
  have hX0 : 0 < X := by positivity
  set m := X ^ ((1 : ℝ) / 3) with hm
  have hm0 : 0 < m := by positivity
  have hm3 : m ^ 3 = X := by
    rw [hm, ← rpow_natCast, ← rpow_mul hX0.le]; norm_num
  set a := 2 * (0.5308 / β)
  set b := 4 * β * L / (3 * δ)
  have ha : 0 < a := by positivity
  have hb : 0 < b := by positivity
  have hlam : 0 < a / (1.92 * m) := by positivity
  have hT : 0 < b / (1.92 * m) := by positivity
  have h := gen_upper hβ0 hgen hlam hT
  have e1 : 2 * (0.5308 / β) / (a / (1.92 * m)) = 1.92 * m := by
    simp only [a]; field_simp
  have e2 : 4 * β / (3 * (b / (1.92 * m)) * δ) * L = 1.92 * m := by
    simp only [b]; field_simp
  have e3 : 5 * (b / (1.92 * m)) * (a / (1.92 * m)) * w * L =
      (40 / 3 * 0.5308) / 1.92 ^ 2 * (w * L ^ 2 / δ) / m ^ 2 := by
    simp only [a, b]; field_simp; ring
  rw [e1, e2, e3, ← hX, ← hm3] at h
  have e4 : 40 / 3 * 0.5308 / 1.92 ^ 2 * m ^ 3 / m ^ 2 = (40 / 3 * 0.5308 / 1.92 ^ 2) * m := by
    field_simp
  rw [e4] at h
  nlinarith

/-- **Theorem 8, θ-form with the exact constant.** If the general form holds for all
`λ, T > 0` and `H > 0`, then for `θ > 0`,
`(1 - 2θ) H ≤ R0 + (40/3 · 0.5308) w / (δ θ² α²)` with `α = H/L` (the choice
`λ = 2A'/(θH)`, `T = 4βL/(3δθH)`, `A' = 0.5308/β`). -/
theorem entropy_theta_form {H β δ w L R0 θ : ℝ} (hβ0 : 0 < β) (hδ : 0 < δ) (hL : 0 < L)
    (hH : 0 < H) (hθ : 0 < θ)
    (hgen : ∀ lam T : ℝ, 0 < lam → 0 < T →
      H ≤ 2 * logb 2 (1 / β) / lam + 4 * β / (3 * T * δ) * L + 5 * T * lam * w * L + R0) :
    (1 - 2 * θ) * H ≤ R0 + (40 / 3 * 0.5308) * w / (δ * θ ^ 2 * (H / L) ^ 2) := by
  have hlam : 0 < 2 * (0.5308 / β) / (θ * H) := by positivity
  have hT : 0 < 4 * β * L / (3 * δ * θ * H) := by positivity
  have h := gen_upper hβ0 hgen hlam hT
  have e1 : 2 * (0.5308 / β) / (2 * (0.5308 / β) / (θ * H)) = θ * H := by field_simp
  have e2 : 4 * β / (3 * (4 * β * L / (3 * δ * θ * H)) * δ) * L = θ * H := by field_simp
  have e3 : 5 * (4 * β * L / (3 * δ * θ * H)) * (2 * (0.5308 / β) / (θ * H)) * w * L =
      (40 / 3 * 0.5308) * w / (δ * θ ^ 2 * (H / L) ^ 2) := by
    field_simp; ring
  rw [e1, e2, e3] at h
  linarith

/-- The constants of the θ-form: `40/3 · 0.5308 ≤ 7.08` and `64 · 40/3 · 0.5308 ≤ 453`. -/
theorem entropy_theta_const : (40 / 3 * 0.5308 : ℝ) ≤ 7.08 ∧ (64 * (40 / 3 * 0.5308) : ℝ) ≤ 453 := by
  constructor <;> norm_num

/-- **Theorem 8 at `θ = 1/8`:** `(3/4) H ≤ R0 + 453 w/(δ α²)`. -/
theorem entropy_eighth {H β δ w L R0 : ℝ} (hβ0 : 0 < β) (hδ : 0 < δ) (hw : 0 ≤ w) (hL : 0 < L)
    (hH : 0 < H)
    (hgen : ∀ lam T : ℝ, 0 < lam → 0 < T →
      H ≤ 2 * logb 2 (1 / β) / lam + 4 * β / (3 * T * δ) * L + 5 * T * lam * w * L + R0) :
    3 / 4 * H ≤ R0 + 453 * w / (δ * (H / L) ^ 2) := by
  have h := entropy_theta_form (θ := 1 / 8) hβ0 hδ hL hH (by norm_num) hgen
  have hD : 0 < δ * (H / L) ^ 2 := by positivity
  have e : (40 / 3 * 0.5308) * w / (δ * (1 / 8) ^ 2 * (H / L) ^ 2) =
      (64 * (40 / 3 * 0.5308)) * w / (δ * (H / L) ^ 2) := by
    field_simp; ring
  rw [e] at h
  have : (64 * (40 / 3 * 0.5308)) * w / (δ * (H / L) ^ 2) ≤ 453 * w / (δ * (H / L) ^ 2) :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by norm_num) hw) hD.le
  linarith

/-! ## Corollary 4 -/

/-- `log₂ x ≤ (3/4) x` for `x > 0`. -/
theorem logb_le_three_quarters {x : ℝ} (hx : 0 < x) : logb 2 x ≤ 3 / 4 * x := by
  have he := exp_one_gt_d9
  have hl2 := log_two_gt_d9
  have hl0 : 0 < log 2 := log_pos (by norm_num)
  have hepos : 0 < exp 1 := exp_pos 1
  have h1 : log (x / exp 1) ≤ x / exp 1 - 1 := log_le_sub_one_of_pos (by positivity)
  rw [log_div hx.ne' hepos.ne', log_exp] at h1
  have h2 : x / exp 1 ≤ 3 / 4 * x * log 2 := by
    rw [div_le_iff₀ hepos]
    have : 1 ≤ 3 / 4 * log 2 * exp 1 := by nlinarith [mul_lt_mul'' hl2 he (by norm_num) (by norm_num)]
    nlinarith
  rw [logb, div_le_iff₀ hl0]
  linarith

/-- `log₂ L ≤ αL/4 + log₂(3/α)` for `L, α > 0`. -/
theorem logb_le_lin {L α : ℝ} (hL : 0 < L) (hα : 0 < α) :
    logb 2 L ≤ α * L / 4 + logb 2 (3 / α) := by
  have e : L = (α * L / 3) * (3 / α) := by field_simp
  have h := logb_le_three_quarters (show 0 < α * L / 3 by positivity)
  rw [e, logb_mul (by positivity) (by positivity)]
  have : 3 / 4 * (α * L / 3) = α * (α * L / 3 * (3 / α)) / 4 := by field_simp
  linarith

/-- **Corollary 4(a), arithmetic.** From the `θ = 1/8` form with `α ≤ α_H = H/L`, `H ≥ αL`,
`α, δ ≤ 1` and `log₂(1/δ) ≤ w - 3`:
`log₂ r ≥ (3/4) α L - log₂ L - 3 - 455 w/(δ α²)`. -/
theorem entropy_rank_cor {H L α αH w δ lr lL ld : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hααH : α ≤ αH) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hw : 0 ≤ w) (hld : ld ≤ w - 3)
    (hH : α * L ≤ H) (h : 3 / 4 * H ≤ w + 6 + lr + lL + ld + 453 * w / (δ * αH ^ 2)) :
    3 / 4 * α * L - lL - 3 - 455 * w / (δ * α ^ 2) ≤ lr := by
  have hD : 0 < δ * α ^ 2 := by positivity
  have h1 : 453 * w / (δ * αH ^ 2) ≤ 453 * w / (δ * α ^ 2) := by
    apply div_le_div_of_nonneg_left (by positivity) hD
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hα0.le hααH 2) hδ0.le
  have h2 : 2 * w ≤ 2 * w / (δ * α ^ 2) := by
    have : δ * α ^ 2 ≤ 1 := by
      have : α ^ 2 ≤ 1 := by nlinarith
      nlinarith
    rw [le_div_iff₀ hD]; nlinarith
  have e : 455 * w / (δ * α ^ 2) = 453 * w / (δ * α ^ 2) + 2 * w / (δ * α ^ 2) := by
    field_simp; ring
  nlinarith

/-- **Corollary 4(b), arithmetic.** If moreover `w ≤ 1 + log₂(8s/δ)` and
`log₂(8s/δ) ≤ δ α³ L / 1820`, then `αL/4 ≤ log₂ r + 3 + log₂(3/α) + 455/(δ α²)`. -/
theorem entropy_power {α δ L lr w ls : ℝ} (hα0 : 0 < α) (hδ0 : 0 < δ) (hL : 0 < L)
    (hcor : 3 / 4 * α * L - logb 2 L - 3 - 455 * w / (δ * α ^ 2) ≤ lr) (hw : w ≤ 1 + ls)
    (hls : ls ≤ δ * α ^ 3 * L / 1820) :
    α * L / 4 ≤ lr + 3 + logb 2 (3 / α) + 455 / (δ * α ^ 2) := by
  have hD : 0 < δ * α ^ 2 := by positivity
  have h1 : 455 * w / (δ * α ^ 2) ≤ 455 / (δ * α ^ 2) + α * L / 4 := by
    have h2 : 455 * w ≤ 455 + 455 * (δ * α ^ 3 * L / 1820) := by linarith
    have e : (455 + 455 * (δ * α ^ 3 * L / 1820)) / (δ * α ^ 2) =
        455 / (δ * α ^ 2) + α * L / 4 := by field_simp; ring
    rw [← e]
    exact div_le_div_of_nonneg_right h2 hD.le
  have h3 := logb_le_lin hL hα0
  linarith

/-- **Corollary 4(c), transfer of hypotheses.** For `n ≥ 1`, `αn ≤ H ≤ L ≤ n + 1` and `α > 0`:
`H ≥ (α/2) L`, and `log₂(8s/δ) ≤ δα⁴n/14560` implies `log₂(8s/δ) ≤ δ(α/2)³L/1820`. -/
theorem entropy_half {α δ n H L ls : ℝ} (hα0 : 0 < α) (hδ0 : 0 < δ) (hn : 1 ≤ n)
    (hH : α * n ≤ H) (hHL : H ≤ L) (hLn : L ≤ n + 1) (hls : ls ≤ δ * α ^ 4 * n / 14560) :
    α / 2 * L ≤ H ∧ ls ≤ δ * (α / 2) ^ 3 * L / 1820 := by
  constructor
  · nlinarith
  · have h1 : α * n ≤ L := hH.trans hHL
    have h2 : δ * α ^ 4 * n / 14560 ≤ δ * (α / 2) ^ 3 * L / 1820 := by
      have : δ * α ^ 3 * (α * n) ≤ δ * α ^ 3 * L :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
      have e : δ * (α / 2) ^ 3 * L / 1820 = δ * α ^ 3 * L / 14560 := by ring
      rw [e]
      apply div_le_div_of_nonneg_right _ (by norm_num)
      nlinarith
    linarith

/-- **Corollary 4(c), arithmetic.** From `(α/2) L / 4 ≤ log₂ r + E` and `L ≥ αn`:
`n ≤ (8/α²)(log₂ r + E)`. -/
theorem entropy_comm_arith {α n L lr E : ℝ} (hα0 : 0 < α) (hL : α * n ≤ L)
    (hpow : α / 2 * L / 4 ≤ lr + E) : n ≤ 8 / α ^ 2 * (lr + E) := by
  have h : α ^ 2 * n ≤ 8 * (lr + E) := by nlinarith
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  linarith

end AffineCoverRank
