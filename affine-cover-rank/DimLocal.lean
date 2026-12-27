import MinorityDerivative
import RenyiPullback
import DimCoset

/-!
# The local first-level estimate of Theorem 12

* `locPoly U s`: the polynomial `P(z) = 𝔼 U ∏ᵢ (1 + z ξᵢ)` (with `ξᵢ = sᵢ χ_{eᵢ}`), written as a
  sum of monomials `∑_S z^{|S|} (∏_{i∈S} sᵢ) Û(S)`; its coefficient sum is at most `V U`
  (`csum_locPoly`), its value is an average of `U` against a probability density for `|z| ≤ 1`
  (`locPoly_eval`, `density_nonneg`, `density_sum`), and its linear coefficient is
  `∑ᵢ sᵢ Û(eᵢ)` (`locPoly_coeff_one`).
* `local_first`: for a sign `F` on `𝔽₂^l` and `G` with `|F - G| ≤ ε` and `V G ≤ K`,
  `(∑ᵢ |F̂(eᵢ)|)/2^l ≤ 8 D √(q + 3ε) + l ε`, `q` the minority fraction of `F`, `D = cutoff K ε`
  (paper: "A local first-level estimate").
* `light_sum`: summing the local estimate over the cosets `z + range (lin b)` of a dual family all
  of whose shifts change `f` on at most an `η` fraction (mean minority bound + Cauchy–Schwarz):
  `∑ᵢ |f̂(aᵢ)| ≤ 8 D √(η + 3ε) + l ε` (paper: "Summing scales", first display).

The error term `ε √l` of the paper is replaced by the cruder `l ε` (pointwise bound on each
coefficient of `F - G`); this is harmless for Theorem 12 since `l ≤ m = O(A)` and `ε ≤ (2A)^{-6}`.
-/

namespace AffineCoverRank.Dim
open Finset
open AffineCoverRank.RectangleSpectrum AffineCoverRank.Damping AffineCoverRank.MinorityDerivative
open AffineCoverRank.Renyi
noncomputable section
variable {n l : ℕ}

/-- Indicator vector of a set of coordinates. -/
def indVec (S : Finset (Fin l)) : Cube l := fun i => if i ∈ S then 1 else 0

lemma indVec_injective : Function.Injective (indVec (l := l)) := by
  intro S T h
  ext i
  have hi := congrFun h i
  by_cases hS : i ∈ S <;> by_cases hT : i ∈ T <;> simp_all [indVec]

lemma indVec_single (i : Fin l) : indVec {i} = Pi.single i 1 := by
  funext j
  simp [indVec, Pi.single_apply]

lemma sgn_sum (s : Finset (Fin l)) (y : Cube l) : sgn (∑ i ∈ s, y i) = ∏ i ∈ s, sgn (y i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [sgn]
  | insert a s ha ih => rw [sum_insert ha, prod_insert ha, sgn_add, ih]

lemma chi_indVec (S : Finset (Fin l)) (y : Cube l) : chi (indVec S) y = ∏ i ∈ S, sgn (y i) := by
  rw [chi, ← sgn_sum]
  congr 1
  simp only [dot, indVec, ite_mul, one_mul, zero_mul]
  rw [← sum_filter]
  congr 1
  ext i
  simp

lemma abs_sgn (c : ZMod 2) : |sgn c| = 1 := by
  unfold sgn; split <;> simp

section Poly
open Polynomial

/-- `P(z) = 𝔼_y U(y) ∏ᵢ (1 + z sᵢ sgn yᵢ)`, as a sum of monomials. -/
def locPoly (U : Cube l → ℝ) (s : Fin l → ℝ) : ℝ[X] :=
  ∑ S : Finset (Fin l), monomial S.card ((∏ i ∈ S, s i) * (walsh U (indVec S) / 2 ^ l))

lemma locPoly_eval (U : Cube l → ℝ) (s : Fin l → ℝ) (z : ℝ) :
    (locPoly U s).eval z = (∑ y, U y * ∏ i, (1 + z * (s i * sgn (y i)))) / 2 ^ l := by
  have h1 (y : Cube l) : ∏ i, (1 + z * (s i * sgn (y i))) =
      ∑ S : Finset (Fin l), z ^ S.card * ((∏ i ∈ S, s i) * chi (indVec S) y) := by
    rw [prod_one_add, powerset_univ]
    refine sum_congr rfl fun S _ => ?_
    rw [chi_indVec, prod_mul_distrib, prod_mul_distrib, prod_const]
  simp only [locPoly, eval_finsetSum, eval_monomial, walsh, h1, mul_sum, sum_div]
  rw [sum_comm]
  refine sum_congr rfl fun S _ => ?_
  rw [sum_mul]
  refine sum_congr rfl fun y _ => ?_
  ring

lemma locPoly_coeff_one (U : Cube l → ℝ) (s : Fin l → ℝ) :
    (locPoly U s).coeff 1 = ∑ i, s i * (walsh U (Pi.single i 1) / 2 ^ l) := by
  classical
  simp only [locPoly, finsetSum_coeff, coeff_monomial_apply]
  rw [← sum_filter]
  have e : (univ.filter fun S : Finset (Fin l) => S.card = 1) =
      univ.map ⟨singleton, singleton_injective⟩ := by
    rw [← powersetCard_one, powersetCard_eq_filter, powerset_univ]
  rw [e, sum_map]
  refine sum_congr rfl fun i _ => ?_
  simp [indVec_single]

lemma csum_locPoly (U : Cube l → ℝ) (s : Fin l → ℝ) (hs : ∀ i, |s i| = 1) :
    csum (locPoly U s) ≤ V U := by
  refine (csum_sum_le _ _).trans ?_
  simp only [csum_monomial, abs_mul, abs_prod, hs, prod_const_one, one_mul, abs_div,
    abs_of_pos (by positivity : (0 : ℝ) < 2 ^ l)]
  rw [V, ← sum_div]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  rw [← sum_image (f := fun u => |walsh U u|) (fun S _ T _ h => indVec_injective h)]
  exact sum_le_univ_sum_of_nonneg fun _ => abs_nonneg _

end Poly

lemma density_nonneg (s : Fin l → ℝ) (hs : ∀ i, |s i| = 1) {z : ℝ} (hz : |z| ≤ 1)
    (y : Cube l) : 0 ≤ ∏ i, (1 + z * (s i * sgn (y i))) := by
  refine prod_nonneg fun i _ => ?_
  have : |z * (s i * sgn (y i))| ≤ 1 := by
    rw [abs_mul, abs_mul, hs, abs_sgn, one_mul, mul_one]; exact hz
  linarith [neg_abs_le (z * (s i * sgn (y i)))]

lemma density_sum (s : Fin l → ℝ) (z : ℝ) :
    ∑ y : Cube l, ∏ i, (1 + z * (s i * sgn (y i))) = 2 ^ l := by
  classical
  rw [← Fintype.prod_sum (fun i (c : ZMod 2) => 1 + z * (s i * sgn c))]
  have e : ∀ i : Fin l, ∑ c : ZMod 2, (1 + z * (s i * sgn c)) = 2 := by
    intro i
    rw [show (univ : Finset (ZMod 2)) = {0, 1} by decide, sum_pair (by decide)]
    simp [sgn]
    ring
  simp [e]

lemma walsh_single_const (c : ℝ) (G : Cube l → ℝ) (i : Fin l) :
    walsh (fun y => (1 + c * G y) / 2) (Pi.single i 1) = c / 2 * walsh G (Pi.single i 1) := by
  have h0 : ∑ y : Cube l, chi (Pi.single i 1) y = 0 := by
    rw [sum_chi]
    have hi : (Pi.single i 1 : Cube l) ≠ 0 := by
      intro he
      simpa using congrFun he i
    rw [ite_eq_right hi]
  simp only [walsh, mul_sum]
  have : ∀ y, (1 + c * G y) / 2 * chi (Pi.single i 1) y =
      chi (Pi.single i 1) y / 2 + c / 2 * (G y * chi (Pi.single i 1) y) := fun y => by ring
  simp_rw [this]
  rw [sum_add_distrib, ← sum_div, h0, zero_div, zero_add]

lemma locPoly_range (U : Cube l → ℝ) (s : Fin l → ℝ) (hs : ∀ i, |s i| = 1) {ε : ℝ}
    (lo : ∀ y, -ε ≤ U y) (hi : ∀ y, U y ≤ 1 + ε) {x : ℝ} (hx : |x| ≤ 1) :
    -ε ≤ (locPoly U s).eval x ∧ (locPoly U s).eval x ≤ 1 + ε := by
  have Npos : (0 : ℝ) < 2 ^ l := by positivity
  have hw := density_nonneg s hs hx
  have hs1 := density_sum s x
  have h2 : ∀ y, -ε * ∏ i, (1 + x * (s i * sgn (y i))) ≤ U y * ∏ i, (1 + x * (s i * sgn (y i))) :=
    fun y => mul_le_mul_of_nonneg_right (lo y) (hw y)
  have h3 : ∀ y, U y * ∏ i, (1 + x * (s i * sgn (y i))) ≤ (1 + ε) * ∏ i, (1 + x * (s i * sgn (y i))) :=
    fun y => mul_le_mul_of_nonneg_right (hi y) (hw y)
  have h4 := sum_le_sum fun y (_ : y ∈ univ) => h2 y
  have h5 := sum_le_sum fun y (_ : y ∈ univ) => h3 y
  rw [← mul_sum, hs1] at h4
  rw [← mul_sum, hs1] at h5
  rw [locPoly_eval, le_div_iff₀ Npos, div_le_iff₀ Npos]
  exact ⟨h4, h5⟩

lemma locPoly_zero (U : Cube l → ℝ) (s : Fin l → ℝ) :
    (locPoly U s).eval 0 = (∑ y, U y) / 2 ^ l := by
  rw [locPoly_eval]
  simp

/-- **Local first-level estimate.** -/
theorem local_first (F G : Cube l → ℝ) (sign : ∀ y, F y = 1 ∨ F y = -1) {ε K : ℝ}
    (he : 0 < ε) (he' : ε ≤ 1 / 4) (hK : 1 ≤ K)
    (close : ∀ y, |F y - G y| ≤ ε) (hV : V G ≤ K) :
    (∑ i, |walsh F (Pi.single i 1)|) / 2 ^ l ≤
      8 * (cutoff K ε : ℝ) * √((1 - |∑ y, F y| / 2 ^ l) / 2 + 3 * ε) + l * ε := by
  obtain ⟨N, hN⟩ : ∃ N : ℝ, N = 2 ^ l := ⟨_, rfl⟩
  have Npos : 0 < N := by rw [hN]; positivity
  rw [← hN]
  obtain ⟨σ, hσ⟩ : ∃ σ : ℝ, σ = if 0 ≤ ∑ y, F y then -1 else 1 := ⟨_, rfl⟩
  have σabs : |σ| = 1 := by rw [hσ]; split <;> simp
  have σsum : σ * ∑ y, F y = -|∑ y, F y| := by
    rw [hσ]
    split
    · rename_i h; rw [abs_of_nonneg h]; ring
    · rename_i h; rw [abs_of_neg (not_le.mp h)]; ring
  obtain ⟨U, hU⟩ : ∃ U : Cube l → ℝ, U = fun y => (1 + σ * G y) / 2 := ⟨_, rfl⟩
  obtain ⟨s, hs⟩ : ∃ s : Fin l → ℝ,
      s = fun i => if 0 ≤ σ * walsh F (Pi.single i 1) then 1 else -1 := ⟨_, rfl⟩
  have sabs : ∀ i, |s i| = 1 := fun i => by rw [hs]; dsimp only; split <;> simp
  have sW : ∀ i, s i * (σ * walsh F (Pi.single i 1)) = |walsh F (Pi.single i 1)| := by
    intro i
    have e : |walsh F (Pi.single i 1)| = |σ * walsh F (Pi.single i 1)| := by
      rw [abs_mul, σabs, one_mul]
    rw [e, hs]
    dsimp only
    split
    · rename_i h; rw [one_mul, abs_of_nonneg h]
    · rename_i h; rw [abs_of_neg (not_le.mp h)]; ring
  -- values of `U`
  have σF (y : Cube l) : |σ * F y| = 1 := by
    rw [abs_mul, σabs, one_mul]; rcases sign y with e | e <;> simp [e]
  have Uclose (y : Cube l) : |U y - (1 + σ * F y) / 2| ≤ ε / 2 := by
    have : U y - (1 + σ * F y) / 2 = σ * (G y - F y) / 2 := by simp only [hU]; ring
    rw [this, abs_div, abs_mul, σabs, one_mul, abs_sub_comm, abs_two]
    linarith [close y]
  have Ulow (y : Cube l) : -ε ≤ U y := by
    have h1 := abs_le.mp (Uclose y)
    have h2 := abs_le.mp (σF y).le
    linarith [h1.1, h2.1]
  have Uup (y : Cube l) : U y ≤ 1 + ε := by
    have h1 := abs_le.mp (Uclose y)
    have h2 := abs_le.mp (σF y).le
    linarith [h1.2, h2.2]
  -- Fourier norm of `U`
  have hVU : V U ≤ K := by
    have e : U = (fun y => (1 / 2 : ℝ) * (1 : Cube l → ℝ) y) + fun y => σ / 2 * G y := by
      funext y; simp only [hU, Pi.add_apply, Pi.one_apply]; ring
    rw [e]
    refine (V_add_le _ _).trans ?_
    have h2 : |σ / 2| = 1 / 2 := by rw [abs_div, σabs, abs_two]
    rw [V_const_mul, V_const_mul, V_one, h2, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    linarith
  obtain ⟨P, hP⟩ : ∃ P : Polynomial ℝ, P = locPoly U s := ⟨_, rfl⟩
  have hKP : (∑ i ∈ P.support, |P.coeff i|) ≤ K := by
    have h := (csum_locPoly U s sabs).trans hVU
    rw [← hP, csum] at h
    exact h
  have hr : ∀ x : ℝ, |x| ≤ 1 → -ε ≤ P.eval x ∧ P.eval x ≤ 1 + ε := fun x hx => by
    rw [hP]; exact locPoly_range U s sabs Ulow Uup hx
  have hq : P.eval 0 ≤ (1 - |∑ y, F y| / N) / 2 + ε := by
    rw [hP, locPoly_zero, ← hN, div_le_iff₀ Npos]
    have h1 : ∑ y, U y ≤ ∑ y, ((1 + σ * F y) / 2 + ε / 2) :=
      sum_le_sum fun y _ => by linarith [(abs_le.mp (Uclose y)).2]
    have h2 : ∑ y : Cube l, ((1 + σ * F y) / 2 + ε / 2) =
        N / 2 + (σ * ∑ y, F y) / 2 + N * ε / 2 := by
      have e : ∀ y, (1 + σ * F y) / 2 + ε / 2 = (1 + ε) / 2 + σ / 2 * F y := fun y => by ring
      simp_rw [e]
      rw [sum_add_distrib, ← mul_sum, sum_const, card_univ, nsmul_eq_mul, card_cube, ← hN]
      ring
    rw [h2, σsum] at h1
    have : ((1 - |∑ y, F y| / N) / 2 + ε) * N = N / 2 - |∑ y, F y| / 2 + N * ε := by
      field_simp
    rw [this]
    nlinarith
  have hm := minority_coeff he he' (by linarith) hKP hr hq
  rw [hP, locPoly_coeff_one, ← hN] at hm
  -- the linear coefficient
  have hc : ∑ i, s i * (walsh U (Pi.single i 1) / N) =
      (∑ i, s i * (σ * walsh G (Pi.single i 1))) / (2 * N) := by
    rw [sum_div]
    refine sum_congr rfl fun i _ => ?_
    rw [hU, walsh_single_const]
    field_simp
  rw [hc, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 * N)] at hm
  have hdiff (i : Fin l) : |walsh F (Pi.single i 1) - walsh G (Pi.single i 1)| ≤ N * ε := by
    have e : walsh F (Pi.single i 1) - walsh G (Pi.single i 1) =
        ∑ y, (F y - G y) * chi (Pi.single i 1) y := by
      simp only [walsh, ← sum_sub_distrib]
      exact sum_congr rfl fun y _ => by ring
    rw [e]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ y, |(F y - G y) * chi (Pi.single i 1) y| ≤ ∑ _y : Cube l, ε :=
          sum_le_sum fun y _ => by rw [abs_mul, abs_chi, mul_one]; exact close y
      _ = _ := by rw [sum_const, card_univ, nsmul_eq_mul, card_cube, ← hN]
  have total : ∑ i, |walsh F (Pi.single i 1)| ≤
      |∑ i, s i * (σ * walsh G (Pi.single i 1))| + l * (N * ε) := by
    have e : ∑ i, |walsh F (Pi.single i 1)| = ∑ i, s i * (σ * walsh G (Pi.single i 1)) +
        ∑ i, s i * σ * (walsh F (Pi.single i 1) - walsh G (Pi.single i 1)) := by
      rw [← sum_add_distrib]
      refine sum_congr rfl fun i _ => ?_
      rw [← sW i]; ring
    rw [e]
    refine add_le_add (le_abs_self _) ?_
    refine (le_abs_self _).trans ((abs_sum_le_sum_abs _ _).trans ?_)
    calc ∑ i, |s i * σ * (walsh F (Pi.single i 1) - walsh G (Pi.single i 1))|
        ≤ ∑ _i : Fin l, N * ε := sum_le_sum fun i _ => by
          rw [abs_mul, abs_mul, sabs, σabs, one_mul, one_mul]; exact hdiff i
      _ = _ := by simp
  rw [div_le_iff₀ Npos]
  have hm' : |∑ i, s i * (σ * walsh G (Pi.single i 1))| ≤
      2 * N * (4 * (cutoff K ε : ℝ) * √((1 - |∑ y, F y| / N) / 2 + 3 * ε)) := by
    rwa [div_le_iff₀ (by positivity), mul_comm] at hm
  nlinarith

/-- The linear map `y ↦ lin b y`. -/
def linL (b : Fin l → Cube n) : Cube l →ₗ[ZMod 2] Cube n where
  toFun := lin b
  map_add' := lin_add b
  map_smul' c y := by
    simp only [lin, RingHom.id_apply, smul_sum, Pi.smul_apply, smul_eq_mul, mul_smul]

/-- **Summing the local estimate over the cosets of a dual family.** -/
theorem light_sum {f g : Cube n → ℝ} (sign : ∀ x, f x = 1 ∨ f x = -1) {ε K η : ℝ}
    (he : 0 < ε) (he' : ε ≤ 1 / 4) (hK : 1 ≤ K)
    (close : ∀ x, |f x - g x| ≤ ε) (hV : V g ≤ K)
    {a b : Fin l → Cube n} (h : Dual a b)
    (hη : ∀ y, TwoShift.energy (TwoShift.diff f (lin b y)) ≤ η) :
    ∑ i, |TwoShift.coeff f (a i)| ≤ 8 * (cutoff K ε : ℝ) * √(η + 3 * ε) + l * ε := by
  set N : ℝ := 2 ^ n with hN
  set M : ℝ := 2 ^ l with hM
  have Npos : 0 < N := by positivity
  have Mpos : 0 < M := by positivity
  set D : ℝ := (cutoff K ε : ℝ) with hD
  have D0 : 0 ≤ D := Nat.cast_nonneg _
  let Fz : Cube n → Cube l → ℝ := fun z y => f (z + lin b y)
  let q : Cube n → ℝ := fun z => (1 - |∑ y, Fz z y| / M) / 2
  have hVz (z : Cube n) : V (fun y => g (z + lin b y)) ≤ K := by
    have e : (fun y => g (z + lin b y)) = fun y => g (linL b y + z) := by
      funext y; rw [add_comm]; rfl
    rw [e]
    exact (V_pull_le (linL b) z g).trans hV
  have loc (z : Cube n) : (∑ i, |walsh (Fz z) (Pi.single i 1)|) / M ≤
      8 * D * √(q z + 3 * ε) + l * ε :=
    local_first (Fz z) (fun y => g (z + lin b y)) (fun y => sign _) he he' hK
      (fun y => close _) (hVz z)
  -- step 1: transfer
  have step1 : ∑ i, |TwoShift.coeff f (a i)| ≤ (∑ z, (∑ i, |walsh (Fz z) (Pi.single i 1)|) / M) / N := by
    simp_rw [abs_coeff]
    rw [← sum_div]
    refine div_le_div_of_nonneg_right ?_ Npos.le
    rw [← sum_div, le_div_iff₀ Mpos, sum_mul, sum_comm]
    refine sum_le_sum fun i _ => ?_
    rw [mul_comm]
    exact transfer f h i
  -- step 2: local estimate
  have step2 : (∑ z, (∑ i, |walsh (Fz z) (Pi.single i 1)|) / M) / N ≤
      8 * D * ((∑ z, √(q z + 3 * ε)) / N) + l * ε := by
    rw [div_le_iff₀ Npos]
    calc ∑ z, (∑ i, |walsh (Fz z) (Pi.single i 1)|) / M
        ≤ ∑ z, (8 * D * √(q z + 3 * ε) + l * ε) := sum_le_sum fun z _ => loc z
      _ = _ := by
        rw [sum_add_distrib, ← mul_sum, sum_const, card_univ, nsmul_eq_mul, card_cube, ← hN]
        field_simp
  -- step 3: Cauchy–Schwarz
  have q3 (z : Cube n) : 0 ≤ q z + 3 * ε := by
    have : |∑ y, Fz z y| ≤ M := by
      refine (abs_sum_le_sum_abs _ _).trans ?_
      have e : ∀ y, |Fz z y| = 1 := fun y => by rcases sign (z + lin b y) with e | e <;> simp [Fz, e]
      simp_rw [e]; rw [sum_const, card_univ, nsmul_eq_mul, card_cube, mul_one]
    have : |∑ y, Fz z y| / M ≤ 1 := (div_le_one Mpos).mpr this
    simp only [q]; linarith
  have step3 : (∑ z, √(q z + 3 * ε)) / N ≤ √((∑ z, (q z + 3 * ε)) / N) := by
    apply Real.le_sqrt_of_sq_le
    have cs := sum_mul_sq_le_sq_mul_sq univ (fun _ : Cube n => (1 : ℝ)) (fun z => √(q z + 3 * ε))
    simp only [one_mul, one_pow, sum_const, card_univ, nsmul_eq_mul, card_cube, mul_one,
      Real.sq_sqrt (q3 _)] at cs
    rw [div_pow, div_le_div_iff₀ (by positivity) Npos]
    nlinarith
  -- step 4: mean minority
  have step4 : (∑ z, (q z + 3 * ε)) / N ≤ η + 3 * ε := by
    have mino := minority sign b hη
    have e : ∑ z, (q z + 3 * ε) = (∑ z, ((2 : ℝ) ^ l - |∑ y, f (z + lin b y)|)) / (2 * M) +
        N * (3 * ε) := by
      rw [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, card_cube, ← hN, sum_div]
      congr 1
      refine sum_congr rfl fun z _ => ?_
      simp only [q, Fz, hM]
      field_simp
    rw [e, div_le_iff₀ Npos, div_add' _ _ _ (by positivity), div_le_iff₀ (by positivity)]
    rw [← hM] at mino
    nlinarith
  calc ∑ i, |TwoShift.coeff f (a i)| ≤ 8 * D * ((∑ z, √(q z + 3 * ε)) / N) + l * ε :=
        step1.trans step2
    _ ≤ 8 * D * √(η + 3 * ε) + l * ε := by
        gcongr
        exact step3.trans (Real.sqrt_le_sqrt step4)

#check @local_first
#print axioms local_first
#check @light_sum
#print axioms light_sum

end
end AffineCoverRank.Dim
