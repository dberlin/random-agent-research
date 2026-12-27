import RenyiPullback
import RenyiNorms
import Spectrum

/-!
# Theorem 13: Rényi entropy after affine substitutions and cancellation

For `g z = ∑ i, c i * f (A i z + b i)` (arbitrary real coefficients, arbitrary linear maps), with
the representation floor `δ` on `X, Y` and `r = rank (tbl f X Y)`:

`H(p_g) ≤ H_q(p_g) ≤ log₂(l r) + 512 l / √δ`, `q = 1/(1+θ)`, `θ = √β/32`, `β = min(δ,1/2)`.

The proof follows the paper with one simplification: the geometric series in the `l` damping
factors is expanded over boxes `(Fin S)^ι` of exponent tuples instead of total-degree shells,
and the unsquared Chebyshev residual of degree `⌈2/√β⌉` is used (magnitude at most `1/16`).
The identity `g = ∑_{j ∈ box} g_j + g (1 - ∏ᵢ (1 - Eᵢ^S))` is exact, and the remainder tends to
zero as `S → ∞`.
-/

namespace AffineCoverRank.Renyi
open Finset Real Filter Topology
open AffineCoverRank.RectangleSpectrum AffineCoverRank.Damping
noncomputable section
variable {n m : ℕ}

/-- Normalized Walsh coefficients. -/
def spec (G : Cube m → ℝ) (u : Cube m) : ℝ := walsh G u / 2 ^ m

lemma spec_l1 (G : Cube m → ℝ) : ∑ u, |spec G u| = V G := by
  unfold spec V
  rw [sum_div]
  exact sum_congr rfl fun u _ => by rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ m)]

lemma spec_l2 (G : Cube m → ℝ) : ∑ u, spec G u ^ 2 = (∑ z, G z ^ 2) / 2 ^ m := by
  unfold spec
  simp_rw [div_pow]
  rw [← sum_div, parseval_walsh]
  field_simp

/-- The damping degree. -/
def deg (β : ℝ) : ℕ := ⌈2 / √β⌉₊

section Assembly
variable {ι : Type*} [Fintype ι]
variable (f : Cube n → ℝ) (X Y : Finset (Cube n))
variable (A : ι → Cube m →ₗ[ZMod 2] Cube n) (b : ι → Cube n) (c : ι → ℝ)

/-- The pulled-back representation densities. -/
def dens (i : ι) (z : Cube m) : ℝ := density X Y (A i z + b i)

/-- The damping residual evaluated at a pulled-back density. -/
def resid (β : ℝ) (i : ι) (z : Cube m) : ℝ := (damp β (deg β)).eval (dens X Y A b i z)

/-- One term of the box expansion. -/
def piece (β : ℝ) (j : ι → ℕ) (z : Cube m) : ℝ :=
  comb f A b c z * ∏ i, ((1 - resid X Y A b β i z) * resid X Y A b β i z ^ j i)

/-- The remainder of the box expansion. -/
def remd (β : ℝ) (S : ℕ) (z : Cube m) : ℝ :=
  comb f A b c z * (1 - ∏ i, (1 - resid X Y A b β i z ^ S))

/-- The `ℓ²` scale `√(𝔼 g²)`. -/
def scale : ℝ := √((∑ z, comb f A b c z ^ 2) / 2 ^ m)

variable {X Y A b} {β : ℝ}

omit [Fintype ι] in
lemma resid_small (hβ0 : 0 < β) (hβ1 : β ≤ 1 / 2) (hd : ∀ i z, β ≤ dens X Y A b i z)
    (i : ι) (z : Cube m) : |resid X Y A b β i z| ≤ 1 / 16 := by
  have h := abs_damp_le hβ0 hβ1 (deg β) (hd i z) (density_le X Y _)
  have hc := (ceil_bounds hβ0 hβ1).1
  have he : Real.exp (-(2 * (deg β : ℝ) * √β)) ≤ Real.exp (-(4 : ℝ)) := by
    apply Real.exp_le_exp.mpr
    unfold deg
    nlinarith
  have := exp_small
  unfold resid
  linarith

lemma piece_l2 (hβ0 : 0 < β) (hβ1 : β ≤ 1 / 2) (hd : ∀ i z, β ≤ dens X Y A b i z)
    (j : ι → ℕ) :
    ∑ u, spec (piece f X Y A b c β j) u ^ 2 ≤
      (scale f A b c * ∏ i, (2 * ((1 : ℝ) / 16) ^ j i)) ^ 2 := by
  set K := ∏ i, (2 * ((1 : ℝ) / 16) ^ j i) with hK
  have hK0 : 0 ≤ K := prod_nonneg fun _ _ => by positivity
  have hp (z : Cube m) : piece f X Y A b c β j z ^ 2 ≤ comb f A b c z ^ 2 * K ^ 2 := by
    have h1 : |∏ i, ((1 - resid X Y A b β i z) * resid X Y A b β i z ^ j i)| ≤ K := by
      rw [abs_prod]
      refine Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) fun i _ => ?_
      have hs := resid_small hβ0 hβ1 hd i z
      rw [abs_mul, abs_pow]
      have h2 : |1 - resid X Y A b β i z| ≤ 2 := by
        have := abs_sub (1 : ℝ) (resid X Y A b β i z)
        rw [abs_one] at this
        linarith
      exact mul_le_mul h2 (pow_le_pow_left₀ (abs_nonneg _) hs _) (by positivity) (by norm_num)
    unfold piece
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_left (sq_le_sq' (by linarith [(abs_le.mp h1).1]) (abs_le.mp h1).2)
      (sq_nonneg _)
  rw [spec_l2, mul_pow, scale, Real.sq_sqrt (by positivity), div_mul_eq_mul_div]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  rw [sum_mul]
  exact sum_le_sum fun z _ => hp z

omit [Fintype ι] in
lemma dens_V (i : ι) : V (dens X Y A b i) ≤ 1 :=
  (V_pull_le (A i) (b i) (density X Y)).trans (V_density_le X Y)

lemma piece_l1 (hβ0 : 0 < β) (hβ1 : β ≤ 1 / 2) (j : ι → ℕ) :
    ∑ u, |spec (piece f X Y A b c β j) u| ≤
      scale f A b c * √((Fintype.card ι : ℝ) * (tbl f X Y).rank) *
        ∏ i, (((16 : ℝ) ^ deg β) ^ (j i + 1)) := by
  classical
  rw [spec_l1]
  set G0 : Cube m → ℝ := fun z => comb f A b c z * ∏ i, density X Y (A i z + b i) with hG0
  set F : ι → Cube m → ℝ := fun i z =>
    (dampQ β (deg β) * damp β (deg β) ^ j i).eval (dens X Y A b i z) with hF
  have hfun : piece f X Y A b c β j = G0 * ∏ i, F i := by
    funext z
    simp only [Pi.mul_apply, Finset.prod_apply, piece, hG0, hF, Polynomial.eval_mul,
      Polynomial.eval_pow, resid]
    rw [mul_assoc, ← prod_mul_distrib]
    congr 1
    refine prod_congr rfl fun i _ => ?_
    have h := damp_identity_eval hβ0 hβ1 (deg β) (dens X Y A b i z)
    rw [← h]
    unfold dens
    ring
  have h0 : V G0 ≤ scale f A b c * √((Fintype.card ι : ℝ) * (tbl f X Y).rank) := by
    have h := V_pullback_sq_le f X Y A b c
    have h' := Real.le_sqrt_of_sq_le h
    rw [Real.sqrt_mul (by positivity), mul_comm] at h'
    exact h'
  have hFi (i : ι) : V (F i) ≤ ((16 : ℝ) ^ deg β) ^ (j i + 1) := by
    refine (V_eval_le _ _ (dens_V i)).trans ?_
    refine (csum_mul_le _ _).trans ?_
    have hq := csum_dampQ_le hβ0 hβ1 (deg β)
    have hr := (csum_pow_le (damp β (deg β)) (j i)).trans
      (pow_le_pow_left₀ (csum_nonneg _) (csum_damp_le hβ0 hβ1 (deg β)) (j i))
    calc _ ≤ (15 : ℝ) ^ deg β * ((15 : ℝ) ^ deg β) ^ j i :=
          mul_le_mul hq hr (csum_nonneg _) (by positivity)
      _ = ((15 : ℝ) ^ deg β) ^ (j i + 1) := by ring
      _ ≤ _ := pow_le_pow_left₀ (by positivity)
          (pow_le_pow_left₀ (by norm_num) (by norm_num) _) _
  rw [hfun]
  refine (V_mul_le _ _).trans ?_
  exact mul_le_mul h0 (V_prod_le univ F _ fun i _ => hFi i) (V_nonneg _)
    (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))

lemma piece_nrm (hβ0 : 0 < β) (hβ1 : β ≤ 1 / 2) (hd : ∀ i z, β ≤ dens X Y A b i z)
    (j : ι → ℕ) :
    nrm (2 / (1 + √β / 32)) (spec (piece f X Y A b c β j)) ≤
      scale f A b c * √((Fintype.card ι : ℝ) * (tbl f X Y).rank) ^ (√β / 32) *
        ∏ i, (3 * ((1 : ℝ) / 4) ^ j i) := by
  set θ := √β / 32 with hθ
  have hs0 : 0 < √β := Real.sqrt_pos.mpr hβ0
  have hs1 : √β ≤ 1 := by nlinarith [Real.mul_self_sqrt hβ0.le]
  have hθ0 : 0 < θ := by positivity
  have hθ1 : θ ≤ 1 / 32 := by rw [hθ]; linarith
  have hh : (deg β : ℝ) * θ ≤ 3 / 32 := by
    have := (ceil_bounds hβ0 hβ1).2
    unfold deg
    rw [hθ]
    linarith
  refine (nrm_interp hθ0 (by linarith) _).trans ?_
  have K2nn : ∀ i ∈ (univ : Finset ι), (0 : ℝ) ≤ 2 * ((1 : ℝ) / 16) ^ j i :=
    fun _ _ => by positivity
  have K1nn : ∀ i ∈ (univ : Finset ι), (0 : ℝ) ≤ ((16 : ℝ) ^ deg β) ^ (j i + 1) :=
    fun _ _ => by positivity
  refine (interp_bound hθ0 (by linarith) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    (prod_nonneg K2nn) (prod_nonneg K1nn) (sum_nonneg fun _ _ => sq_nonneg _)
    (sum_nonneg fun _ _ => abs_nonneg _) (piece_l2 f c hβ0 hβ1 hd j)
    (piece_l1 f c hβ0 hβ1 j)).trans ?_
  refine mul_le_mul_of_nonneg_left ?_
    (mul_nonneg (Real.sqrt_nonneg _) (rpow_nonneg (Real.sqrt_nonneg _) _))
  rw [← Real.finsetProd_rpow _ _ K2nn, ← Real.finsetProd_rpow _ _ K1nn, ← prod_mul_distrib]
  exact Finset.prod_le_prod₀ (fun i _ => mul_nonneg (rpow_nonneg (K2nn i (mem_univ i)) _)
    (rpow_nonneg (K1nn i (mem_univ i)) _))
    fun i _ => weight_le hθ0.le (by linarith) hh (j i)

lemma decomposition [DecidableEq ι] (S : ℕ) (z : Cube m) :
    comb f A b c z =
      ∑ j : ι → Fin S, piece f X Y A b c β (fun i => (j i : ℕ)) z + remd f X Y A b c β S z := by
  unfold piece remd
  rw [← mul_sum]
  have h : ∑ j : ι → Fin S,
      ∏ i, ((1 - resid X Y A b β i z) * resid X Y A b β i z ^ (j i : ℕ)) =
      ∏ i, (1 - resid X Y A b β i z ^ S) := by
    rw [← Fintype.prod_sum (fun (i : ι) (t : Fin S) =>
      (1 - resid X Y A b β i z) * resid X Y A b β i z ^ (t : ℕ))]
    refine prod_congr rfl fun i _ => ?_
    rw [← mul_sum, Fin.sum_univ_eq_sum_range (fun t => resid X Y A b β i z ^ t) S,
      mul_neg_geom_sum]
  rw [h]
  ring

lemma remd_tendsto (hβ0 : 0 < β) (hβ1 : β ≤ 1 / 2) (hd : ∀ i z, β ≤ dens X Y A b i z)
    (u : Cube m) :
    Tendsto (fun S => spec (remd f X Y A b c β S) u) atTop (𝓝 0) := by
  have hz (z : Cube m) : Tendsto (fun S => remd f X Y A b c β S z) atTop (𝓝 0) := by
    have hE (i : ι) : Tendsto (fun S : ℕ => resid X Y A b β i z ^ S) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_abs_lt_one
        (lt_of_le_of_lt (resid_small hβ0 hβ1 hd i z) (by norm_num))
    have hprod : Tendsto (fun S : ℕ => ∏ i, (1 - resid X Y A b β i z ^ S)) atTop
        (𝓝 (∏ _i : ι, ((1 : ℝ) - 0))) :=
      tendsto_finsetProd _ fun i _ => tendsto_const_nhds.sub (hE i)
    have h3 : Tendsto (fun S : ℕ => comb f A b c z *
        (1 - ∏ i, (1 - resid X Y A b β i z ^ S))) atTop
        (𝓝 (comb f A b c z * (1 - ∏ _i : ι, ((1 : ℝ) - 0)))) :=
      (tendsto_const_nhds.sub hprod).const_mul _
    simpa [remd] using h3
  have hw : Tendsto (fun S => ∑ z, remd f X Y A b c β S z * chi u z) atTop
      (𝓝 (∑ z : Cube m, (0 : ℝ) * chi u z)) :=
    tendsto_finsetSum _ fun z _ => (hz z).mul_const _
  have h4 := hw.div_const ((2 : ℝ) ^ m)
  simpa [spec, walsh] using h4

/-- The `ℓ^{2q}` norm of the normalized spectrum of the combination. -/
theorem spec_nrm_le (hβ0 : 0 < β) (hβ1 : β ≤ 1 / 2) (hd : ∀ i z, β ≤ dens X Y A b i z) :
    nrm (2 / (1 + √β / 32)) (spec (comb f A b c)) ≤
      scale f A b c * √((Fintype.card ι : ℝ) * (tbl f X Y).rank) ^ (√β / 32) *
        4 ^ Fintype.card ι := by
  classical
  set θ := √β / 32 with hθ
  set p := 2 / (1 + θ) with hp
  set C := scale f A b c * √((Fintype.card ι : ℝ) * (tbl f X Y).rank) ^ θ with hC
  have hC0 : 0 ≤ C := mul_nonneg (Real.sqrt_nonneg _) (rpow_nonneg (Real.sqrt_nonneg _) _)
  have hs0 : 0 < √β := Real.sqrt_pos.mpr hβ0
  have hs1 : √β ≤ 1 := by nlinarith [Real.mul_self_sqrt hβ0.le]
  have hθ0 : 0 < θ := by positivity
  have hp1 : 1 ≤ p := by
    rw [hp, le_div_iff₀ (by linarith)]
    linarith
  have step (S : ℕ) : nrm p (spec (comb f A b c)) ≤
      C * 4 ^ Fintype.card ι + nrm p (spec (remd f X Y A b c β S)) := by
    have hfun : spec (comb f A b c) = fun u =>
        (∑ j : ι → Fin S, spec (piece f X Y A b c β (fun i => (j i : ℕ))) u) +
          spec (remd f X Y A b c β S) u := by
      funext u
      have hg : comb f A b c = (fun z => ∑ j ∈ (univ : Finset (ι → Fin S)),
          piece f X Y A b c β (fun i => (j i : ℕ)) z) + remd f X Y A b c β S :=
        funext (decomposition f c S)
      unfold spec
      rw [← sum_div, ← add_div]
      congr 1
      conv_lhs => rw [hg]
      rw [walsh_add, walsh_sum]
    rw [hfun]
    refine (nrm_add_le hp1 _ _).trans (add_le_add ?_ le_rfl)
    refine (nrm_sum_le hp1 _ _).trans ?_
    calc _ ≤ ∑ j : ι → Fin S, C * ∏ i, (3 * ((1 : ℝ) / 4) ^ (j i : ℕ)) :=
          sum_le_sum fun j _ => piece_nrm f c hβ0 hβ1 hd _
      _ = C * (∑ t : Fin S, 3 * ((1 : ℝ) / 4) ^ (t : ℕ)) ^ Fintype.card ι := by
          rw [← mul_sum, ← Fintype.prod_sum (fun (_ : ι) (t : Fin S) =>
            3 * ((1 : ℝ) / 4) ^ (t : ℕ)), prod_const, card_univ]
      _ ≤ C * 4 ^ Fintype.card ι :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀
            (sum_nonneg fun _ _ => by positivity) (weight_sum S) _) hC0
  have hlim : Tendsto (fun S => C * 4 ^ Fintype.card ι +
      nrm p (spec (remd f X Y A b c β S))) atTop (𝓝 (C * 4 ^ Fintype.card ι + 0)) :=
    tendsto_const_nhds.add (nrm_tendsto_zero (by linarith) _
      fun u => remd_tendsto f c hβ0 hβ1 hd u)
  rw [add_zero] at hlim
  exact ge_of_tendsto' hlim step

end Assembly

lemma spectralLaw_eq (g : Cube m → ℝ) (u : Cube m) :
    spectralLaw g u = spec g u ^ 2 / ∑ v, spec g v ^ 2 := by
  unfold spectralLaw spec
  simp_rw [div_pow]
  rw [← sum_div]
  field_simp

lemma walsh_sq_pos {g : Cube m → ℝ} (hg : g ≠ 0) : 0 < ∑ u, walsh g u ^ 2 := by
  rw [parseval_walsh]
  obtain ⟨x, hx⟩ := Function.ne_iff.mp hg
  exact mul_pos (by positivity)
    (sum_pos' (fun _ _ => sq_nonneg _) ⟨x, mem_univ _, sq_pos_of_ne_zero hx⟩)

lemma spectralLaw_nonneg (g : Cube m → ℝ) (u : Cube m) : 0 ≤ spectralLaw g u :=
  div_nonneg (sq_nonneg _) (sum_nonneg fun _ _ => sq_nonneg _)

lemma spectralLaw_sum {g : Cube m → ℝ} (hg : g ≠ 0) : ∑ u, spectralLaw g u = 1 := by
  unfold spectralLaw
  rw [← sum_div, div_self (walsh_sq_pos hg).ne']

/-- **Theorem 13.** Rényi entropy of the squared Walsh law of any nonzero real combination of
`l` affine pullbacks of `f`, under the representation floor. -/
theorem renyi_affine_pullbacks {ι : Type*} [Fintype ι] (f : Cube n → ℝ)
    (X Y : Finset (Cube n)) {δ : ℝ} (hδ : 0 < δ) (h1 : δ ≤ 1)
    (floor : ∀ z, δ * 2 ^ n ≤ ((X.filter fun x => x + z ∈ Y).card : ℝ))
    (A : ι → Cube m →ₗ[ZMod 2] Cube n) (b : ι → Cube n) (c : ι → ℝ)
    (g : Cube m → ℝ) (hg : ∀ z, g z = ∑ i, c i * f (A i z + b i)) (hne : g ≠ 0) :
    let β := min δ (1 / 2)
    let θ := √β / 32
    let q := 1 / (1 + θ)
    let r := (tbl f X Y).rank
    let l := Fintype.card ι
    spectralEntropy g ≤ renyi q (spectralLaw g) ∧
      renyi q (spectralLaw g) ≤ Real.logb 2 (l * r) + 512 * l / √δ := by
  intro β θ q r l
  have hgc : g = comb f A b c := funext hg
  have hβ0 : 0 < β := lt_min hδ (by norm_num)
  have hβ1 : β ≤ 1 / 2 := min_le_right _ _
  have hβδ : β ≤ δ := min_le_left _ _
  have hs0 : 0 < √β := Real.sqrt_pos.mpr hβ0
  have hs1 : √β ≤ 1 := by nlinarith [Real.mul_self_sqrt hβ0.le]
  have hθ0 : 0 < θ := by positivity
  have hθ1 : θ ≤ 1 / 32 := by show √β / 32 ≤ 1 / 32; linarith
  have hq0 : 0 < q := by positivity
  have hq1 : q < 1 := by
    show 1 / (1 + θ) < 1
    rw [div_lt_one (by linarith)]
    linarith
  have hsum := spectralLaw_sum hne
  have hnn := spectralLaw_nonneg g
  refine ⟨shannon_le_renyi (spectralLaw g) hnn hsum hq0 hq1, ?_⟩
  -- positivity of `l` and `r`
  have hl : 1 ≤ l := by
    by_contra hl
    have he : IsEmpty ι := Fintype.card_eq_zero_iff.mp (by omega)
    exact hne (funext fun z => by rw [hg z]; simp)
  have hf : f ≠ 0 := by
    rintro rfl
    exact hne (funext fun z => by rw [hg z]; simp)
  have hr : 1 ≤ r := (spectral_entropy_rank f hf X Y hδ h1 floor).1
  have hlr : (1 : ℝ) ≤ (l : ℝ) * r := by
    have h1' : (1 : ℝ) ≤ l := by exact_mod_cast hl
    have h2' : (1 : ℝ) ≤ r := by exact_mod_cast hr
    nlinarith
  -- the norm bound
  have hd : ∀ i z, β ≤ dens X Y A b i z := fun i z => hβδ.trans (density_ge X Y floor _)
  have hN := spec_nrm_le f c hβ0 hβ1 hd
  rw [← hgc] at hN
  set p := 2 / (1 + θ) with hp
  set T := scale f A b c with hT
  set B := √((l : ℝ) * r) ^ θ * 4 ^ l with hB
  have hp0 : 0 < p := by positivity
  have hpq : 2 * q = p := by show 2 * (1 / (1 + θ)) = 2 / (1 + θ); ring
  have hB1 : 1 ≤ B := by
    have h1' : (1 : ℝ) ≤ √((l : ℝ) * r) ^ θ :=
      Real.one_le_rpow (by rw [Real.one_le_sqrt]; exact hlr) hθ0.le
    have h2' : (1 : ℝ) ≤ 4 ^ l := one_le_pow₀ (by norm_num)
    exact one_le_mul_of_one_le_of_one_le h1' h2'
  have hSig : ∑ v, spec g v ^ 2 = T ^ 2 := by
    rw [spec_l2, hT, scale, Real.sq_sqrt (by positivity), hgc]
  have hTpos : 0 < T := by
    have h := walsh_sq_pos hne
    have h2 : 0 < ∑ v, spec g v ^ 2 := by
      unfold spec
      simp_rw [div_pow]
      rw [← sum_div]
      positivity
    rw [hSig] at h2
    exact lt_of_le_of_ne (Real.sqrt_nonneg _) fun h0 => by rw [← h0] at h2; simp at h2
  have hterm (u : Cube m) : spectralLaw g u ^ q = |spec g u| ^ p / T ^ p := by
    rw [spectralLaw_eq, hSig, Real.div_rpow (sq_nonneg _) (sq_nonneg _), ← sq_abs,
      ← Real.rpow_natCast, ← Real.rpow_mul (abs_nonneg _), ← Real.rpow_natCast,
      ← Real.rpow_mul hTpos.le]
    push_cast
    rw [hpq]
  have hpow : ∑ u, |spec g u| ^ p ≤ (T * B) ^ p := by
    have hN' : nrm p (spec g) ≤ T * B := by rw [hB, ← mul_assoc]; exact hN
    have h0 : 0 ≤ ∑ u, |spec g u| ^ p := sum_nonneg fun _ _ => rpow_nonneg (abs_nonneg _) _
    have h := Real.rpow_le_rpow (nrm_nonneg p (spec g)) hN' hp0.le
    unfold nrm at h
    rwa [← Real.rpow_mul h0, one_div, inv_mul_cancel₀ hp0.ne', Real.rpow_one] at h
  have hle : ∑ u, spectralLaw g u ^ q ≤ B ^ p := by
    simp_rw [hterm]
    rw [← sum_div, div_le_iff₀ (Real.rpow_pos_of_pos hTpos _), mul_comm,
      ← Real.mul_rpow hTpos.le (by linarith)]
    exact hpow
  have hpos : 0 < ∑ u, spectralLaw g u ^ q := by
    have hge : ∑ u, spectralLaw g u ≤ ∑ u, spectralLaw g u ^ q :=
      sum_le_sum fun u _ => by
        have hu1 : spectralLaw g u ≤ 1 := by
          rw [← hsum]
          exact single_le_sum (fun v _ => hnn v) (mem_univ u)
        have := Real.rpow_le_rpow_of_exponent_ge' (hnn u) hu1 hq0.le hq1.le
        rwa [Real.rpow_one] at this
    linarith
  have hlog : Real.logb 2 (∑ u, spectralLaw g u ^ q) ≤
      p * (θ * (Real.logb 2 ((l : ℝ) * r) / 2) + 2 * l) := by
    refine (Real.logb_le_logb_of_le one_lt_two hpos hle).trans (le_of_eq ?_)
    have hsq : 0 < √((l : ℝ) * r) := Real.sqrt_pos.mpr (by linarith)
    rw [Real.logb_rpow_eq_mul_logb_of_pos (by linarith), hB,
      Real.logb_mul (Real.rpow_pos_of_pos hsq _).ne' (by positivity),
      Real.logb_rpow_eq_mul_logb_of_pos hsq, Real.logb_pow]
    have e1 : Real.logb 2 (√((l : ℝ) * r)) = Real.logb 2 ((l : ℝ) * r) / 2 := by
      unfold Real.logb
      rw [Real.log_sqrt (by linarith)]
      ring
    have e2 : Real.logb 2 4 = 2 := by
      rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.logb_pow,
        Real.logb_self_eq_one one_lt_two]
      norm_num
    rw [e1, e2]
    ring
  -- final arithmetic
  have hsδ : 0 < √δ := Real.sqrt_pos.mpr hδ
  have hδβ : √δ ≤ 4 * √β := by
    have h16 : δ ≤ 16 * β := by
      rcases min_choice δ (1 / 2) with h | h
      · show δ ≤ 16 * min δ (1 / 2); rw [h]; linarith
      · show δ ≤ 16 * min δ (1 / 2); rw [h]; linarith
    calc √δ ≤ √(16 * β) := Real.sqrt_le_sqrt h16
      _ = 4 * √β := by
        rw [Real.sqrt_mul (by norm_num), show (16 : ℝ) = 4 ^ 2 by norm_num,
          Real.sqrt_sq (by norm_num)]
  have h1q : 1 - q = θ / (1 + θ) := by
    show 1 - 1 / (1 + θ) = θ / (1 + θ)
    field_simp
    ring
  have h1q0 : 0 < 1 - q := by linarith
  unfold renyi
  rw [div_le_iff₀ h1q0]
  refine hlog.trans ?_
  rw [h1q, hp]
  have hθpos : 0 < 1 + θ := by linarith
  have hl0 : (0 : ℝ) ≤ l := Nat.cast_nonneg l
  have key : 4 * (l : ℝ) ≤ 512 * l / √δ * θ := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hsδ]
    show 4 * (l : ℝ) * √δ ≤ 512 * l * (√β / 32)
    nlinarith
  have e : (Real.logb 2 ((l : ℝ) * r) + 512 * l / √δ) * (θ / (1 + θ)) =
      ((Real.logb 2 ((l : ℝ) * r) + 512 * l / √δ) * θ) / (1 + θ) := by ring
  have e' : 2 / (1 + θ) * (θ * (Real.logb 2 ((l : ℝ) * r) / 2) + 2 * l) =
      (2 * (θ * (Real.logb 2 ((l : ℝ) * r) / 2) + 2 * l)) / (1 + θ) := by ring
  rw [e, e', div_le_div_iff_of_pos_right hθpos]
  nlinarith

#print axioms spec_nrm_le
#print axioms renyi_affine_pullbacks
end
end AffineCoverRank.Renyi
