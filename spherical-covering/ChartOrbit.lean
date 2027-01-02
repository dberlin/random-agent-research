module

public import ChartGaussian
public import Mathlib.Logic.Equiv.Fintype

@[expose] public section

namespace SphericalCovering.ChartGaussian

open MeasureTheory Module Finset Real
open scoped RealInnerProductSpace

noncomputable section

variable {n : ℕ} {u : ℝ}

abbrev Law (n : ℕ) := ((Fin n → ℝ) → ℝ) → ℝ

def SymmetricLaw (M : Law n) : Prop :=
  ∀ (σ : Equiv.Perm (Fin n)) (f : (Fin n → ℝ) → ℝ),
    M (fun x => f (fun i => x (σ i))) = M f

def pairMoment (M : Law n) (i j k l : Fin n) := M fun x => x i * x j * (x k * x l)

def m22 (M : Law n) (a : Fin 4 ↪ Fin n) := pairMoment M (a 0) (a 1) (a 0) (a 1)

def m211 (M : Law n) (a : Fin 4 ↪ Fin n) := pairMoment M (a 0) (a 1) (a 0) (a 2)

def m1111 (M : Law n) (a : Fin 4 ↪ Fin n) := pairMoment M (a 0) (a 1) (a 2) (a 3)

def orbitE (M : Law n) (a : Fin 4 ↪ Fin n) := m22 M a - 2 * m211 M a + m1111 M a

def orbitL (M : Law n) (a : Fin 4 ↪ Fin n) :=
  orbitE M a + (n - 2 : ℝ) * (m211 M a - m1111 M a)

private def δ (i j : Fin n) : ℝ := if j = i then 1 else 0

private theorem fourth_kernel {M : Law n} (hM : SymmetricLaw M) (a : Fin 4 ↪ Fin n)
    {i j k l : Fin n} (hij : i ≠ j) (hkl : k ≠ l) :
    pairMoment M i j k l = orbitE M a * (δ i k * δ j l + δ i l * δ j k) +
      (m211 M a - m1111 M a) * (δ i k + δ i l + δ j k + δ j l) + m1111 M a := by
  have two (p q : Fin n) (hpq : p ≠ q) : pairMoment M p q p q = m22 M a := by
    obtain ⟨σ, hs⟩ := Equiv.Perm.exists_extending_pair (fun t : Fin 2 => a (Fin.castLE (by decide) t))
      ![p,q] (a.injective.comp (Fin.castLE_injective (by decide))) (by
        intro r s; fin_cases r <;> fin_cases s <;> simp [hpq, hpq.symm])
    have h₀ : σ (a 0) = p := hs 0
    have h₁ : σ (a 1) = q := hs 1
    unfold m22 pairMoment
    rw [← hM σ (fun x => x (a 0) * x (a 1) * (x (a 0) * x (a 1)))]
    simp only [h₀, h₁]
  have three (p q r : Fin n) (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) :
      pairMoment M p q p r = m211 M a := by
    obtain ⟨σ, hs⟩ := Equiv.Perm.exists_extending_pair (fun t : Fin 3 => a (Fin.castLE (by decide) t))
      ![p,q,r] (a.injective.comp (Fin.castLE_injective (by decide))) (by
        intro s t; fin_cases s <;> fin_cases t <;>
          simp [hpq, hpr, hqr, hpq.symm, hpr.symm, hqr.symm])
    have h₀ : σ (a 0) = p := hs 0
    have h₁ : σ (a 1) = q := hs 1
    have h₂ : σ (a 2) = r := hs 2
    unfold m211 pairMoment
    rw [← hM σ (fun x => x (a 0) * x (a 1) * (x (a 0) * x (a 2)))]
    simp only [h₀, h₁, h₂]
  have left (p q r s : Fin n) : pairMoment M p q r s = pairMoment M q p r s := by
    unfold pairMoment; congr 1; funext; ring
  have right (p q r s : Fin n) : pairMoment M p q r s = pairMoment M p q s r := by
    unfold pairMoment; congr 1; funext; ring
  unfold orbitE δ
  by_cases hki : k = i
  · subst k
    by_cases hlj : l = j
    · subst l; rw [two i j hij]; simp [hij, hij.symm]; ring
    rw [three i j l hij hkl (Ne.symm hlj)]; simp [hkl.symm, hij, hlj]
  by_cases hli : l = i
  · subst l
    rw [right]
    by_cases hkj : k = j
    · subst k; rw [two i j hij]; simp [hij, hij.symm]; ring
    rw [three i j k hij (Ne.symm hki) (Ne.symm hkj)]; simp [hki, hij, hkj]
  by_cases hkj : k = j
  · subst k
    rw [left, three j i l hij.symm hkl (Ne.symm hli)]; simp [hki, hli, hkl.symm]
  by_cases hlj : l = j
  · subst l
    rw [left, right, three j i k hij.symm (Ne.symm hkj) (Ne.symm hki)]; simp [hki, hli, hkj]
  simp only [hki, hli, hkj, hlj, ite_false, mul_zero, add_zero, zero_add]
  obtain ⟨σ, hs⟩ := Equiv.Perm.exists_extending_pair a ![i,j,k,l] a.injective (by
    intro s t; fin_cases s <;> fin_cases t <;>
      simp [hij, hkl, hki, hli, hkj, hlj, hij.symm, hkl.symm, (Ne.symm hki), (Ne.symm hli), (Ne.symm hkj), (Ne.symm hlj)])
  unfold m1111 pairMoment
  rw [← hM σ (fun x => x (a 0) * x (a 1) * (x (a 2) * x (a 3)))]
  simp [hs]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  (b : Basis (Fin n) ℝ E)

def Z (u : ℝ) (i j : Fin n) := Y b u i j / epsilon b u

def rowZ (u : ℝ) (i : Fin n) := ∑ j, Z b u i j

def chi (u : ℝ) := √((∑ i, rowZ b u i ^ 2) / (n - 2 : ℝ))

theorem Z_symm (u : ℝ) (i j : Fin n) : Z b u i j = Z b u j i := by
  unfold Z Y
  rw [real_inner_comm]
  simp only [eq_comm (a := i)]

theorem Z_sq_sum (he : 0 < epsilon b u) : (∑ i, ∑ j, Z b u i j ^ 2) = 2 := by
  have h : epsilon b u ^ 2 = (∑ i, ∑ j, Y b u i j ^ 2) / 2 := by
    exact Real.sq_sqrt (div_nonneg (sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _)
      (by norm_num))
  simp only [Z, div_pow, ← sum_div]
  apply (div_eq_iff (pow_ne_zero 2 he.ne')).mpr
  rw [h]; ring

private theorem contract {M : Law n} (hM : SymmetricLaw M) (a : Fin 4 ↪ Fin n)
    (hb : ∀ i, ‖b i‖ = 1) (hz : (∑ i, ∑ j, Z b u i j) = 0)
    (i j : Fin n) :
    (∑ k, ∑ l, Z b u i j * Z b u k l * pairMoment M i j k l) =
      2 * orbitE M a * (Z b u i j)^2 +
      2 * (m211 M a - m1111 M a) * (Z b u i j * rowZ b u i + Z b u i j * rowZ b u j) := by
  have hd (p : Fin n) : Z b u p p = 0 := by simp [Z, Y, hb]
  by_cases hij : i = j
  · simp [hij, hd]
  have hc (p : Fin n) : (∑ k, Z b u k p) = rowZ b u p :=
    sum_congr rfl fun k _ => Z_symm b u k p
  let A := Z b u i j * orbitE M a
  let B := Z b u i j * (m211 M a - m1111 M a)
  let C := Z b u i j * m1111 M a
  have h (k l : Fin n) :
      Z b u i j * Z b u k l * pairMoment M i j k l =
        A * (Z b u k l * δ i k * δ j l + Z b u k l * δ j k * δ i l) +
        B * (Z b u k l * δ i k + Z b u k l * δ i l +
             Z b u k l * δ j k + Z b u k l * δ j l) + C * Z b u k l := by
    by_cases hkl : k = l
    · simp [hkl, hd]
    rw [fourth_kernel hM a hij hkl]
    unfold A B C; ring
  simp only [h, sum_add_distrib, ← mul_sum, ← sum_mul]
  simp only [δ, mul_ite, mul_one, mul_zero, sum_ite_eq', mem_univ, ite_true,
    hc, hz, add_zero]
  unfold A B rowZ
  rw [Z_symm b u j i]
  ring

/-- The contraction with the fourth moment tensor of any permutation-invariant law. -/
theorem orbit_contraction {M : Law n} (hM : SymmetricLaw M) (a : Fin 4 ↪ Fin n)
    (hb : ∀ i, ‖b i‖ = 1) (hu : u = parameter b) (he : 0 < epsilon b u) :
    (∑ i, ∑ j, ∑ k, ∑ l, Z b u i j * Z b u k l * pairMoment M i j k l) / 4 =
      orbitE M a * (1 - chi b u ^ 2) + orbitL M a * chi b u ^ 2 := by
  have hn : 4 ≤ n := by simpa using Fintype.card_le_of_embedding a
  have hn' : (2 : ℝ) < n := by exact_mod_cast (show 2 < n by omega)
  have hz : (∑ i, ∑ j, Z b u i j) = 0 := by
    simp only [Z, ← sum_div, Y_sum b (by omega) hu, zero_div]
  have hχ : chi b u ^ 2 = (∑ i, rowZ b u i ^ 2) / (n - 2 : ℝ) :=
    Real.sq_sqrt (div_nonneg (sum_nonneg fun _ _ => sq_nonneg _) (sub_nonneg.mpr hn'.le))
  have hr : (∑ i, ∑ j, Z b u i j * rowZ b u i) = ∑ i, rowZ b u i ^ 2 := by
    simp only [← sum_mul, sq, rowZ]
  have hc : (∑ i, ∑ j, Z b u i j * rowZ b u j) = ∑ i, rowZ b u i ^ 2 := by
    rw [sum_comm, ← hr]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [Z_symm b u j i]
  simp only [contract b hM a hb hz, sum_add_distrib, ← mul_sum, Z_sq_sum b he, hr, hc,
    orbitL, hχ]
  have := sub_ne_zero.mpr hn'.ne'
  field_simp
  ring

/-- A density relative to any base measure; the constant density recovers ordinary expectation. -/
def weightedLaw (μ : Measure (Fin n → ℝ)) (d : (Fin n → ℝ) → ℝ) : Law n :=
  fun f => (∫ x, f x * d x ∂μ) / (∫ x, d x ∂μ)

theorem orbit_second_moment {μ : Measure (Fin n → ℝ)} {d : (Fin n → ℝ) → ℝ}
    (hs : SymmetricLaw (weightedLaw μ d))
    (hi : ∀ i j k l : Fin n, Integrable (fun x => x i * x j * (x k * x l) * d x) μ)
    (a : Fin 4 ↪ Fin n) (hb : ∀ i, ‖b i‖ = 1) (hu : u = parameter b) (he : 0 < epsilon b u) :
    weightedLaw μ d (fun x => V b u x ^ 2) =
      orbitE (weightedLaw μ d) a * (1 - chi b u ^ 2) +
        orbitL (weightedLaw μ d) a * chi b u ^ 2 := by
  rw [← orbit_contraction b hs a hb hu he]
  let f := fun (i j k l : Fin n) (x : Fin n → ℝ) =>
    Z b u i j * Z b u k l * (x i * x j * (x k * x l) * d x)
  have hf (i j k l : Fin n) : Integrable (f i j k l) μ :=
    (hi i j k l).const_mul _
  have hv (x : Fin n → ℝ) :
      V b u x ^ 2 * d x = (∑ i, ∑ j, ∑ k, ∑ l, f i j k l x) / 4 := by
    have h : V b u x = (∑ i, ∑ j, Z b u i j * (x i * x j)) / 2 := by
      simp only [V, Z, div_mul_eq_mul_div, ← sum_div]
      ring
    rw [h, div_pow, sq, div_mul_eq_mul_div]
    norm_num
    simp only [sum_mul]
    simp only [mul_sum, sum_mul]
    apply sum_congr rfl; intro i _
    apply sum_congr rfl; intro j _
    apply sum_congr rfl; intro k _
    apply sum_congr rfl; intro l _
    unfold f; ring
  have hk (i j k : Fin n) := integrable_finsetSum univ (fun l _ => hf i j k l)
  have hj (i j : Fin n) := integrable_finsetSum univ (fun k _ => hk i j k)
  have hi' (i : Fin n) := integrable_finsetSum univ (fun j _ => hj i j)
  unfold pairMoment weightedLaw
  simp_rw [hv]
  rw [integral_div, integral_finsetSum _ (fun i _ => hi' i)]
  simp_rw [integral_finsetSum _ (fun j _ => hj _ j),
    integral_finsetSum _ (fun k _ => hk _ _ k), integral_finsetSum _ (fun l _ => hf _ _ _ l)]
  simp only [f, integral_const_mul, ← mul_div_assoc, ← sum_div]
  ring

theorem symmetric_mean {s : Set (Fin n → ℝ)}
    (hs : ∀ (σ : Equiv.Perm (Fin n)) (x : Fin n → ℝ), (fun i => x (σ i)) ∈ s ↔ x ∈ s) :
    SymmetricLaw (mean u s) := by
  intro σ f
  let T := MeasurableEquiv.piCongrLeft (fun _ => ℝ) σ.symm
  have ht (x : Fin n → ℝ) (r : Fin n) : T x r = x (σ r) := by
    simp [T, MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply]
  have he : T ⁻¹' s = s := by
    ext x
    rw [Set.mem_preimage, show T x = fun i => x (σ i) from funext (ht x)]
    exact hs σ x
  have hq (x : Fin n → ℝ) : regularForm n u (T x) = regularForm n u x := by
    simp only [regularForm, ht, Equiv.sum_comp σ (fun i => x i ^ 2), Equiv.sum_comp σ x]
  have hp : MeasurePreserving T volume volume :=
    volume_measurePreserving_piCongrLeft (fun _ => ℝ) σ.symm
  unfold mean
  rw [← hp.setIntegral_preimage_emb T.measurableEmbedding
    (fun x => f x * density (regularForm n u) x) s, he]
  simp only [density, hq]
  simp only [show ∀ x, T x = fun i => x (σ i) from fun x => funext (ht x)]

theorem quartic_integrable (hn : 1 < n) (hu : 1 ≤ u) (hun : u < n)
    (i j k l : Fin n) : Integrable (fun x : Fin n → ℝ =>
      x i * x j * (x k * x l) * density (regularForm n u) x) := by
  obtain ⟨c, hc, hQ⟩ := regular_coercive hn hu hun
  let S := fun x : Fin n → ℝ => ∑ t, x t ^ 2
  have hS (x : Fin n → ℝ) : 0 ≤ S x := sum_nonneg fun _ _ => sq_nonneg _
  have h := power_integrable (by unfold regularForm; fun_prop) hc hQ (f := S)
    (by unfold S; fun_prop) zero_le_one (fun x => by rw [abs_of_nonneg (hS x), one_mul]) 2
  refine h.mono' (Continuous.aestronglyMeasurable (by unfold density regularForm; fun_prop))
    (Filter.Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (show 0 < density (regularForm n u) x from exp_pos _),
    abs_mul, sq]
  exact mul_le_mul_of_nonneg_right (mul_le_mul (pair_bound i j x) (pair_bound k l x)
    (abs_nonneg _) (hS x)) (exp_pos _).le

theorem moment_two (a : Fin 4 ↪ Fin n) (hb : ∀ i, ‖b i‖ = 1)
    (hp : u = parameter b) (hu : 1 ≤ u) (hun : u < n) (he : 0 < epsilon b u)
    {s : Set (Fin n → ℝ)}
    (hs : ∀ (σ : Equiv.Perm (Fin n)) (x : Fin n → ℝ), (fun i => x (σ i)) ∈ s ↔ x ∈ s) :
    moment b u s 2 =
      orbitE (mean u s) a * (1 - chi b u ^ 2) + orbitL (mean u s) a * chi b u ^ 2 := by
  have hn : 4 ≤ n := by simpa using Fintype.card_le_of_embedding a
  exact orbit_second_moment b (μ := volume.restrict s) (d := density (regularForm n u))
    (symmetric_mean hs) (fun i j k l => (quartic_integrable (by omega) hu hun i j k l).integrableOn)
    a hb hp he

theorem positive_moment_two (a : Fin 4 ↪ Fin n) (hb : ∀ i, ‖b i‖ = 1)
    (hp : u = parameter b) (hu : 1 ≤ u) (hun : u < n) (he : 0 < epsilon b u) :
    moment b u (positiveCone n) 2 =
      orbitE (mean u (positiveCone n)) a * (1 - chi b u ^ 2) +
        orbitL (mean u (positiveCone n)) a * chi b u ^ 2 :=
  moment_two b a hb hp hu hun he positive_perm

theorem single_moment_two (a : Fin 4 ↪ Fin n) (hb : ∀ i, ‖b i‖ = 1)
    (hp : u = parameter b) (hu : 1 ≤ u) (hun : u < n) (he : 0 < epsilon b u) :
    moment b u (singleCone n) 2 =
      orbitE (mean u (singleCone n)) a * (1 - chi b u ^ 2) +
        orbitL (mean u (singleCone n)) a * chi b u ^ 2 :=
  moment_two b a hb hp hu hun he single_perm

end

end SphericalCovering.ChartGaussian
