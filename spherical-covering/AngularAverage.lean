module

public import AngularMean
public import Mathlib.Logic.Equiv.Fintype

/-!
# Permutation averaging under the regular orthant law

A zero diagonal leaves just one orbit of ordered pairs in the expectation
of a linear deformation. Consequently only the sum of its entries matters.
-/

@[expose] public section

namespace SphericalCovering.AngularLoss

open Finset MeasureTheory

noncomputable section

variable {n : ℕ} {K d a ε : ℝ} {D : Operator (Fin n)}

private theorem regular_perm_right (d a K : ℝ) (σ : Equiv.Perm (Fin n))
    (f : (Fin n → ℝ) → ℝ) :
    let τ := density (gram (0 : Operator (Fin n)) d a) K
    (∫ x, f (fun i => x (σ i)) * τ x ∂orthant (Fin n)) =
      ∫ x, f x * τ x ∂orthant (Fin n) := by
  simpa only [mul_comm (density (gram (0 : Operator (Fin n)) d a) K _)]
    using regular_density_perm d a K σ f

private theorem expand_row (D : Operator (Fin n)) (x : Fin n → ℝ) (i : Fin n) :
    D x i = ∑ j, D (Pi.single j 1) i * x j := by
  have h : x = ∑ j, x j • (Pi.single j 1 : Fin n → ℝ) := by
    funext k
    simp [Pi.single_apply]
  conv_lhs => rw [h, map_sum, Finset.sum_apply]
  exact sum_congr rfl fun j _ => by rw [map_smul, Pi.smul_apply, smul_eq_mul, mul_comm]

/-- The representative `(p,q)` can be any ordered pair of distinct indices.
No symmetry of `D` itself is required. -/
theorem regular_offdiag_average (d a K : ℝ)
    (hdiag : ∀ i, D (Pi.single i 1) i = 0)
    {F : (Fin n → ℝ) → Fin n → ℝ}
    (hF : ∀ (σ : Equiv.Perm (Fin n)) x, 0 ≤ x → ∀ i, F (fun j => x (σ j)) i = F x (σ i))
    (hi : ∀ i j, Integrable (fun x => F x i * x j *
      density (gram (0 : Operator (Fin n)) d a) K x) (orthant (Fin n)))
    {p q : Fin n} (hpq : p ≠ q) :
    let τ := density (gram (0 : Operator (Fin n)) d a) K
    Integrable (fun x => (∑ i, F x i * D x i) * τ x) (orthant (Fin n)) ∧
    (∫ x, (∑ i, F x i * D x i) * τ x ∂orthant (Fin n)) =
      (∑ i, D 1 i) * ∫ x, F x p * x q * τ x ∂orthant (Fin n) := by
  let τ := density (gram (0 : Operator (Fin n)) d a) K
  let M := fun i j => ∫ x, F x i * x j * τ x ∂orthant (Fin n)
  have horbit (i j : Fin n) (hij : i ≠ j) : M i j = M p q := by
    obtain ⟨σ, hs⟩ := Equiv.Perm.exists_extending_pair ![p,q] ![i,j]
      (by intro r s; fin_cases r <;> fin_cases s <;> simp [hpq, hpq.symm])
      (by intro r s; fin_cases r <;> fin_cases s <;> simp [hij, hij.symm])
    have h₀ : σ p = i := hs 0
    have h₁ : σ q = j := hs 1
    refine Eq.trans ?_ (regular_perm_right d a K σ (fun x => F x p * x q))
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem (μ := volume)
      (measurableSet_Ici (a := (0 : Fin n → ℝ)))] with x hx
    rw [hF σ x hx, h₀, h₁]
  let A := fun i j => D (Pi.single j 1) i
  let f := fun i j x => A i j * (F x i * x j * τ x)
  have he (x) : (∑ i, F x i * D x i) * τ x = ∑ i, ∑ j, f i j x := by
    rw [Finset.sum_mul]
    refine sum_congr rfl fun i _ => ?_
    rw [expand_row D x i, Finset.mul_sum, Finset.sum_mul]
    exact sum_congr rfl fun j _ => by unfold f A; ring
  have hf (i j) : Integrable (f i j) (orthant (Fin n)) := (hi i j).const_mul _
  have hg (i) := integrable_finsetSum univ fun j _ => hf i j
  change Integrable (fun x => (∑ i, F x i * D x i) * τ x) (orthant (Fin n)) ∧
    (∫ x, (∑ i, F x i * D x i) * τ x ∂orthant (Fin n)) = (∑ i, D 1 i) * M p q
  simp only [he]
  refine ⟨integrable_finsetSum univ fun i _ => hg i, ?_⟩
  rw [integral_finsetSum _ (fun i _ => hg i), Finset.sum_mul]
  refine sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ (fun j _ => hf i j), expand_row D 1 i, Finset.sum_mul]
  refine sum_congr rfl fun j _ => ?_
  unfold f
  rw [integral_const_mul, Pi.one_apply, mul_one]
  change A i j * M i j = A i j * M p q
  by_cases hij : i = j
  · subst j; simp [A, hdiag]
  · rw [horbit i j hij]

/-- Equipartition and exchangeability give a uniform regular second moment. -/
theorem regular_coordinate_second (hM : Signed (gram (0 : Operator (Fin n)) d a) K)
    (hn : 0 < (n : ℝ)) (hK : 0 < K) (hd : 0 < d) (ha : 0 ≤ a) (i : Fin n) :
    let τ := density (gram (0 : Operator (Fin n)) d a) K
    Integrable (fun x => x i ^ 2 * τ x) (orthant (Fin n)) ∧
    (∫ x, x i ^ 2 * τ x ∂orthant (Fin n)) ≤ K/d := by
  let τ := density (gram (0 : Operator (Fin n)) d a) K
  let Q := gramQuadratic (0 : Operator (Fin n)) d a
  have h := density_law hM (gram_continuous 0 d a) hK (by simpa using hn) LinearMap.id
  have hi (j : Fin n) : Integrable (fun x => x j ^ 2 * τ x) (orthant (Fin n)) := by
    refine h.second.mono' (((continuous_apply j).pow 2).mul h.cont).aestronglyMeasurable ?_
    filter_upwards with x
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) (h.pos x).le)]
    exact mul_le_mul_of_nonneg_right (single_le_sum (f := fun k => x k ^ 2)
      (fun k _ => sq_nonneg _) (mem_univ j)) (h.pos x).le
  have hQ : Integrable (fun x => Q x * τ x) (orthant (Fin n)) := by
    simpa only [one_mul] using (orthant_radial_moment hM hn hK
      (F := fun _ => 1) measurable_const (fun _ => zero_le_one) (fun _ _ _ => rfl)
      (by simpa only [one_mul] using h.finite)).1
  have he (j : Fin n) : (∫ x, x j ^ 2 * τ x ∂orthant (Fin n)) =
      ∫ x, x i ^ 2 * τ x ∂orthant (Fin n) := by
    simpa only [Equiv.swap_apply_left] using
      regular_perm_right d a K (Equiv.swap i j) (fun x => x i ^ 2)
  have hb (x : Fin n → ℝ) : d * (∑ j, x j ^ 2) ≤ Q x := by
    have hq : Q x = d * (∑ j, x j ^ 2) + a * (∑ j, x j)^2 := by
      unfold Q gramQuadratic
      rw [show a * (∑ j, x j)^2 = (a * ∑ j, x j) * ∑ j, x j by ring,
        Finset.mul_sum, Finset.mul_sum, ← sum_add_distrib]
      exact sum_congr rfl fun j _ => by simp only [gram, LinearMap.zero_apply, Pi.zero_apply]; ring
    exact hq.symm ▸ le_add_of_nonneg_right (mul_nonneg ha (sq_nonneg _))
  have hm := integral_mono ((integrable_finsetSum univ (fun j _ => hi j)).const_mul d)
    hQ (fun x => by
      rw [← Finset.sum_mul, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (hb x) (h.pos x).le)
  rw [integral_const_mul, integral_finsetSum univ (fun j _ => hi j)] at hm
  have hv : (∫ x, Q x * τ x ∂orthant (Fin n)) = n * K := orthant_equipartition hM hn hK
  simp only [he, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, hv] at hm
  refine ⟨hi i, (le_div_iff₀ hd).mpr (le_of_mul_le_mul_left ?_ hn)⟩
  rwa [mul_comm _ d, mul_left_comm]

private theorem pair_of_dimension (hn : 1 < (n : ℝ)) : ∃ i j : Fin n, i ≠ j := by
  have hn' : 1 < n := by exact_mod_cast hn
  exact ⟨⟨0, by omega⟩, ⟨1, hn'⟩, by simp⟩

/-- Cost of the regular equivariant term in the change of arguments. -/
theorem regular_average_bound (hM : Signed (gram (0 : Operator (Fin n)) d a) K)
    (hn : 1 < (n : ℝ)) (hK : 0 < K) (hd : 0 < d) (ha : 0 ≤ a)
    (hdiag : ∀ i, D (Pi.single i 1) i = 0) (hU : 0 ≤ ∑ i, D 1 i)
    {F : (Fin n → ℝ) → Fin n → ℝ} (hm : ∀ i, Measurable (fun x => F x i))
    (hF : ∀ (σ : Equiv.Perm (Fin n)) x, 0 ≤ x → ∀ i, F (fun j => x (σ j)) i = F x (σ i))
    (hb : ∀ x, 0 ≤ x → ∀ i, |F x i| ≤ ε) :
    let τ := density (gram (0 : Operator (Fin n)) d a) K
    Integrable (fun x => (∑ i, F x i * D x i) * τ x) (orthant (Fin n)) ∧
    |∫ x, (∑ i, F x i * D x i) * τ x ∂orthant (Fin n)| ≤
      Real.sqrt (K/d) * ε * ∑ i, D 1 i := by
  obtain ⟨p, q, hpq⟩ := pair_of_dimension hn
  have hn' := zero_lt_one.trans hn
  let τ := density (gram (0 : Operator (Fin n)) d a) K
  let c := Real.sqrt (K/d)
  have hc : 0 < c := Real.sqrt_pos.mpr (div_pos hK hd)
  have hc₂ : c^2 = K/d := Real.sq_sqrt (div_pos hK hd).le
  have h := density_law hM (gram_continuous 0 d a) hK (by simpa using hn') D
  have he : 0 ≤ ε := (abs_nonneg _).trans (hb 0 le_rfl p)
  have hi (j) := (angularW_coordinate_mean hM hn' hK j).1
  have hbound (i j : Fin n) : ∀ᵐ x ∂orthant (Fin n),
      |F x i * x j * τ x| ≤ ε * (τ x * x j) := by
    filter_upwards [ae_restrict_mem (μ := volume)
      (measurableSet_Ici (a := (0 : Fin n → ℝ)))] with x hx
    rw [abs_mul, abs_mul, abs_of_nonneg (hx j), abs_of_pos (h.pos x), mul_assoc, mul_comm (x j)]
    exact mul_le_mul_of_nonneg_right (hb x hx i) (mul_nonneg (h.pos x).le (hx j))
  have hij (i j) : Integrable (fun x => F x i * x j * τ x) (orthant (Fin n)) := by
    refine ((hi j).const_mul ε).mono'
      (((hm i).mul (measurable_pi_apply j)).mul h.cont.measurable).aestronglyMeasurable ?_
    simpa only [Real.norm_eq_abs] using hbound i j
  obtain ⟨hint, havg⟩ := regular_offdiag_average d a K hdiag hF hij hpq
  obtain ⟨hi₂, hv₂⟩ := regular_coordinate_second hM hn' hK hd ha q
  have hq := integral_mono ((hi q).const_mul (2*c)) ((h.finite.const_mul (c^2)).add hi₂)
    (fun x => by
      change 2*c * (τ x * x q) ≤ c^2 * τ x + x q ^ 2 * τ x
      linarith only [mul_nonneg (sq_nonneg (c - x q)) (show 0 ≤ τ x from (h.pos x).le)])
  simp only [Pi.add_apply] at hq
  rw [integral_const_mul, integral_add (h.finite.const_mul _) hi₂, integral_const_mul, h.prob] at hq
  have hm₁ : (∫ x, τ x * x q ∂orthant (Fin n)) ≤ c := by
    apply le_of_mul_le_mul_left _ hc
    linarith only [hq, hv₂, hc₂]
  have hoff := (abs_integral_le_integral_abs.trans
    (integral_mono_ae (hij p q).abs ((hi q).const_mul ε) (hbound p q)))
  rw [integral_const_mul] at hoff
  refine ⟨hint, ?_⟩
  rw [havg, abs_mul, abs_of_nonneg hU, mul_comm (∑ i, D 1 i), mul_comm _ ε]
  exact mul_le_mul_of_nonneg_right (hoff.trans (mul_le_mul_of_nonneg_left hm₁ he)) hU

/-- Applying the off-diagonal identity with `F x i = L x * x i` gives
a nonnegative mean, even though the quadratic form itself can have either
sign. This costs only a second moment, not a fourth moment. -/
theorem regular_weighted_quadratic (hM : Signed (gram (0 : Operator (Fin n)) d a) K)
    (hn : 1 < (n : ℝ)) (hK : 0 < K) (hd : 0 < d) (ha : 0 ≤ a)
    (hdiag : ∀ i, D (Pi.single i 1) i = 0) (hU : 0 ≤ ∑ i, D 1 i)
    {L : (Fin n → ℝ) → ℝ} {C : ℝ} (hm : Measurable L)
    (hL : ∀ (σ : Equiv.Perm (Fin n)) x, 0 ≤ x → L (fun j => x (σ j)) = L x)
    (hb : ∀ x, 0 ≤ x → 0 ≤ L x ∧ L x ≤ C) :
    let τ := density (gram (0 : Operator (Fin n)) d a) K
    let H := fun x => (∑ i, x i * D x i) / (2*K)
    Integrable (fun x => L x * H x * τ x) (orthant (Fin n)) ∧
    0 ≤ (∫ x, L x * H x * τ x ∂orthant (Fin n)) ∧
    (∫ x, L x * H x * τ x ∂orthant (Fin n)) ≤ C * (∑ i, D 1 i) / (2*d) := by
  obtain ⟨p, q, hpq⟩ := pair_of_dimension hn
  have hn' := zero_lt_one.trans hn
  let τ := density (gram (0 : Operator (Fin n)) d a) K
  let F := fun x i => L x * x i
  let W := fun i j x => F x i * x j * τ x
  let B := fun i j (x : Fin n → ℝ) => C/2 * (x i ^ 2 * τ x + x j ^ 2 * τ x)
  have h := density_law hM (gram_continuous 0 d a) hK (by simpa using hn') D
  have hC : 0 ≤ C := (hb 0 le_rfl).1.trans (hb 0 le_rfl).2
  have hs := regular_coordinate_second hM hn' hK hd ha
  have hi (i j) : Integrable (B i j) (orthant (Fin n)) :=
    (((hs i).1).add (hs j).1).const_mul _
  have hw (i j) : ∀ᵐ x ∂orthant (Fin n), 0 ≤ W i j x ∧ W i j x ≤ B i j x := by
    filter_upwards [ae_restrict_mem (μ := volume)
      (measurableSet_Ici (a := (0 : Fin n → ℝ)))] with x hx
    have ht : 0 ≤ τ x := (h.pos x).le
    have hxij := mul_nonneg (hx i) (hx j)
    unfold W B F
    constructor
    · exact mul_nonneg (mul_nonneg (mul_nonneg (hb x hx).1 (hx i)) (hx j)) ht
    · have h₁ := mul_le_mul_of_nonneg_right (hb x hx).2 (mul_nonneg hxij ht)
      have h₂ := mul_nonneg (sq_nonneg (x i - x j)) (mul_nonneg hC ht)
      linarith only [h₁, h₂]
  have hij (i j) : Integrable (W i j) (orthant (Fin n)) := by
    refine (hi i j).mono'
      ((((hm.mul (measurable_pi_apply i)).mul (measurable_pi_apply j)).mul
        h.cont.measurable).aestronglyMeasurable) ?_
    filter_upwards [hw i j] with x hx
    rw [Real.norm_eq_abs, abs_of_nonneg hx.1]
    exact hx.2
  have hF (σ : Equiv.Perm (Fin n)) (x) (hx : 0 ≤ x) (i) :
      F (fun j => x (σ j)) i = F x (σ i) := by unfold F; rw [hL σ x hx]
  obtain ⟨hint, havg⟩ := regular_offdiag_average d a K hdiag hF hij hpq
  have hpos : 0 ≤ ∫ x, W p q x ∂orthant (Fin n) :=
    integral_nonneg_of_ae ((hw p q).mono fun _ hx => hx.1)
  have hbound : (∫ x, W p q x ∂orthant (Fin n)) ≤ C * (K/d) := by
    refine (integral_mono_ae (hij p q) (hi p q) ((hw p q).mono fun _ hx => hx.2)).trans ?_
    unfold B
    rw [integral_const_mul, integral_add (hs p).1 (hs q).1]
    exact (mul_le_mul_of_nonneg_left (add_le_add (hs p).2 (hs q).2)
      (show 0 ≤ C/2 by positivity)).trans_eq (by ring)
  have he (x : Fin n → ℝ) : L x * ((∑ i, x i * D x i) / (2*K)) * τ x =
      ((∑ i, F x i * D x i) * τ x) / (2*K) := by
    rw [← mul_div_assoc, div_mul_eq_mul_div, Finset.mul_sum]
    simp only [F, mul_assoc]
  unfold τ at he
  simp only [he, integral_div, havg]
  refine ⟨hint.div_const _, div_nonneg (mul_nonneg hU hpos) (by positivity), ?_⟩
  exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hbound hU)
    (by positivity : 0 ≤ 2*K)).trans_eq (by field_simp)

/-- The two estimates for the regular part of the log-likelihood term,
with `H` the uncentered deformation divided by `2K`. -/
theorem regular_tilt_bounds (hM : Signed (gram (0 : Operator (Fin n)) d a) K)
    (hn : 1 < (n : ℝ)) (hK : 0 < K) (hd : 0 < d) (ha : 0 ≤ a)
    (hdiag : ∀ i, D (Pi.single i 1) i = 0) (hU : 0 ≤ ∑ i, D 1 i)
    {L : (Fin n → ℝ) → ℝ} (hm : Measurable L)
    (hL : ∀ (σ : Equiv.Perm (Fin n)) x, 0 ≤ x → L (fun j => x (σ j)) = L x)
    (hb : ∀ x, 0 ≤ x → 0 ≤ L x ∧ L x ≤ 2*n*ε) :
    let τ := density (gram (0 : Operator (Fin n)) d a) K
    let H := fun x => (∑ i, x i * D x i) / (2*K)
    0 ≤ (∫ x, H x * τ x ∂orthant (Fin n)) ∧
    (∫ x, L x * H x * τ x ∂orthant (Fin n)) ≤ n * ε * (∑ i, D 1 i) / d := by
  have h₁ := regular_weighted_quadratic hM hn hK hd ha hdiag hU
    (L := fun _ => 1) (C := 1) measurable_const (fun _ _ _ => rfl)
    (fun _ _ => ⟨zero_le_one, le_rfl⟩)
  refine ⟨by simpa only [one_mul] using h₁.2.1, ?_⟩
  exact (regular_weighted_quadratic hM hn hK hd ha hdiag hU hm hL hb).2.2.trans_eq
    (by field_simp)

end

end SphericalCovering.AngularLoss
