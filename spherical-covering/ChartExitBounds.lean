module

public import ChartRaised
public import ChartConcentration

@[expose] public section

namespace SphericalCovering.ChartGaussian.Exit

open Finset Module Real Graph ChartConcentration
open scoped RealInnerProductSpace
noncomputable section

variable {n : ℕ} {A : Fin n → Fin n → ℝ}

def ge (n : ℕ) (χ : ℝ) := min 1
  (√((1 - χ^2) * (n - 3 : ℝ) / (n - 1 : ℝ)) + χ * √(2 / (n : ℝ)))

def Dstar (R M B θ g : ℝ) := R * min (√(θ * B)) g - M

def Lstar (R M B θ : ℝ) := M + (1 - M) * B - R * B * √(2 * (1 - θ) * (1 - B))

def capBound (s D : ℝ) := s * (max D 0)^2 /
  ((1 - s) * (1 + max D 0)^2 + s * (max D 0)^2)

private def ip (H G : Fin n → Fin n → ℝ) := ∑ i, ∑ j, H i j * G i j

private def residual (H : Fin n → Fin n → ℝ) (v : Fin n → ℝ) (i j : Fin n) :=
  if i = j then 0 else H i j - (v i + v j)

private theorem ip_comm (H G : Fin n → Fin n → ℝ) : ip H G = ip G H := by
  simp only [ip, mul_comm]

private theorem ip_res {H : Fin n → Fin n → ℝ} (hs : ∀ i j, H i j = H j i)
    (hd : ∀ i, H i i = 0) (G : Fin n → Fin n → ℝ) (v : Fin n → ℝ) :
    ip H (residual G v) = ip H G - 2 * ∑ i, Graph.r H i * v i := by
  have he (i j) : H i j * residual G v i j = H i j * G i j -
      (H i j * v i + H i j * v j) := by
    by_cases h : i = j
    · simp [h, hd]
    · simp only [residual, ite_eq_right h]; ring
  have hc : (∑ i, ∑ j, H i j * v j) = ∑ i, ∑ j, H i j * v i := by
    rw [sum_comm]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [hs j i]
  simp only [ip, he, sum_sub_distrib, sum_add_distrib, hc, ← sum_mul, Graph.r]
  ring

private theorem res_rows (H : Fin n → Fin n → ℝ) (hd : ∀ i, H i i = 0)
    (v : Fin n → ℝ) (hv : ∀ i, (n - 2 : ℝ) * v i + (∑ j, v j) = Graph.r H i) (i) :
    Graph.r (residual H v) i = 0 := by
  have he (j) : residual H v i j = H i j - (v i + v j) + (if i = j then 2 * v i else 0) := by
    by_cases hij : i = j
    · simp [hij, residual, hd]; ring
    · simp [hij, residual]
  unfold Graph.r
  simp only [he, sum_add_distrib, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul, sum_ite_eq, mem_univ, ite_true]
  have e := hv i
  unfold Graph.r at e
  linarith only [e]

private theorem res_symm {H : Fin n → Fin n → ℝ} (hs : ∀ i j, H i j = H j i)
    (v : Fin n → ℝ) (i j : Fin n) : residual H v i j = residual H v j i := by
  unfold residual
  by_cases hij : i = j
  · simp [hij]
  · simp only [ite_eq_right hij, ite_eq_right (Ne.symm hij), hs i j, add_comm]

private theorem res_orth {H : Fin n → Fin n → ℝ} {v : Fin n → ℝ}
    (hs : ∀ i j, H i j = H j i) (hr : ∀ i, Graph.r (residual H v) i = 0)
    (G : Fin n → Fin n → ℝ) (w : Fin n → ℝ) :
    ip (residual H v) (residual G w) = ip (residual H v) G := by
  rw [ip_res (res_symm hs v) (by simp [residual])]
  simp [hr]

private def edge (a b i j : Fin n) : ℝ :=
  (if j = b then if i = a then 1 else 0 else 0) + (if j = a then if i = b then 1 else 0 else 0)

private theorem edge_symm (a b i j : Fin n) : edge a b i j = edge a b j i := by
  unfold edge; split_ifs <;> norm_num

private theorem edge_diag {a b : Fin n} (hab : a ≠ b) (i) : edge a b i i = 0 := by
  unfold edge; split_ifs <;> norm_num; grind

private theorem edge_row (a b i : Fin n) : Graph.r (edge a b) i =
    (if i = a then 1 else 0) + (if i = b then 1 else 0) := by
  simp [Graph.r, edge, sum_add_distrib]

private theorem ip_edge {H : Fin n → Fin n → ℝ} (hs : ∀ i j, H i j = H j i) (a b : Fin n) :
    ip H (edge a b) = 2 * H a b := by
  simp only [ip, edge, mul_add, mul_ite, mul_one, mul_zero, sum_add_distrib,
    sum_ite_eq', mem_univ, ite_true]
  rw [hs b a]; ring

private theorem edge_projector (hn : (2 : ℝ) < n) {a b : Fin n} (hab : a ≠ b) :
    ∃ v, ip (residual (edge a b) v) (residual (edge a b) v) = 2 * ((n - 3 : ℝ)/(n - 1 : ℝ)) := by
  have hn2 := sub_pos.mpr hn
  have hn1 : 0 < (n : ℝ) - 1 := by linarith
  let v := fun i => (Graph.r (edge a b) i - 1 / (n - 1 : ℝ)) / (n - 2 : ℝ)
  have hv : (∑ i, v i) = 1 / (n - 1 : ℝ) := by
    simp only [v, edge_row, ← sum_div, sum_sub_distrib, sum_add_distrib, sum_ite_eq', mem_univ,
      ite_true, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp; ring
  have hr := res_rows _ (edge_diag hab) v (fun i => by rw [hv]; unfold v; field_simp; ring)
  refine ⟨v, ?_⟩
  rw [res_orth (edge_symm a b) hr, ip_edge (res_symm (edge_symm a b) v)]
  simp [residual, hab, v, edge_row, Ne.symm hab, edge]
  field_simp; ring

private theorem row_pair (hn : (2 : ℝ) < n) (hz : (∑ i, Graph.r A i) = 0)
    {a b : Fin n} (hab : a ≠ b) (χ : ℝ) (hχ : 0 ≤ χ)
    (hq : χ ^ 2 = (∑ i, Graph.r A i ^ 2) / (n - 2 : ℝ)) :
    |Graph.r A a / (n - 2 : ℝ) + Graph.r A b / (n - 2 : ℝ)| ≤ χ * √(2 / (n : ℝ)) := by
  have hn2 := sub_pos.mpr hn
  have hn0 : (0 : ℝ) < n := by linarith
  let w := fun i => Graph.r (edge a b) i - 2 / (n : ℝ)
  have he : (∑ i, Graph.r A i * w i) = Graph.r A a + Graph.r A b := by
    simp only [w, edge_row, mul_sub, mul_add, sum_sub_distrib, ← sum_mul, hz, sum_add_distrib,
      mul_ite, mul_zero, mul_one, sum_ite_eq', mem_univ, ite_true, zero_mul, sub_zero]
  have hw : (∑ i, w i ^ 2) = 2 * (n - 2 : ℝ) / n := by
    have ee (i : Fin n) : w i ^ 2 = (if i = a then 1 - 4 / (n : ℝ) else 0) +
        (if i = b then 1 - 4 / (n : ℝ) else 0) + (2 / (n : ℝ)) ^ 2 := by
      by_cases h : i = a
      · simp [h, w, edge_row, hab]; ring
      · simp only [w, edge_row, ite_eq_right h]; split <;> ring
    simp only [ee, sum_add_distrib, sum_ite_eq', mem_univ, ite_true, sum_const, card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    field_simp; ring
  have e := sum_mul_sq_le_sq_mul_sq univ (Graph.r A) w
  rw [he, hw] at e
  apply le_of_sq_le_sq _ (mul_nonneg hχ (sqrt_nonneg _))
  rw [sq_abs, ← add_div, div_pow, mul_pow, hq, sq_sqrt (by positivity), div_le_iff₀ (by positivity)]
  exact e.trans (le_of_eq (by field_simp))

/-- The two projector diagonals are `2/n` and `(n-3)/(n-1)`. -/
theorem entry_le (hn : 3 ≤ n) (h : Normalized A) (hz : (∑ i, Graph.r A i) = 0)
    {χ : ℝ} (hχ : 0 ≤ χ) (hq : χ ^ 2 = (∑ i, Graph.r A i ^ 2) / (n - 2 : ℝ))
    (a b : Fin n) : |A a b| ≤ ge n χ := by
  have hn3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hn2 : (2 : ℝ) < n := by linarith
  have h2 := sub_pos.mpr hn2
  apply le_min
  · apply le_of_sq_le_sq _ zero_le_one
    rw [sq_abs, one_pow]
    exact (single_le_sum (f := fun j => A a j ^ 2) (fun _ _ => sq_nonneg _) (mem_univ b)).trans
      (h.d_le_one a)
  by_cases hab : a = b
  · rw [hab, h.diag, abs_zero]; positivity
  let v := fun i => Graph.r A i / (n - 2 : ℝ)
  have hv : ∑ i, v i = 0 := by simp only [v, ← sum_div, hz, zero_div]
  have hr := res_rows A h.diag v (fun i => by rw [hv, add_zero]; unfold v; field_simp)
  have he : ip (residual A v) (residual A v) = 2 * (1 - χ ^ 2) := by
    rw [res_orth h.symm hr, ip_comm, ip_res h.symm h.diag, hq]
    have e : ip A A = 2 := by simpa only [ip, ← sq] using h.norm
    rw [e]
    simp only [v, mul_div_assoc', ← sq, ← sum_div]; ring
  have hc : 0 ≤ 1 - χ^2 := by
    have : 0 ≤ ip (residual A v) (residual A v) := by simp only [ip, ← sq]; positivity
    linarith
  obtain ⟨w,hw⟩ := edge_projector hn2 hab
  have cs : ip (residual A v) (residual (edge a b) w) ^ 2 ≤
      ip (residual A v) (residual A v) * ip (residual (edge a b) w) (residual (edge a b) w) := by
    simpa only [ip, Fintype.sum_prod_type, ← sq] using sum_mul_sq_le_sq_mul_sq
      (univ : Finset (Fin n × Fin n)) (fun p => residual A v p.1 p.2)
      (fun p => residual (edge a b) w p.1 p.2)
  rw [he, hw, res_orth h.symm hr, ip_edge (res_symm h.symm v)] at cs
  have e : |residual A v a b| ≤ √((1 - χ^2) * (n - 3 : ℝ) / (n - 1 : ℝ)) := by
    rw [Real.le_sqrt (abs_nonneg _) (div_nonneg (mul_nonneg hc (sub_nonneg.mpr hn3))
      (by linarith)), sq_abs]
    simp only [div_eq_mul_inv] at cs ⊢
    linarith only [cs]
  rw [show A a b = residual A v a b + (v a + v b) by simp [residual, hab]]
  exact (abs_add_le _ _).trans (add_le_add e (row_pair hn2 hz hab χ hχ hq))

def B₀ (x : Fin n → ℝ) := ∑ i, x i^2

structure Face (i : Fin n) (x : Fin n → ℝ) : Prop where
  nonneg : ∀ j, 0 ≤ x j
  sum : (∑ j, x j) = 1
  opposite : x i = 0

variable {i : Fin n} {x : Fin n → ℝ}

theorem Face.range (h : Face i x) : B₀ x ∈ Set.Icc (0 : ℝ) 1 := by
  refine ⟨sum_nonneg fun _ _ => sq_nonneg _, ?_⟩
  simpa only [h.sum, one_pow, B₀] using sum_sq_le_sq_sum_of_nonneg (s := univ)
    (f := x) (fun j _ => h.nonneg j)

theorem Face.fourth (h : Face i x) : B₀ x ^ 3 ≤ ∑ j, x j ^ 4 := by
  let B := B₀ x
  have hb : 0 ≤ B := h.range.1
  have he (j) : 0 ≤ x j ^ 4 - 3 * B^2 * x j^2 + 2 * B^3 * x j := by
    have := mul_nonneg (mul_nonneg (h.nonneg j) (sq_nonneg (x j - B)))
      (add_nonneg (h.nonneg j) (by positivity : 0 ≤ 2*B))
    linarith only [this]
  have e := sum_nonneg (s := univ) fun j _ => he j
  simp only [sum_add_distrib, sum_sub_distrib, ← mul_sum, h.sum] at e
  unfold B B₀ at e
  unfold B₀
  linarith only [e]

theorem incident (hx : Face i x) {g : ℝ} (hg : ∀ j, |A i j| ≤ g) :
    (∑ j, A i j * x j) ≤ min (√(d A i * B₀ x)) g := by
  apply le_min
  · apply (le_abs_self _).trans
    rw [Real.le_sqrt (abs_nonneg _) (mul_nonneg (d_nonneg A i) hx.range.1), sq_abs]
    exact sum_mul_sq_le_sq_mul_sq univ (A i) x
  · have e := sum_le_sum (s := univ) fun j _ =>
      mul_le_mul_of_nonneg_right ((le_abs_self _).trans (hg j)) (hx.nonneg j)
    simpa only [← mul_sum, hx.sum, mul_one] using e

private theorem minor_norm (h : Normalized A) (i : Fin n) :
    (∑ j ∈ univ.erase i, ∑ k ∈ univ.erase i, A j k ^ 2) = 2 * (1 - d A i) := by
  have row (j : Fin n) : (∑ k ∈ univ.erase i, A j k ^ 2) = d A j - A i j ^ 2 := by
    rw [h.symm i j, eq_sub_iff_add_eq]
    exact sum_erase_add _ _ (mem_univ i)
  simp only [row, sum_sub_distrib, h.diag, zero_pow (by decide : 2 ≠ 0), sub_zero]
  linarith only [h.sum_d, sum_erase_add _ (d A) (mem_univ i)]

theorem remaining (h : Normalized A) (hx : Face i x) :
    (∑ j, ∑ k, A j k * (x j * x k)) ≤ B₀ x * √(2 * (1 - d A i) * (1 - B₀ x)) := by
  let s := univ.erase i
  let f := fun j k => if j = k then (0 : ℝ) else x j * x k
  have eq : (∑ j ∈ s, ∑ k ∈ s, A j k * f j k) = ∑ j, ∑ k, A j k * (x j * x k) := by
    have he (j k) : A j k * f j k = A j k * (x j * x k) := by
      by_cases hjk : j = k
      · simp [hjk, h.diag]
      · simp [f, hjk]
    simp only [he]
    have es (j) := sum_erase_add univ (fun k => A j k * (x j * x k)) (mem_univ i)
    have et := sum_erase_add univ (fun j => ∑ k, A j k * (x j * x k)) (mem_univ i)
    simp only [hx.opposite, zero_mul, mul_zero, sum_const_zero, add_zero] at es et
    simp only [s, es, et]
  have hf : (∑ j ∈ s, ∑ k ∈ s, f j k ^ 2) ≤ B₀ x ^ 2 * (1 - B₀ x) := by
    have he (j k) : f j k ^ 2 = x j^2 * x k^2 - (if j = k then x j^4 else 0) := by
      by_cases h : j = k
      · simp [h, f]; ring
      · simp [h, f, mul_pow]
    have h₂ : (∑ j ∈ s, x j ^ 2) = B₀ x := by
      simp [hx.opposite, s, B₀]
    have h₄ : (∑ j ∈ s, x j ^ 4) = ∑ j, x j ^ 4 := by
      simp [hx.opposite, s]
    have row (j) (hj : j ∈ s) : (∑ k ∈ s, f j k^2) = x j^2 * B₀ x - x j^4 := by
      simp only [he, sum_sub_distrib, ← mul_sum, h₂, sum_ite_eq, hj, ite_true]
    rw [sum_congr rfl row, sum_sub_distrib, ← sum_mul, h₂, h₄]
    linarith only [hx.fourth]
  have cs : (∑ j ∈ s, ∑ k ∈ s, A j k * f j k)^2 ≤
      (∑ j ∈ s, ∑ k ∈ s, A j k ^ 2) * ∑ j ∈ s, ∑ k ∈ s, f j k ^ 2 := by
    simpa only [sum_product] using sum_mul_sq_le_sq_mul_sq (s ×ˢ s)
      (fun p => A p.1 p.2) (fun p => f p.1 p.2)
  rw [eq, show (∑ j ∈ s, ∑ k ∈ s, A j k ^ 2) = _ from minor_norm h i] at cs
  have ht := sub_nonneg.mpr (h.d_le_one i)
  have hb := sub_nonneg.mpr hx.range.2
  apply le_of_sq_le_sq _ (mul_nonneg hx.range.1 (sqrt_nonneg _))
  rw [mul_pow, sq_sqrt (by positivity)]
  exact cs.trans ((mul_le_mul_of_nonneg_left hf (by positivity : 0 ≤ 2 * (1 - d A i))).trans
    (le_of_eq (by ring)))

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  (b : Basis (Fin n) ℝ E) {M R g s : ℝ}

def cosine (i : Fin n) (x : Fin n → ℝ) := ⟪b i, b.equivFun.symm x⟫ / ‖b.equivFun.symm x‖

theorem ge_bound (hn : 3 ≤ n) (hb : ∀ j, ‖b j‖ = 1)
    (he : 0 < epsilon b (parameter b)) (i j : Fin n) :
    |Z b (parameter b) i j| ≤ ge n (chi b (parameter b)) := by
  have hz : (∑ i, Graph.r (Z b (parameter b)) i) = 0 := by
    simp only [Graph.r, Z, ← sum_div, Y_sum b (by omega) rfl, zero_div]
  refine entry_le hn (Z_normalized b hb he) hz (sqrt_nonneg _) ?_ i j
  have hn2 : 0 < (n : ℝ) - 2 := sub_pos.mpr (by exact_mod_cast (show 2 < n by omega))
  exact sq_sqrt (div_nonneg (sum_nonneg fun _ _ => sq_nonneg _) hn2.le)

theorem incident_bound (hn : 3 ≤ n) (hb : ∀ j, ‖b j‖ = 1) (hx : Face i x)
    (he : 0 < epsilon b (parameter b)) (hR : epsilon b (parameter b) ≤ R)
    (hM : M ≤ (parameter b - 1) / (n - 1 : ℝ)) (hg : ge n (chi b (parameter b)) ≤ g) :
    -⟪b i, b.equivFun.symm x⟫ ≤ Dstar R M (B₀ x) (d (Z b (parameter b)) i) g := by
  let u := parameter b
  let a := (u - 1) / (n - 1 : ℝ)
  have eq (j) : epsilon b u * (Z b u i j * x j) = a * x j - x j * ⟪b i, b j⟫ := by
    by_cases hij : i = j
    · simp [← hij, hx.opposite]
    · rw [Z, ← mul_assoc, mul_div_cancel₀ _ (show epsilon b u ≠ 0 from he.ne'), Y,
        ite_eq_right hij]
      unfold a; ring
  have eq' : epsilon b u * (∑ j, Z b u i j * x j) = a - ⟪b i, b.equivFun.symm x⟫ := by
    rw [mul_sum, Basis.equivFun_symm_apply, inner_sum]
    simp only [eq, sum_sub_distrib, ← mul_sum, hx.sum, mul_one, real_inner_smul_right]
  have h₁ := incident hx (fun j => (ge_bound b hn hb he i j).trans hg)
  have h₀ := (abs_nonneg _).trans ((ge_bound b hn hb he i i).trans hg)
  have e := (mul_le_mul_of_nonneg_left h₁ he.le).trans (mul_le_mul_of_nonneg_right hR
    (le_min (sqrt_nonneg _) h₀))
  rw [eq'] at e
  change M ≤ a at hM
  unfold Dstar
  linarith only [hM, e]

theorem norm_bound (hb : ∀ j, ‖b j‖ = 1) (hx : Face i x)
    (he : 0 < epsilon b (parameter b)) (hR : epsilon b (parameter b) ≤ R)
    (hM : M ≤ (parameter b - 1) / (n - 1 : ℝ)) :
    Lstar R M (B₀ x) (d (Z b (parameter b)) i) ≤ basisForm b x := by
  have e := remaining (Z_normalized b hb he) hx
  have eq : epsilon b (parameter b) * (∑ j, ∑ k, Z b (parameter b) j k * (x j * x k)) =
      regularForm n (parameter b) x - basisForm b x := by
    rw [← form_difference]
    simp only [mul_sum, Z, ← mul_assoc, mul_div_cancel₀ _ he.ne']
  have h := (mul_le_mul_of_nonneg_left e he.le).trans
    (mul_le_mul_of_nonneg_right hR (mul_nonneg hx.range.1 (sqrt_nonneg _)))
  rw [eq, regularForm, hx.sum, one_pow, mul_one] at h
  unfold Lstar B₀
  have hm := mul_nonneg (sub_nonneg.mpr hM) (sub_nonneg.mpr hx.range.2)
  unfold B₀ at h hm
  linarith only [hm, h]

variable {t : Fin n → ℝ}

theorem cap_projection (ax : Axis b t (1 - s)) (hs : 0 < s) (hs' : s < 1)
    (hb : ∀ j, ‖b j‖ = 1) (hx : Face i x) (hu : 0 < -⟪b i, b.equivFun.symm x⟫) :
    1 - s + (-⟪b i, b.equivFun.symm x⟫ + (1 - s))^2 / s ≤ basisForm b x := by
  let u := -⟪b i, b.equivFun.symm x⟫
  let c := u + (1 - s)
  let e := b.equivFun (b i)
  have hc : 0 < c := add_pos hu (sub_pos.mpr hs')
  have hi : 1 ≤ height t e := by
    simpa [height, e, Basis.equivFun_apply, Finsupp.single_apply] using ax.lower i
  have hw : 1 ≤ height t x := by
    rw [← hx.sum]
    exact sum_le_sum fun j _ => le_mul_of_one_le_left (hx.nonneg _) (ax.lower j)
  have hh : c + s ≤ height t (c • e + s • x) := by
    have hadd : height t (c • e + s • x) = c * height t e + s * height t x := by
      simp only [height, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add, sum_add_distrib, mul_sum]
      exact congrArg₂ (· + ·) (sum_congr rfl fun j _ => by ring) (sum_congr rfl fun j _ => by ring)
    rw [hadd]
    exact add_le_add (le_mul_of_one_le_right hc.le hi) (le_mul_of_one_le_right hs.le hw)
  have h := (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (add_pos hc hs).le hh 2)
    (sub_nonneg.mpr hs'.le)).trans (sub_nonneg.mp (ax.nonneg (c • e + s • x)))
  unfold e at h
  rw [basisForm, map_add, map_smul, map_smul, LinearEquiv.symm_apply_apply, norm_add_sq_real,
    real_inner_smul_left, real_inner_smul_right, norm_smul, norm_smul, hb, Real.norm_eq_abs,
    Real.norm_eq_abs, abs_of_pos hc, abs_of_pos hs] at h
  rw [← le_sub_iff_add_le', div_le_iff₀ hs, basisForm]
  apply le_of_mul_le_mul_left _ hs
  unfold c u at h
  linarith only [h]

private theorem den_pos {D : ℝ} (hs : 0 ≤ s) (hs' : s < 1) :
    0 < (1 - s) * (1 + max D 0)^2 + s * (max D 0)^2 := by
  have := sub_pos.mpr hs'
  have : 0 ≤ max D 0 := le_max_right _ _
  positivity

theorem capBound_mono {s' D D' : ℝ} (hs : 0 ≤ s) (hss : s ≤ s') (hs' : s' < 1)
    (hd : D ≤ D') : capBound s D ≤ capBound s' D' := by
  let u := max D 0
  let v := max D' 0
  have hu : 0 ≤ u := le_max_right _ _
  have hv : u ≤ v := max_le_max hd le_rfl
  have he : (u * (1 + v)) ^ 2 ≤ (v * (1 + u)) ^ 2 := by
    have : 0 ≤ v := hu.trans hv
    exact pow_le_pow_left₀ (by positivity) (by linarith) _
  have hm : s * (1 - s') ≤ s' * (1 - s) := by linarith
  have h := mul_le_mul hm he (sq_nonneg _) (mul_nonneg (hs.trans hss) (by linarith))
  unfold capBound
  rw [div_le_div_iff₀ (den_pos hs (hss.trans_lt hs')) (den_pos (hs.trans hss) hs')]
  unfold u v at h
  linarith only [h]

theorem neg_sq_of_cap (ax : Axis b t (1 - s)) (hs : 0 < s) (hs' : s < 1)
    (hb : ∀ j, ‖b j‖ = 1) (hx : Face i x) {D : ℝ} (hD : -⟪b i, b.equivFun.symm x⟫ ≤ D) :
    (max (-cosine b i x) 0)^2 ≤ capBound s D := by
  apply le_trans _ (capBound_mono hs.le le_rfl hs' hD)
  let w := b.equivFun.symm x
  let u := -⟪b i, w⟫
  have hw : 0 < ‖w‖ := by
    apply norm_pos_iff.mpr
    intro e
    have h0 : x = 0 := b.equivFun.symm.injective (e.trans (map_zero _).symm)
    have h := hx.sum
    simp [h0] at h
  rw [cosine, ← neg_div]
  change max (u / ‖w‖) 0 ^ 2 ≤ capBound s u
  rcases le_or_gt u 0 with hu | hu
  · rw [max_eq_right (div_nonpos_of_nonpos_of_nonneg hu hw.le), zero_pow (by decide : 2 ≠ 0)]
    exact div_nonneg (mul_nonneg hs.le (sq_nonneg _)) (den_pos hs.le hs').le
  have hp : 1 - s + (u + (1 - s))^2 / s ≤ ‖w‖^2 := cap_projection b ax hs hs' hb hx hu
  rw [← le_sub_iff_add_le', div_le_iff₀ hs] at hp
  rw [max_eq_left (div_pos hu hw).le, div_pow, capBound,
    div_le_div_iff₀ (sq_pos_of_pos hw) (den_pos hs.le hs'), max_eq_left hu.le]
  have h : (1-s)*(1+u)^2 + s*u^2 ≤ s*‖w‖^2 := by linarith only [hp]
  linarith only [mul_le_mul_of_nonneg_left h (sq_nonneg u)]

theorem neg_sq_of_norm {D L : ℝ} (hD : -⟪b i, b.equivFun.symm x⟫ ≤ D)
    (hL : L ≤ basisForm b x) (hl : 0 < L) :
    (max (-cosine b i x) 0)^2 ≤ (max D 0)^2 / L := by
  let w := b.equivFun.symm x
  have hw : 0 < ‖w‖ := lt_of_le_of_ne (norm_nonneg _) (by
    intro h
    have h' : 0 < ‖w‖^2 := hl.trans_le hL
    rw [← h] at h'
    norm_num at h')
  have hmax : max (-cosine b i x) 0 ≤ max D 0 / ‖w‖ := by
    rw [cosine, ← neg_div]
    exact max_le (div_le_div_of_nonneg_right (hD.trans (le_max_left _ _)) hw.le)
      (div_nonneg (le_max_right _ _) hw.le)
  apply (pow_le_pow_left₀ (le_max_right _ _) hmax 2).trans
  rw [div_pow]
  exact div_le_div_of_nonneg_left (sq_nonneg _) hl hL

/-- The actual radius and average off-diagonal Gram entry can be replaced by
any upper and lower bounds, respectively. The two tests use the same `B,θ`. -/
theorem exit_bounds (hn : 3 ≤ n) (hb : ∀ j, ‖b j‖ = 1) (hx : Face i x)
    (ax : Axis b t (1 - s)) (hs : 0 < s) (hs' : s < 1)
    (he : 0 < epsilon b (parameter b)) (hR : epsilon b (parameter b) ≤ R)
    (hM : M ≤ (parameter b - 1) / (n - 1 : ℝ)) (hg : ge n (chi b (parameter b)) ≤ g) :
    let θ := d (Z b (parameter b)) i
    let D := Dstar R M (B₀ x) θ g
    let L := Lstar R M (B₀ x) θ
    (max (-cosine b i x) 0)^2 ≤ capBound s D ∧
      (0 < L → (max (-cosine b i x) 0)^2 ≤ (max D 0)^2 / L) := by
  have hD := incident_bound b hn hb hx he hR hM hg
  exact ⟨neg_sq_of_cap b ax hs hs' hb hx hD,
    neg_sq_of_norm b hD (norm_bound b hb hx he hR hM)⟩

/-- Normalize a point of the spherical opposite face by the coefficient sum.
This is the form in which an exit interval is used in the angular argument. -/
theorem unit_exit_bounds (hn : 3 ≤ n) (hb : ∀ j, ‖b j‖ = 1)
    (ax : Axis b t (1 - s)) (hs : 0 < s) (hs' : s < 1)
    (he : 0 < epsilon b (parameter b)) (hR : epsilon b (parameter b) ≤ R)
    (hM : M ≤ (parameter b - 1) / (n - 1 : ℝ)) (hg : ge n (chi b (parameter b)) ≤ g)
    (hx : ∀ j, 0 ≤ x j) (hi : x i = 0) (hw : ‖b.equivFun.symm x‖ = 1) :
    ∃ B ∈ Set.Icc (0 : ℝ) 1, ∃ θ ∈ Set.Icc (0 : ℝ) 1,
      let D := Dstar R M B θ g
      let L := Lstar R M B θ
      let c := ⟪b i, b.equivFun.symm x⟫
      (max (-c) 0)^2 ≤ capBound s D ∧ (0 < L → (max (-c) 0)^2 ≤ (max D 0)^2 / L) := by
  have hsum : 0 < ∑ j, x j := by
    apply lt_of_le_of_ne (sum_nonneg fun j _ => hx j)
    intro h
    have h0 : x = 0 := funext fun j =>
      (sum_eq_zero_iff_of_nonneg (fun j _ => hx j)).mp h.symm j (mem_univ _)
    simp [h0] at hw
  let a := (∑ j, x j)⁻¹
  have ha : 0 < a := inv_pos.mpr hsum
  have hf : Face i (a • x) := by
    refine ⟨fun j => mul_nonneg ha.le (hx j), ?_, by simp [hi]⟩
    simp only [Pi.smul_apply, smul_eq_mul, ← mul_sum, a, inv_mul_cancel₀ hsum.ne']
  have hc : cosine b i (a • x) = ⟪b i, b.equivFun.symm x⟫ := by
    rw [cosine, map_smul, real_inner_smul_right, norm_smul, hw, Real.norm_eq_abs, abs_of_pos ha,
      mul_one, mul_div_cancel_left₀ _ ha.ne']
  have h := exit_bounds b hn hb hf ax hs hs' he hR hM hg
  rw [hc] at h
  exact ⟨_, hf.range, d (Z b (parameter b)) i,
    ⟨d_nonneg _ _, (Z_normalized b hb he).d_le_one i⟩, h⟩

end
end SphericalCovering.ChartGaussian.Exit
