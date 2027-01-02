module

public import ChartDirect
public import ChartGraphs

@[expose] public section

namespace SphericalCovering.ChartGaussian.Direct

open Finset Module Real
noncomputable section

variable {n : ℕ} {A : Fin n → Fin n → ℝ}

def kappa (n : ℕ) (ρ : ℝ) := √(2 * (n - 2 : ℝ) * (1 - ρ^2 / n) / (n - 1 : ℝ))

def A₀ (n : ℕ) (ρ τ : ℝ) := kappa n ρ + ρ^2 / ((n : ℝ)^2 * τ)

def center (x : Fin n → ℝ) (i : Fin n) := x i - (∑ j, x j) / n

def centered (A : Fin n → Fin n → ℝ) (i j : Fin n) :=
  A i j - (Graph.r A i + Graph.r A j) / n

private def ip (H B : Fin n → Fin n → ℝ) := ∑ i, ∑ j, H i j * B i j

private def tr (H : Fin n → Fin n → ℝ) := ∑ i, H i i

private def tensor (x : Fin n → ℝ) (i j : Fin n) := x i * x j

private def corrected (x : Fin n → ℝ) (a : ℝ) (i j : Fin n) :=
  x i * x j - (if j = i then a else 0) + a / n

private theorem ip_comm (H B : Fin n → Fin n → ℝ) : ip H B = ip B H := by
  simp only [ip, mul_comm]

private theorem frobenius (H B : Fin n → Fin n → ℝ) : ip H B ^ 2 ≤ ip H H * ip B B := by
  simpa only [ip, Fintype.sum_prod_type, ← sq] using sum_mul_sq_le_sq_mul_sq
    (univ : Finset (Fin n × Fin n)) (fun p => H p.1 p.2) (fun p => B p.1 p.2)

private theorem center_sum (hn : (0 : ℝ) < n) (x : Fin n → ℝ) : ∑ i, center x i = 0 := by
  simp only [center, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp
  ring

theorem center_norm (hn : (0 : ℝ) < n) (x : Fin n → ℝ) :
    (∑ i, center x i ^ 2) = (∑ i, x i ^ 2) - (∑ i, x i)^2 / n := by
  simp only [center, sub_sq, sum_add_distrib, sum_sub_distrib, ← sum_mul, ← mul_sum,
    sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp
  ring

private theorem centered_rows (hn : (0 : ℝ) < n) (hz : (∑ i, Graph.r A i) = 0) (i : Fin n) :
    Graph.r (centered A) i = 0 := by
  unfold Graph.r centered
  simp only [sum_sub_distrib, ← sum_div, sum_add_distrib, hz, sum_const, card_univ,
    Fintype.card_fin, nsmul_eq_mul, add_zero]
  change Graph.r A i - _ = 0
  field_simp
  ring

private theorem centered_trace (h : Graph.Normalized A) (hz : (∑ i, Graph.r A i) = 0) :
    tr (centered A) = 0 := by
  simp only [tr, centered, h.diag, sum_sub_distrib, ← sum_div, sum_add_distrib, hz,
    sum_const_zero, add_zero, zero_div, sub_zero]

private theorem ip_centered {H : Fin n → Fin n → ℝ} (hs : ∀ i j, H i j = H j i) :
    ip H (centered A) = ip H A - 2 * (∑ i, Graph.r H i * Graph.r A i) / n := by
  have h₁ : (∑ i, ∑ j, H i j * Graph.r A i) = ∑ i, Graph.r H i * Graph.r A i := by
    simp only [← sum_mul, Graph.r]
  have h₂ : (∑ i, ∑ j, H i j * Graph.r A j) = ∑ i, Graph.r H i * Graph.r A i := by
    rw [sum_comm, ← h₁]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [hs j i]
  simp only [ip, centered, mul_sub, mul_div_assoc', mul_add, sum_sub_distrib, ← sum_div,
    sum_add_distrib, h₁, h₂]
  ring

theorem centered_norm (hn : (0 : ℝ) < n) (h : Graph.Normalized A)
    (hz : (∑ i, Graph.r A i) = 0) :
    (∑ i, ∑ j, centered A i j ^ 2) = 2 * (1 - Graph.rho A ^ 2 / n) := by
  have hs (i j : Fin n) : centered A i j = centered A j i := by
    unfold centered; rw [h.symm i j, add_comm]
  have e : ip A A = 2 := by simpa only [ip, ← sq] using h.norm
  simp only [sq]
  change ip (centered A) (centered A) = _
  rw [ip_centered hs, ip_comm, ip_centered h.symm, e]
  simp only [centered_rows hn hz, zero_mul, sum_const_zero, ← sq, Graph.rho_sq]
  ring

private theorem ip_corrected (H : Fin n → Fin n → ℝ) (hr : ∀ i, Graph.r H i = 0)
    (x : Fin n → ℝ) (a : ℝ) : ip H (corrected x a) = ip H (tensor x) - tr H * a := by
  unfold Graph.r at hr
  simp only [ip, corrected, tensor, tr, mul_add, mul_sub, mul_ite, mul_zero,
    sum_add_distrib, sum_sub_distrib, sum_ite_eq', mem_univ, ite_true, ← sum_mul, hr,
    zero_mul, add_zero]

private theorem corrected_norm (hn : (1 : ℝ) < n) (x : Fin n → ℝ) (hx : ∑ i, x i = 0) :
    let q := ∑ i, x i ^ 2
    let B := corrected x (q / (n - 1 : ℝ))
    ip B B = q ^ 2 * (n - 2 : ℝ) / (n - 1 : ℝ) := by
  intro q B
  have hn0 : (0 : ℝ) < n := by linarith
  have hn1 := sub_pos.mpr hn
  have hr (i : Fin n) : Graph.r B i = 0 := by
    simp only [Graph.r, B, corrected, sum_add_distrib, sum_sub_distrib, ← mul_sum, hx,
      sum_ite_eq', mem_univ, ite_true, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp; ring
  have ht : tr B = 0 := by
    simp only [tr, B, corrected, ite_true, sum_add_distrib, sum_sub_distrib, sum_const,
      card_univ, Fintype.card_fin, nsmul_eq_mul, ← sq]
    unfold q; field_simp; ring
  have ht' : tr (tensor x) = q := by simp only [tr, tensor, ← sq, q]
  have hr' (i : Fin n) : Graph.r (tensor x) i = 0 := by
    simp only [Graph.r, tensor, ← mul_sum, hx, mul_zero]
  have he : ip (tensor x) (tensor x) = q^2 := by
    simp only [ip, tensor, ← sq, mul_pow, ← mul_sum, ← sum_mul, q]
  rw [ip_corrected B hr, ht, ip_comm, ip_corrected _ hr', he, ht']
  field_simp; ring

/-- Frobenius Cauchy applied after subtracting the trace part of `xxᵀ`
inside the `(n-1)`-dimensional zero-sum space. -/
theorem spectral (hn : 1 < n) (h : Graph.Normalized A) (hz : (∑ i, Graph.r A i) = 0)
    (x : Fin n → ℝ) (hx : ∑ i, x i = 0) :
    |∑ i, ∑ j, A i j * (x i * x j)| ≤ kappa n (Graph.rho A) * ∑ i, x i^2 := by
  have hn1 : (1 : ℝ) < n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  let q := ∑ i, x i ^ 2
  have hr (i : Fin n) : Graph.r (tensor x) i = 0 := by
    simp only [Graph.r, tensor, ← mul_sum, hx, mul_zero]
  have e := frobenius (centered A) (corrected x (q / (n - 1 : ℝ)))
  have ek : ip (centered A) (centered A) = 2 * (1 - Graph.rho A ^ 2 / n) := by
    simpa only [ip, ← sq] using centered_norm hn0 h hz
  rw [ip_corrected _ (centered_rows hn0 hz), centered_trace h hz, zero_mul, sub_zero,
    ip_comm, ip_centered (H := tensor x) (fun i j => mul_comm (x i) (x j)), ip_comm, ek,
    corrected_norm hn1 x hx] at e
  simp only [hr, zero_mul, sum_const_zero, mul_zero, zero_div, sub_zero] at e
  apply le_of_sq_le_sq _ (mul_nonneg (sqrt_nonneg _) (sum_nonneg fun _ _ => sq_nonneg _))
  rw [sq_abs, mul_pow]
  refine e.trans ?_
  have h₀ : 0 ≤ 2 * (1 - Graph.rho A ^ 2 / n) := by
    rw [← centered_norm hn0 h hz]
    positivity
  have h₂ : (2 : ℝ) ≤ n := by exact_mod_cast (show 2 ≤ n by omega)
  rw [sq_sqrt (div_nonneg (by
    rw [mul_right_comm]
    exact mul_nonneg h₀ (sub_nonneg.mpr h₂)) (sub_nonneg.mpr hn1.le))]
  exact le_of_eq (by ring)

private theorem expansion_center (h : Graph.Normalized A) (hz : (∑ i, Graph.r A i) = 0)
    (x : Fin n → ℝ) : (∑ i, ∑ j, A i j * (x i * x j)) =
    (∑ i, ∑ j, A i j * (center x i * center x j)) +
      2 * (∑ i, x i) / n * (∑ i, Graph.r A i * center x i) := by
  let a := (∑ i, x i) / n
  let y := center x
  have ex (i j : Fin n) : A i j * (x i * x j) =
      A i j * (y i * y j) + (A i j * y i) * a + (A i j * y j) * a + A i j * a^2 := by
    unfold y center a; ring
  have e₁ : (∑ i, ∑ j, A i j * y i) = ∑ i, Graph.r A i * y i := by
    simp only [← sum_mul, Graph.r]
  have e₂ : (∑ i, ∑ j, A i j * y j) = ∑ i, Graph.r A i * y i := by
    rw [sum_comm, ← e₁]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [h.symm j i]
  unfold Graph.r at hz
  simp only [ex, sum_add_distrib, ← sum_mul, e₂, hz, zero_mul, add_zero]
  unfold y a Graph.r
  ring

theorem mixed_bound (hn : (0 : ℝ) < n) {τ : ℝ} (ht : 0 < τ)
    (A : Fin n → Fin n → ℝ) (y : Fin n → ℝ) (s : ℝ) :
    2*s/n * (∑ i, Graph.r A i * y i) ≤
      Graph.rho A ^ 2 / ((n : ℝ)^2 * τ) * (∑ i, y i ^ 2) + τ*s^2 := by
  have e := sum_mul_sq_le_sq_mul_sq univ (Graph.r A) y
  rw [Graph.rho_sq]
  field_simp
  linarith only [e, sq_nonneg ((∑ i, Graph.r A i * y i) - n*τ*s)]

theorem quadratic_bound (hn : 1 < n) (h : Graph.Normalized A) (hz : (∑ i, Graph.r A i) = 0)
    {τ : ℝ} (ht : 0 < τ) (x : Fin n → ℝ) :
    (∑ i, ∑ j, A i j * (x i * x j)) ≤
      A₀ n (Graph.rho A) τ * (∑ i, center x i^2) + τ * (∑ i, x i)^2 := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  rw [expansion_center h hz]
  have e := (le_abs_self _).trans (spectral hn h hz _ (center_sum hn0 x))
  unfold A₀
  linarith only [e, mixed_bound hn0 ht A (center x) (∑ i, x i)]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  (b : Basis (Fin n) ℝ E) {r τ u : ℝ}

theorem two_W (he : 0 < epsilon b u) (x : Fin n → ℝ) :
    2 * W b u x = regularForm n u x - basisForm b x := by
  rw [W, V, form_difference]
  field_simp

theorem U₁ (hs : SignedCondition b r) (he : 0 < epsilon b u) {l : ℝ} (hl : l ≤ cos r ^ 2)
    (x : Fin n → ℝ) :
    W b u x ≤ (regularForm n u x - l * (∑ i, x i)^2) / 2 := by
  linarith only [two_W b he x, (mul_le_mul_of_nonneg_right hl (sq_nonneg _)).trans (hs x)]

theorem U₂ (hn : 1 < n) (hb : ∀ i, ‖b i‖ = 1) (he : 0 < epsilon b (parameter b))
    {R C : ℝ} (hR : epsilon b (parameter b) ≤ R) (ht : 0 < τ)
    (hC : A₀ n (Graph.rho (Z b (parameter b))) τ ≤ C) (x : Fin n → ℝ) :
    W b (parameter b) x ≤ R * (C * (∑ i, center x i ^ 2) + τ * (∑ i, x i)^2) / 2 := by
  let u := parameter b
  have hz : (∑ i, Graph.r (Z b u) i) = 0 := by
    simp only [Graph.r, Z, ← sum_div, Y_sum b hn (show u = parameter b from rfl), zero_div]
  have hf : 2 * W b u x = epsilon b u * (∑ i, ∑ j, Z b u i j * (x i * x j)) := by
    rw [two_W b he x, ← form_difference]
    simp only [Z, mul_sum]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    have he' : 0 < epsilon b u := he
    field_simp
    unfold u; ring
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hC0 : 0 ≤ C := by
    apply le_trans _ hC
    unfold A₀ kappa
    positivity
  apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr
  rw [mul_comm, hf]
  refine (mul_le_mul_of_nonneg_left (quadratic_bound hn (Graph.Z_normalized b hb he) hz ht x)
    he.le).trans ?_
  exact (mul_le_mul_of_nonneg_left
    (add_le_add_left (mul_le_mul_of_nonneg_right hC (by positivity : 0 ≤ ∑ i, center x i ^ 2)) _)
      he.le).trans (mul_le_mul_of_nonneg_right hR (by positivity))

/-- On the positive cone the quotient `S² / |x|²` lies in `[1,n]`.
Testing both endpoints permits outward rounding of either grid coefficient. -/
def Dominated (n : ℕ) (m a M B : ℝ) :=
  m + a ≤ M + B ∧ m + n * a ≤ M + n * B

theorem Dominated.le {m a M B : ℝ} (h : Dominated n m a M B)
    {x : Fin n → ℝ} (hx : x ∈ positiveCone n) :
    m * (∑ i, x i^2) + a * (∑ i, x i)^2 ≤ M * (∑ i, x i^2) + B * (∑ i, x i)^2 := by
  have hq : 0 ≤ ∑ i, x i^2 := by positivity
  rcases le_total a B with ha | ha
  · have hl := sum_sq_le_sq_sum_of_nonneg (s := univ) (f := x) (fun i _ => (hx i).le)
    linarith only [mul_le_mul_of_nonneg_right h.1 hq,
      mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hl)]
  · have hu : (∑ i, x i)^2 ≤ n * ∑ i, x i ^ 2 := by
      simpa using sum_mul_sq_le_sq_mul_sq univ (fun _ => (1 : ℝ)) x
    linarith only [mul_le_mul_of_nonneg_right h.2 hq,
      mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hu)]

theorem coercive_of_endpoints (g : Grid) (h : ∀ j ≤ 24,
    0 < g.m j + g.a j ∧ 0 < g.m j + n * g.a j) : Coercive g n := by
  let c := fun j => min (g.m j + g.a j) (g.m j + n * g.a j)
  obtain ⟨i, hi, hm⟩ := exists_min_image (range 25) c ⟨0, by simp⟩
  have h₀ := h i (by have := mem_range.mp hi; omega)
  refine ⟨c i, lt_min h₀.1 h₀.2, fun j hj x hx => ?_⟩
  have hc := hm j (mem_range.mpr (by omega))
  have hd : Dominated n (c i) 0 (g.m j) (g.a j) := by
    simpa only [Dominated, add_zero, mul_zero, c, le_min_iff] using hc
  simpa only [form, zero_mul, add_zero] using hd.le hx

/-- Per-knot scalar certificate. The first alternative uses the cap floor;
the second allows any positive `τ`, in particular `1/100`. -/
def ScalarNode (g : Grid) (n : ℕ) (u r ε ρ : ℝ) (j : ℕ) : Prop :=
  0 < g.m j + g.a j ∧ 0 < g.m j + n * g.a j ∧
  ∃ μ : ℝ, 1 - (u - 1) / (n - 1 : ℝ) ≤ μ ∧
    ((∃ l : ℝ, l ≤ cos r ^ 2 ∧
      Dominated n (g.m j) (g.a j) ((1-node j)*μ) ((1-node j)*(1-μ) + node j*l)) ∨
    (∃ R C τ : ℝ, ε ≤ R ∧ 0 < τ ∧ A₀ n ρ τ ≤ C ∧
      Dominated n (g.m j) (g.a j) (μ - node j*R*C) (1-μ + node j*R*(C/n - τ))))

private theorem node_unit (j : ℕ) (hj : j ≤ 24) : node j ∈ Set.Icc (0 : ℝ) 1 := by
  have h : (j : ℝ) ≤ 24 := by exact_mod_cast hj
  have h' : (0 : ℝ) ≤ j := Nat.cast_nonneg _
  rw [Set.mem_Icc, node]
  split
  · constructor <;> linarith
  · next h16 =>
    have : (16 : ℝ) < j := by exact_mod_cast (lt_of_not_ge h16)
    constructor <;> linarith

theorem of_scalarNodes (g : Grid) (b : Basis (Fin n) ℝ E) {r : ℝ}
    (hn : 1 < n) (hb : ∀ i, ‖b i‖ = 1) (hs : SignedCondition b r)
    (he : 0 < epsilon b (parameter b))
    (h : ∀ j ≤ 24, ScalarNode g n (parameter b) r (epsilon b (parameter b))
      (Graph.rho (Z b (parameter b))) j) :
    Coercive g n ∧ Majorizes g b (parameter b) := by
  refine ⟨coercive_of_endpoints g (fun j hj => ⟨(h j hj).1, (h j hj).2.1⟩), ?_⟩
  intro j hj x hx
  obtain ⟨_, _, μ, hμ, alt⟩ := h j hj
  have ht := node_unit j hj
  have hd : Dominated n μ (1-μ) (1 - (parameter b - 1) / (n - 1 : ℝ))
      ((parameter b - 1) / (n - 1 : ℝ)) := by
    have hn' : (1 : ℝ) < n := by exact_mod_cast hn
    exact ⟨by linarith, by linarith only [mul_nonneg (sub_nonneg.mpr hn'.le) (sub_nonneg.mpr hμ)]⟩
  have hu : μ * (∑ i, x i ^ 2) + (1 - μ) * (∑ i, x i) ^ 2 ≤ regularForm n (parameter b) x :=
    hd.le hx
  unfold form
  rcases alt with ⟨l,hl,hg⟩ | ⟨R,C,τ,hR,hτ,hC,hg⟩
  · apply (hg.le hx).trans
    linarith only [mul_le_mul_of_nonneg_left hu (sub_nonneg.mpr ht.2),
      mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_right hl (sq_nonneg _)).trans (hs x)) ht.1]
  · apply (hg.le hx).trans
    have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    have h₂ := U₂ b hn hb he hR hτ hC x
    rw [center_norm hn0] at h₂
    have hw : regularForm n (parameter b) x - basisForm b x ≤
        R * (C * ((∑ i, x i ^ 2) - (∑ i, x i)^2 / n) + τ * (∑ i, x i)^2) := by
      linarith only [h₂, two_W b he x]
    rw [div_eq_mul_inv] at hw ⊢
    linarith only [hu, mul_le_mul_of_nonneg_left hw ht.1]

end
end SphericalCovering.ChartGaussian.Direct
