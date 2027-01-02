module

public import ChartOrbit

@[expose] public section

namespace SphericalCovering.ChartGaussian.Graph

open Module Finset Real

noncomputable section

variable {n : ℕ} (A : Fin n → Fin n → ℝ)

structure Normalized : Prop where
  symm : ∀ i j, A i j = A j i
  diag : ∀ i, A i i = 0
  norm : (∑ i, ∑ j, A i j ^ 2) = 2

def d (i : Fin n) := ∑ j, A i j ^ 2

def D := ∑ i, d A i ^ 2

def P4 := ∑ i, ∑ j, A i j ^ 4

def square (i j : Fin n) := ∑ k, A i k * A j k

def H4 := ∑ i, ∑ j, A i j ^ 2 * square A i j

def H8 := ∑ i, ∑ j, square A i j ^ 2

def r (i : Fin n) := ∑ j, A i j

def rho := √(∑ i, r A i ^ 2)

def Zr (i : Fin n) := ∑ j, A i j * r A j

def cubeDiag (i : Fin n) := ∑ j, A i j * square A i j

def H2 := ∑ i, ∑ j, A i j ^ 3 * r A j

def H5 := ∑ i, d A i * Zr A i

def H6 := ∑ i, ∑ j, A i j ^ 2 * r A i * r A j

def H7 := ∑ i, d A i * r A i ^ 2

def H9 := ∑ i, cubeDiag A i * r A i

def H10 := ∑ i, Zr A i ^ 2

def H11 := ∑ i, r A i ^ 4

def H12 := ∑ i, r A i ^ 2 * Zr A i

theorem rho_sq : rho A ^ 2 = ∑ i, r A i ^ 2 :=
  sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _)

theorem rho_nonneg : 0 ≤ rho A := sqrt_nonneg _

theorem P4_nonneg : 0 ≤ P4 A := sum_nonneg fun _ _ => sum_nonneg fun _ _ => by positivity

theorem H8_nonneg : 0 ≤ H8 A := sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _

theorem H11_le : H11 A ≤ (rho A ^ 2) ^ 2 := by
  rw [rho_sq]
  simpa only [H11, ← pow_mul, Nat.reduceMul] using
    sum_sq_le_sq_sum_of_nonneg (s := univ) (f := fun i => r A i ^ 2) (fun _ _ => sq_nonneg _)

/-- Bounds in (chart:cub), in the order of the cubic graph sums. -/
def CubicBounds (ε R m y : ℝ) : Prop :=
  ε * |∑ i, ∑ j, A i j ^ 3| ≤ 2 * m ∧
  ε * |∑ i, d A i * r A i| ≤ y * √((1 - 4 / (n : ℝ)) * R ^ 2 + m ^ 2) ∧
  ε * |∑ i, r A i ^ 3| ≤ R * y * y ^ 2 ∧
  ε * |∑ i, cubeDiag A i| ≤ 2 * √2 * R ∧
  ε * |∑ i, r A i * Zr A i| ≤ √2 * R * y ^ 2

/-- The last column of Table (chart:graphs), including the disconnected graphs. -/
def QuarticBounds (ε R m y : ℝ) : Prop :=
  ε ^ 2 * |P4 A| ≤ 2 * m ^ 2 ∧
  ε ^ 2 * |H2 A| ≤ √2 * m * R * y ∧
  ε ^ 2 * |D A| ≤ R ^ 2 + m ^ 2 ∧
  ε ^ 2 * |H4 A| ≤ R ^ 2 ∧
  ε ^ 2 * |H5 A| ≤ 2 * R ^ 2 * y ∧
  ε ^ 2 * |H6 A| ≤ R ^ 2 * y ^ 2 ∧
  ε ^ 2 * |H7 A| ≤ R ^ 2 * y ^ 2 ∧
  ε ^ 2 * |H8 A| ≤ 4 * R ^ 2 ∧
  ε ^ 2 * |H9 A| ≤ R ^ 2 * y ∧
  ε ^ 2 * |H10 A| ≤ 2 * R ^ 2 * y ^ 2 ∧
  ε ^ 2 * |H11 A| ≤ R ^ 2 * (y ^ 2) ^ 2 ∧
  ε ^ 2 * |H12 A| ≤ √2 * R ^ 2 * y * y ^ 2 ∧
  ε ^ 2 * 4 ≤ 4 * R ^ 2 ∧
  ε ^ 2 * (2 * rho A ^ 2) ≤ 2 * R ^ 2 * y ^ 2 ∧
  ε ^ 2 * rho A ^ 4 ≤ R ^ 2 * (y ^ 2) ^ 2

private theorem pair_cs (s : Finset (Fin n)) (f g : Fin n → Fin n → ℝ) :
    (∑ i ∈ s, ∑ j ∈ s, f i j * g i j) ^ 2 ≤
      (∑ i ∈ s, ∑ j ∈ s, f i j ^ 2) * (∑ i ∈ s, ∑ j ∈ s, g i j ^ 2) := by
  simpa only [sum_product] using sum_mul_sq_le_sq_mul_sq (s ×ˢ s)
    (fun p => f p.1 p.2) (fun p => g p.1 p.2)

private theorem abs_dot_le (f g : Fin n → ℝ) {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hf : ∑ i, f i ^ 2 ≤ u ^ 2) (hg : ∑ i, g i ^ 2 ≤ v ^ 2) :
    |∑ i, f i * g i| ≤ u * v := by
  apply le_of_sq_le_sq _ (mul_nonneg hu hv)
  rw [sq_abs, mul_pow]
  exact (sum_mul_sq_le_sq_mul_sq univ f g).trans
    (mul_le_mul hf hg (sum_nonneg fun _ _ => sq_nonneg _) (sq_nonneg _))

theorem d_nonneg (i : Fin n) : 0 ≤ d A i := sum_nonneg fun _ _ => sq_nonneg _

theorem P4_le_D : P4 A ≤ D A := by
  refine sum_le_sum fun i _ => ?_
  simpa only [d, ← pow_mul, Nat.reduceMul] using
    sum_sq_le_sq_sum_of_nonneg (s := univ) (f := fun j => A i j ^ 2) (fun _ _ => sq_nonneg _)

variable {A}

namespace Normalized

variable (h : Normalized A)

include h

theorem sum_d : (∑ i, d A i) = 2 := h.norm

/-- Twice a vertex's degree is at most the total degree, also in every induced subgraph. -/
private theorem degree_le (s : Finset (Fin n)) {i : Fin n} (hi : i ∈ s) :
    2 * (∑ j ∈ s, A i j ^ 2) ≤ ∑ k ∈ s, ∑ j ∈ s, A k j ^ 2 := by
  have hle : (∑ k ∈ s.erase i, A i k ^ 2) ≤ ∑ k ∈ s.erase i, ∑ j ∈ s, A k j ^ 2 := by
    apply sum_le_sum; intro k _
    rw [h.symm i k]
    exact single_le_sum (f := fun j => A k j ^ 2) (fun _ _ => sq_nonneg _) hi
  have he := sum_erase_add _ (fun k => A i k ^ 2) hi
  rw [h.diag, zero_pow (by decide : 2 ≠ 0), add_zero] at he
  rw [he] at hle
  linarith only [hle, sum_erase_add _ (fun k => ∑ j ∈ s, A k j ^ 2) hi]

theorem d_le_one (i : Fin n) : d A i ≤ 1 := by
  unfold d
  linarith only [h.degree_le univ (mem_univ i), h.norm]

theorem D_le_two : D A ≤ 2 := by
  refine le_trans (b := ∑ i, d A i) (sum_le_sum fun i _ => ?_) h.sum_d.le
  linarith only [mul_le_mul_of_nonneg_left (h.d_le_one i) (d_nonneg A i)]

private theorem minor_mass (i : Fin n) :
    (∑ j ∈ univ.erase i, ∑ k ∈ univ.erase i, A j k ^ 2) = 2 * (1 - d A i) := by
  have row (j : Fin n) : (∑ k ∈ univ.erase i, A j k ^ 2) = d A j - A i j ^ 2 := by
    rw [h.symm i j, eq_sub_iff_add_eq]
    exact sum_erase_add _ _ (mem_univ i)
  simp only [row, sum_sub_distrib, h.diag, zero_pow (by decide : 2 ≠ 0), sub_zero]
  linarith only [h.sum_d, sum_erase_add _ (d A) (mem_univ i)]

theorem adjacent_degree {i j : Fin n} (hij : i ≠ j) : d A i + d A j ≤ 1 + A i j ^ 2 := by
  have hm := h.degree_le (univ.erase i) (mem_erase.mpr ⟨hij.symm, mem_univ j⟩)
  rw [h.minor_mass] at hm
  have he := sum_erase_add _ (fun k => A j k ^ 2) (mem_univ i)
  rw [h.symm j i] at he
  change (∑ k ∈ univ.erase i, A j k ^ 2) + A i j ^ 2 = d A j at he
  linarith only [he, hm]

omit h in
private theorem left_degree : (∑ i, ∑ j, A i j ^ 2 * d A i) = D A := by
  simp only [← sum_mul, D, d, sq]

private theorem right_degree : (∑ i, ∑ j, A i j ^ 2 * d A j) = D A := by
  rw [sum_comm, ← left_degree (A := A)]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [h.symm j i]

theorem D_le : D A ≤ 1 + P4 A / 2 := by
  have H : (∑ i, ∑ j, (A i j ^ 2 * d A i + A i j ^ 2 * d A j)) ≤
      ∑ i, ∑ j, (A i j ^ 2 + A i j ^ 4) := by
    refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
    by_cases hij : i = j
    · simp [hij, h.diag]
    linarith only [mul_le_mul_of_nonneg_left (h.adjacent_degree hij) (sq_nonneg (A i j))]
  simp only [sum_add_distrib, left_degree, h.right_degree, h.norm] at H
  unfold P4; linarith only [H]

theorem P4_le {M : ℝ} (hM : ∀ i j, A i j ^ 2 ≤ M) : P4 A ≤ 2 * M := by
  rw [← h.norm, sum_mul]
  refine sum_le_sum fun i _ => ?_
  rw [sum_mul]
  refine sum_le_sum fun j _ => ?_
  linarith only [mul_le_mul_of_nonneg_left (hM i j) (sq_nonneg (A i j))]

theorem P4_le_max [NeZero n] :
    P4 A ≤ 2 * univ.sup' univ_nonempty (fun p : Fin n × Fin n => A p.1 p.2 ^ 2) :=
  h.P4_le fun i j => le_sup' (fun p : Fin n × Fin n => A p.1 p.2 ^ 2) (mem_univ (i, j))

/-- On the diagonal the same bound is an equality. -/
theorem square_sq_le (i j : Fin n) :
    square A i j ^ 2 ≤ (d A i - A i j ^ 2) * (d A j - A i j ^ 2) := by
  by_cases hij : i = j
  · subst j; simp [square, d, h.diag, sq]
  let s := (univ.erase i).erase j
  have hi : j ∈ univ.erase i := mem_erase.mpr ⟨Ne.symm hij, mem_univ j⟩
  have row₁ : (∑ k ∈ s, A i k ^ 2) = d A i - A i j ^ 2 := by
    unfold s
    rw [eq_sub_iff_add_eq, sum_erase_add _ _ hi]
    simp [h.diag, d]
  have row₂ : (∑ k ∈ s, A j k ^ 2) = d A j - A i j ^ 2 := by
    unfold s
    rw [h.symm i j, eq_sub_iff_add_eq]
    have he := sum_erase_add _ (fun k => A j k ^ 2) hi
    simp only [h.diag, zero_pow (by decide : 2 ≠ 0), add_zero] at he
    rw [he]; exact sum_erase_add _ _ (mem_univ i)
  have cross : (∑ k ∈ s, A i k * A j k) = square A i j := by
    have e₁ := sum_erase_add _ (fun k => A i k * A j k) hi
    have e₂ := sum_erase_add _ (fun k => A i k * A j k) (mem_univ i)
    simp only [h.diag, zero_mul, mul_zero, add_zero] at e₁ e₂
    exact e₁.trans e₂
  rw [← cross, ← row₁, ← row₂]
  exact sum_mul_sq_le_sq_mul_sq s (A i) (A j)

theorem abs_square_le (i j : Fin n) :
    2 * |square A i j| ≤ d A i + d A j - 2 * A i j ^ 2 := by
  have hi : A i j ^ 2 ≤ d A i := single_le_sum (f := fun k => A i k ^ 2)
    (fun _ _ => sq_nonneg _) (mem_univ j)
  have hj : A i j ^ 2 ≤ d A j := by
    rw [h.symm i j]
    exact single_le_sum (f := fun k => A j k ^ 2) (fun _ _ => sq_nonneg _) (mem_univ i)
  apply le_of_sq_le_sq _ (by linarith only [hi, hj])
  rw [mul_pow, sq_abs]
  linarith only [h.square_sq_le i j, sq_nonneg (d A i - d A j)]

theorem abs_H4_le : |H4 A| ≤ D A - P4 A := by
  have H : 2 * |H4 A| ≤ ∑ i, ∑ j,
      (A i j ^ 2 * d A i + A i j ^ 2 * d A j - 2 * A i j ^ 4) := by
    unfold H4
    refine le_trans (mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) (by norm_num)) ?_
    rw [mul_sum]
    refine sum_le_sum fun i _ => ?_
    refine le_trans (mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) (by norm_num)) ?_
    rw [mul_sum]
    refine sum_le_sum fun j _ => ?_
    rw [abs_mul, abs_of_nonneg (sq_nonneg _)]
    linarith only [mul_le_mul_of_nonneg_left (h.abs_square_le i j) (sq_nonneg (A i j))]
  simp only [sum_sub_distrib, sum_add_distrib, left_degree, h.right_degree, ← mul_sum] at H
  unfold P4; linarith only [H]

theorem H4_refined : |H4 A| ≤ 1 - P4 A / 2 := by
  linarith only [h.abs_H4_le, h.D_le]

theorem H8_refined : H8 A ≤ 4 - 2 * D A + P4 A := by
  have H : H8 A ≤ ∑ i, ∑ j,
      (d A i * d A j - A i j ^ 2 * d A i - A i j ^ 2 * d A j + A i j ^ 4) := by
    refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
    linarith only [h.square_sq_le i j]
  simp only [sum_add_distrib, sum_sub_distrib, left_degree, h.right_degree] at H
  simp only [← mul_sum, ← sum_mul, h.sum_d] at H
  unfold P4; linarith only [H]

theorem H8_le : H8 A ≤ 4 := by
  linarith only [h.H8_refined, P4_le_D A, P4_nonneg A]

theorem H7_le : H7 A ≤ rho A ^ 2 := by
  rw [rho_sq]
  refine sum_le_sum fun i _ => ?_
  simpa using mul_le_mul_of_nonneg_right (h.d_le_one i) (sq_nonneg (r A i))

private theorem weighted_right : (∑ i, ∑ j, A i j ^ 2 * r A j ^ 2) = H7 A := by
  rw [sum_comm]
  apply sum_congr rfl; intro i _
  rw [← sum_mul]
  exact congrArg (· * r A i ^ 2) (sum_congr rfl fun j _ => by rw [h.symm j i])

theorem H2_sq_le : H2 A ^ 2 ≤ P4 A * H7 A := by
  have cs := pair_cs univ (fun i j => A i j ^ 2) (fun i j => A i j * r A j)
  simp only [mul_pow, ← pow_mul, Nat.reduceMul, h.weighted_right] at cs
  have e (i j : Fin n) : A i j ^ 3 * r A j = A i j ^ 2 * (A i j * r A j) := by ring
  simpa only [H2, P4, e] using cs

theorem abs_H6_le : |H6 A| ≤ H7 A := by
  have H : 2 * |H6 A| ≤ ∑ i, ∑ j, (A i j ^ 2 * r A i ^ 2 + A i j ^ 2 * r A j ^ 2) := by
    unfold H6
    refine le_trans (mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) (by norm_num)) ?_
    rw [mul_sum]
    refine sum_le_sum fun i _ => ?_
    refine le_trans (mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) (by norm_num)) ?_
    rw [mul_sum]
    refine sum_le_sum fun j _ => ?_
    rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg _)]
    have e := sq_nonneg (|r A i| - |r A j|)
    rw [sub_sq, sq_abs, sq_abs] at e
    linarith only [mul_nonneg (sq_nonneg (A i j)) e]
  simp only [sum_add_distrib, h.weighted_right] at H
  simp only [← sum_mul, H7, d] at H ⊢
  linarith only [H]

theorem H10_le : H10 A ≤ 2 * rho A ^ 2 := by
  rw [← h.sum_d, rho_sq, sum_mul]
  exact sum_le_sum fun i _ => sum_mul_sq_le_sq_mul_sq univ (A i) (r A)

/-- The minor at `i` pairs with the off-diagonal part of the outer product
of row `i` with itself. Its squared norm loses precisely the fourth powers. -/
theorem cubeDiag_sq_le (i : Fin n) : cubeDiag A i ^ 2 ≤
    2 * (1 - d A i) * (d A i ^ 2 - ∑ j, A i j ^ 4) := by
  let s := univ.erase i
  let w := fun j k => if k = j then (0 : ℝ) else A i j * A i k
  have he (j : Fin n) : (∑ k ∈ s, A j k * w j k) = A i j * square A i j := by
    have e (k : Fin n) : A j k * w j k = A i j * (A i k * A j k) := by
      by_cases hk : k = j
      · simp [hk, w, h.diag]
      simp only [w, ite_eq_right hk]; ring
    simp only [e, ← mul_sum]
    simp [s, square, h.diag]
  have hw (j : Fin n) (hj : j ∈ s) :
      (∑ k ∈ s, w j k ^ 2) = A i j ^ 2 * d A i - A i j ^ 4 := by
    have e (k : Fin n) : w j k ^ 2 =
        A i j ^ 2 * A i k ^ 2 - (if k = j then A i j ^ 4 else 0) := by
      by_cases hk : k = j
      · simp [hk, w]; ring
      simp [w, hk, mul_pow]
    simp only [e, sum_sub_distrib, ← mul_sum, sum_ite_eq', ite_eq_left hj]
    simp [s, d, h.diag]
  have hw' : (∑ j ∈ s, ∑ k ∈ s, w j k ^ 2) = d A i ^ 2 - ∑ j, A i j ^ 4 := by
    rw [sum_congr rfl hw, sum_sub_distrib, ← sum_mul]
    simp [s, d, h.diag, sq]
  have cs := pair_cs s A w
  rw [hw', h.minor_mass] at cs
  simp only [he] at cs
  simpa [s, cubeDiag, h.diag] using cs

theorem cubeDiag_energy : (∑ i, cubeDiag A i ^ 2) ≤ 1 := by
  have H : (∑ i, cubeDiag A i ^ 2) ≤ ∑ i, d A i / 2 := by
    refine sum_le_sum fun i _ => (h.cubeDiag_sq_le i).trans ?_
    have hp : 0 ≤ ∑ j, A i j ^ 4 := sum_nonneg fun _ _ => by positivity
    linarith only [mul_nonneg (sub_nonneg.mpr (h.d_le_one i)) hp,
      mul_nonneg (d_nonneg A i) (sq_nonneg (2 * d A i - 1))]
  rw [← sum_div, h.sum_d] at H
  norm_num at H
  exact H

theorem abs_H9_le : |H9 A| ≤ rho A := by
  simpa only [one_mul, H9] using abs_dot_le (cubeDiag A) (r A) zero_le_one (rho_nonneg A)
    (by simpa using h.cubeDiag_energy) (rho_sq A).ge

theorem abs_H5_le : |H5 A| ≤ 2 * rho A := by
  have H := abs_dot_le (d A) (Zr A) (sqrt_nonneg 2)
    (mul_nonneg (sqrt_nonneg 2) (rho_nonneg A))
    (by rw [sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]; exact h.D_le_two)
    (by rw [mul_pow, sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]; exact h.H10_le)
  rwa [← mul_assoc, mul_self_sqrt (by norm_num : (0:ℝ) ≤ 2)] at H

theorem abs_H12_le : |H12 A| ≤ √2 * rho A * rho A ^ 2 := by
  rw [mul_comm]
  apply abs_dot_le (fun i => r A i ^ 2) (Zr A) (sq_nonneg _)
    (mul_nonneg (sqrt_nonneg _) (rho_nonneg A))
  · simpa only [← pow_mul, Nat.reduceMul, H11] using H11_le A
  · rw [mul_pow, sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
    exact h.H10_le

theorem cubeDiag_refined (hn : 1 < n) (i : Fin n) :
    |cubeDiag A i| ≤ d A i * √(2 * (1 - d A i) * (n - 2 : ℝ) / (n - 1 : ℝ)) := by
  have hn' : (1 : ℝ) < n := by exact_mod_cast hn
  have hn'' : (2 : ℝ) ≤ n := by exact_mod_cast (show 2 ≤ n by omega)
  have cs := sum_mul_sq_le_sq_mul_sq (univ.erase i) (fun _ => (1 : ℝ)) (fun j => A i j ^ 2)
  have hc : ((univ.erase i).card : ℝ) = n - 1 := by
    rw [card_erase_of_mem (mem_univ i), card_univ, Fintype.card_fin, Nat.cast_sub (by omega),
      Nat.cast_one]
  have hh : d A i ^ 2 ≤ (n - 1 : ℝ) * ∑ j, A i j ^ 4 := by
    simp only [one_mul, one_pow, sum_const, nsmul_eq_mul, mul_one, hc, ← pow_mul, Nat.reduceMul] at cs
    simpa [d, h.diag] using cs
  have hi := sub_nonneg.mpr (h.d_le_one i)
  have h1 := sub_pos.mpr hn'
  have h2 := sub_nonneg.mpr hn''
  apply le_of_sq_le_sq _ (mul_nonneg (d_nonneg A i) (sqrt_nonneg _))
  rw [sq_abs, mul_pow, sq_sqrt (by positivity), ← mul_div_assoc, le_div_iff₀ h1]
  linarith only [mul_le_mul_of_nonneg_right (h.cubeDiag_sq_le i) h1.le,
    mul_le_mul_of_nonneg_left hh hi]

variable {ε R m y : ℝ}

theorem scaled_P4 (he : 0 ≤ ε) (hm : ∀ i j, ε * |A i j| ≤ m) :
    ε ^ 2 * P4 A ≤ 2 * m ^ 2 := by
  rw [← h.norm, sum_mul, P4, mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [mul_sum, sum_mul]
  refine sum_le_sum fun j _ => ?_
  have H := pow_le_pow_left₀ (mul_nonneg he (abs_nonneg _)) (hm i j) 2
  rw [mul_pow, sq_abs] at H
  linarith only [mul_le_mul_of_nonneg_left H (sq_nonneg (A i j))]

theorem scaled_D (he : 0 ≤ ε) (hR : ε ≤ R) (hm : ∀ i j, ε * |A i j| ≤ m) :
    ε ^ 2 * D A ≤ R ^ 2 + m ^ 2 := by
  linarith only [mul_le_mul_of_nonneg_left h.D_le (sq_nonneg ε), h.scaled_P4 he hm,
    pow_le_pow_left₀ he hR 2]

theorem scaled_H2 (he : 0 ≤ ε) (hR : ε ≤ R) (hm : ∀ i j, ε * |A i j| ≤ m)
    (hy : rho A ≤ y) : ε ^ 2 * |H2 A| ≤ √2 * m * R * y := by
  have hm' : 0 ≤ m := by
    obtain ⟨i⟩ : Nonempty (Fin n) := by
      by_contra! h0
      have hN := h.norm
      simp at hN
    exact (mul_nonneg he (abs_nonneg _)).trans (hm i i)
  have hR' := he.trans hR
  have hy' := (rho_nonneg A).trans hy
  have h7 : ε ^ 2 * H7 A ≤ R ^ 2 * y ^ 2 :=
    mul_le_mul (pow_le_pow_left₀ he hR 2)
      (h.H7_le.trans (pow_le_pow_left₀ (rho_nonneg A) hy 2))
      (sum_nonneg fun i _ => mul_nonneg (d_nonneg A i) (sq_nonneg _)) (sq_nonneg _)
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, sq_abs, mul_pow, mul_pow, mul_pow, sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  have H := mul_le_mul (h.scaled_P4 he hm) h7
    (mul_nonneg (sq_nonneg ε) (show 0 ≤ H7 A from
      sum_nonneg fun i _ => mul_nonneg (d_nonneg A i) (sq_nonneg _)))
    (by positivity)
  linarith only [H, mul_le_mul_of_nonneg_left h.H2_sq_le (sq_nonneg (ε ^ 2))]

theorem abs_trace_cube_le : |∑ i, cubeDiag A i| ≤ 2 * √2 := by
  have cs := pair_cs univ A (square A)
  rw [h.norm] at cs
  change (∑ i, cubeDiag A i) ^ 2 ≤ 2 * H8 A at cs
  apply le_of_sq_le_sq _ (by positivity)
  rw [sq_abs, mul_pow, sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  linarith only [cs, h.H8_le]

theorem abs_rZr_le : |∑ i, r A i * Zr A i| ≤ √2 * rho A ^ 2 := by
  rw [sq, ← mul_assoc, mul_comm (√2), mul_assoc]
  exact abs_dot_le (r A) (Zr A) (rho_nonneg A)
    (mul_nonneg (sqrt_nonneg 2) (rho_nonneg A)) (rho_sq A).ge
    (by rw [mul_pow, sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]; exact h.H10_le)

theorem scaled_degree_row (hn : 4 ≤ n) (hz : (∑ i, r A i) = 0)
    (he : 0 ≤ ε) (hR : ε ≤ R) (hm : ∀ i j, ε * |A i j| ≤ m) (hy : rho A ≤ y) :
    ε * |∑ i, d A i * r A i| ≤ y * √((1 - 4 / (n : ℝ)) * R ^ 2 + m ^ 2) := by
  have hn' : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hc : 0 ≤ 1 - 4 / (n : ℝ) := sub_nonneg.mpr ((div_le_one hn0).mpr hn')
  let v := fun i => ε * (d A i - 2 / (n : ℝ))
  have hv : (∑ i, v i ^ 2) = ε ^ 2 * (D A - 4 / (n : ℝ)) := by
    simp only [v, mul_pow, sub_sq, sum_add_distrib, sum_sub_distrib, ← mul_sum,
      ← sum_mul, h.sum_d, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, D]
    field_simp
    ring
  have hle : (∑ i, v i ^ 2) ≤ (√((1 - 4 / (n : ℝ)) * R ^ 2 + m ^ 2)) ^ 2 := by
    rw [hv, sq_sqrt (by positivity)]
    linarith only [mul_le_mul_of_nonneg_left h.D_le (sq_nonneg ε), h.scaled_P4 he hm,
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ he hR 2) hc]
  have H := abs_dot_le v (r A) (sqrt_nonneg _) ((rho_nonneg A).trans hy) hle
    ((rho_sq A).ge.trans (pow_le_pow_left₀ (rho_nonneg A) hy 2))
  simp only [v, mul_assoc, sub_mul, sum_sub_distrib, ← mul_sum, hz, mul_zero, sub_zero,
    abs_mul, abs_of_nonneg he] at H
  rwa [mul_comm y, sub_mul]

theorem cubic_bounds (hn : 4 ≤ n) (hz : (∑ i, r A i) = 0)
    (he : 0 ≤ ε) (hR : ε ≤ R) (hm : ∀ i j, ε * |A i j| ≤ m) (hy : rho A ≤ y) :
    CubicBounds A ε R m y := by
  have hy' := (rho_nonneg A).trans hy
  have hr := (rho_sq A).ge.trans (pow_le_pow_left₀ (rho_nonneg A) hy 2)
  refine ⟨?_, h.scaled_degree_row hn hz he hR hm hy, ?_, ?_, ?_⟩
  · refine le_trans (mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) he) ?_
    rw [← h.norm, mul_sum, sum_mul]
    refine sum_le_sum fun i _ => ?_
    refine le_trans (mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) he) ?_
    rw [mul_sum, sum_mul]
    refine sum_le_sum fun j _ => ?_
    rw [pow_succ, abs_mul, abs_of_nonneg (sq_nonneg _)]
    linarith only [mul_le_mul_of_nonneg_left (hm i j) (sq_nonneg (A i j))]
  · have h3 := abs_dot_le (r A) (fun i => r A i ^ 2) hy' (sq_nonneg y) hr
      (by simpa only [← pow_mul, Nat.reduceMul, H11] using
        (H11_le A).trans (pow_le_pow_left₀ (sq_nonneg _) (pow_le_pow_left₀ (rho_nonneg A) hy 2) 2))
    simp only [← pow_succ'] at h3
    rw [mul_assoc, ← pow_succ']
    exact mul_le_mul hR h3 (abs_nonneg _) (he.trans hR)
  · rw [mul_comm _ R]
    exact mul_le_mul hR h.abs_trace_cube_le (abs_nonneg _) (he.trans hR)
  · rw [mul_comm (√2) R, mul_assoc]
    exact mul_le_mul hR (h.abs_rZr_le.trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (rho_nonneg A) hy 2) (sqrt_nonneg _)))
      (abs_nonneg _) (he.trans hR)

theorem quartic_bounds (he : 0 ≤ ε) (hR : ε ≤ R) (hm : ∀ i j, ε * |A i j| ≤ m)
    (hy : rho A ≤ y) : QuarticBounds A ε R m y := by
  have hr := pow_le_pow_left₀ (rho_nonneg A) hy 2
  have hr4 := pow_le_pow_left₀ (sq_nonneg _) hr 2
  have hs := pow_le_pow_left₀ he hR 2
  have scale {x z : ℝ} (hx : |x| ≤ z) := mul_le_mul hs hx (abs_nonneg _) (sq_nonneg R)
  have h7 : 0 ≤ H7 A := sum_nonneg fun i _ => mul_nonneg (d_nonneg A i) (sq_nonneg _)
  have h14 : ε ^ 2 * (2 * rho A ^ 2) ≤ 2 * R ^ 2 * y ^ 2 := by
    rw [mul_left_comm, ← mul_assoc]
    exact mul_le_mul (mul_le_mul_of_nonneg_left hs (by norm_num)) hr (sq_nonneg _) (by positivity)
  refine ⟨?_, h.scaled_H2 he hR hm hy, ?_, ?_, ?_, scale (h.abs_H6_le.trans (h.H7_le.trans hr)),
    ?_, ?_, scale (h.abs_H9_le.trans hy), ?_, ?_, ?_, ?_, h14, ?_⟩
  · rw [abs_of_nonneg (P4_nonneg A)]
    exact h.scaled_P4 he hm
  · rw [abs_of_nonneg (show 0 ≤ D A from sum_nonneg fun _ _ => sq_nonneg _)]
    exact h.scaled_D he hR hm
  · simpa only [mul_one] using scale (show |H4 A| ≤ 1 by
      linarith only [h.H4_refined, P4_nonneg A])
  · rw [mul_comm 2, mul_assoc]
    exact scale (h.abs_H5_le.trans (mul_le_mul_of_nonneg_left hy (by norm_num)))
  · exact scale (by rw [abs_of_nonneg h7]; exact h.H7_le.trans hr)
  · rw [mul_comm 4]
    exact scale (by rw [abs_of_nonneg (H8_nonneg A)]; exact h.H8_le)
  · rw [abs_of_nonneg (show 0 ≤ H10 A from sum_nonneg fun _ _ => sq_nonneg _)]
    exact (mul_le_mul_of_nonneg_left h.H10_le (sq_nonneg ε)).trans h14
  · exact scale (by
      rw [abs_of_nonneg (show 0 ≤ H11 A from sum_nonneg fun _ _ => by positivity)]
      exact (H11_le A).trans hr4)
  · rw [mul_comm (√2) (R ^ 2), mul_assoc (R ^ 2), mul_assoc (R ^ 2)]
    have hy' := (rho_nonneg A).trans hy
    exact scale (h.abs_H12_le.trans (mul_le_mul
      (mul_le_mul_of_nonneg_left hy (sqrt_nonneg _)) hr (sq_nonneg _) (by positivity)))
  · rw [mul_comm 4]
    exact mul_le_mul_of_nonneg_right hs (by norm_num)
  · rw [show rho A ^ 4 = (rho A ^ 2) ^ 2 by ring]
    exact mul_le_mul hs hr4 (sq_nonneg _) (sq_nonneg _)

end Normalized

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  (b : Basis (Fin n) ℝ E) {u : ℝ}

theorem Z_normalized (hb : ∀ i, ‖b i‖ = 1) (he : 0 < epsilon b u) : Normalized (Z b u) :=
  ⟨Z_symm b u, fun i => by simp [Z, Y, hb], Z_sq_sum b he⟩

theorem Z_refinements [NeZero n] (hb : ∀ i, ‖b i‖ = 1) (he : 0 < epsilon b u) :
    (∀ i, d (Z b u) i ≤ 1) ∧ (∑ i, d (Z b u) i) = 2 ∧
    P4 (Z b u) ≤ D (Z b u) ∧ D (Z b u) ≤ 1 + P4 (Z b u) / 2 ∧
    P4 (Z b u) ≤ 2 * univ.sup' univ_nonempty (fun p : Fin n × Fin n => Z b u p.1 p.2 ^ 2) ∧
    |H4 (Z b u)| ≤ D (Z b u) - P4 (Z b u) ∧
    |H4 (Z b u)| ≤ 1 - P4 (Z b u) / 2 ∧
    H8 (Z b u) ≤ 4 - 2 * D (Z b u) + P4 (Z b u) := by
  have h := Z_normalized b hb he
  exact ⟨h.d_le_one, h.sum_d, P4_le_D _, h.D_le, h.P4_le_max, h.abs_H4_le,
    h.H4_refined, h.H8_refined⟩

theorem Z_graph_bounds {R m y : ℝ} (hn : 4 ≤ n) (hb : ∀ i, ‖b i‖ = 1)
    (hu : u = parameter b) (he : 0 < epsilon b u) (hR : epsilon b u ≤ R)
    (hm : ∀ i j, epsilon b u * |Z b u i j| ≤ m)
    (hy : √(∑ i, rowZ b u i ^ 2) ≤ y) :
    CubicBounds (Z b u) (epsilon b u) R m y ∧ QuarticBounds (Z b u) (epsilon b u) R m y := by
  have h := Z_normalized b hb he
  have hz : (∑ i, r (Z b u) i) = 0 := by
    simp only [r, Z, ← sum_div, Y_sum b (by omega) hu, zero_div]
  exact ⟨h.cubic_bounds hn hz he.le hR hm hy, h.quartic_bounds he.le hR hm hy⟩

end

end SphericalCovering.ChartGaussian.Graph
