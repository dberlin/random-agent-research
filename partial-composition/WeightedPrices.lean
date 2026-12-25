module
public import WeightedComposition

@[expose] public section
noncomputable section
namespace PartialComposition.Weighted
open Finset
variable {n : ℕ}

theorem exists_price_indices (γ : Fin n → ℝ) (hγ : ∀ i, 0 < γ i) (hγ1 : ∀ i, γ i ≤ 1) :
    ∃ p : Fin n → ℕ, (∀ i, 0 < p i) ∧ (∀ i, ((2 * p i - 1 : ℕ) : ℝ) * γ i ≤ 1) ∧
      ∀ i, 1 ≤ 4 * γ i * p i := by
  let x (i) := (1 + γ i) / (2 * γ i)
  let p (i) := ⌊x i⌋₊
  have hx (i) : 1 ≤ x i := by
    apply (le_div_iff₀ (mul_pos (by norm_num) (hγ i))).2
    linarith [hγ1 i]
  have hp (i) : 1 ≤ p i := Nat.le_floor (by simpa using hx i)
  refine ⟨p, hp, ?_, ?_⟩
  · intro i
    have h : (p i : ℝ) ≤ x i := Nat.floor_le (by linarith [hx i])
    have hh := (le_div_iff₀ (mul_pos (by norm_num : (0 : ℝ) < 2) (hγ i))).1 h
    rw [Nat.cast_sub (by have := hp i; omega)]
    push_cast
    linarith
  · intro i
    have h : x i < (p i : ℝ) + 1 := Nat.lt_floor_add_one _
    have hh := (div_lt_iff₀ (mul_pos (by norm_num : (0 : ℝ) < 2) (hγ i))).1 h
    have hpi : (1 : ℝ) ≤ p i := by exact_mod_cast hp i
    linarith [mul_le_mul_of_nonneg_left hpi (hγ i).le]

/-- A common multiple preserves the ordering of the rounded prices exactly. -/
theorem exists_price_scale (μ γ : Fin n → ℝ) (hμ : ∀ i, 0 < μ i) (hγ : ∀ i, 0 < γ i)
    (hw : Antitone (fun i => μ i / γ i)) (d : Fin n → ℕ) (A : ℝ) (hA : 0 < A)
    (hd : ∀ i, 1 ≤ A * γ i * d i) :
    ∃ (L : ℝ) (k : Fin n → ℕ), 0 < L ∧ (∀ i, 0 < k i) ∧
      Antitone (fun i => k i * d i) ∧ (∀ i, L * (μ i / γ i) ≤ ((k i * d i : ℕ) : ℝ)) ∧
      (∀ i, (k i : ℝ) ≤ (2 * A * L) * μ i) := by
  have dp (i) : 0 < d i := by
    by_contra! h
    have hi := hd i
    norm_num [Nat.eq_zero_of_le_zero h] at hi
  let M := ∏ i, d i
  have mp : 0 < M := Finset.prod_pos fun i _ => dp i
  let t := 1 + ∑ i, γ i / μ i
  have tp : 0 < t := add_pos_of_pos_of_nonneg one_pos
    (sum_nonneg fun i _ => (div_pos (hγ i) (hμ i)).le)
  let x (i) := t * (μ i / γ i)
  have hx (i) : 1 ≤ x i := by
    have h : γ i / μ i ≤ t := le_trans
      (single_le_sum (f := fun j => γ j / μ j) (fun j _ => (div_pos (hγ j) (hμ j)).le)
        (mem_univ i)) (le_add_of_nonneg_left zero_le_one)
    unfold x
    rw [← mul_div_assoc, le_div_iff₀ (hγ i), one_mul]
    exact (div_le_iff₀ (hμ i)).1 h
  let k (i) := M / d i * ⌈x i⌉₊
  have eq (i) : k i * d i = M * ⌈x i⌉₊ := by
    unfold k
    rw [mul_right_comm, Nat.div_mul_cancel (dvd_prod_of_mem d (mem_univ i))]
  have mr : 0 < (M : ℝ) := by exact_mod_cast mp
  refine ⟨M * t, k, mul_pos mr tp, ?_, ?_, ?_, ?_⟩
  · intro i
    have h : 0 < k i * d i := by
      rw [eq]
      exact Nat.mul_pos mp (Nat.ceil_pos.mpr (zero_lt_one.trans_le (hx i)))
    exact Nat.pos_of_mul_pos_right h
  · intro i j hij
    change k j * d j ≤ k i * d i
    rw [eq, eq]
    exact Nat.mul_le_mul_left M (Nat.ceil_mono (mul_le_mul_of_nonneg_left (hw hij) tp.le))
  · intro i
    rw [eq, Nat.cast_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (Nat.le_ceil (x i)) mr.le
  · intro i
    have h : (⌈x i⌉₊ : ℝ) ≤ 2 * x i := by
      linarith [Nat.ceil_lt_add_one (show 0 ≤ x i from zero_le_one.trans (hx i)), hx i]
    calc
      (k i : ℝ) ≤ k i * (A * γ i * d i) := le_mul_of_one_le_right (by positivity) (hd i)
      _ = A * γ i * ((k i * d i : ℕ) : ℝ) := by push_cast; ring
      _ ≤ A * γ i * (M * (2 * x i)) := by
        rw [eq, Nat.cast_mul]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h mr.le)
          (mul_pos hA (hγ i)).le
      _ = (2 * A * (M * t)) * μ i := by
        unfold x
        have := (hγ i).ne'
        field_simp

#check exists_price_indices
#print axioms exists_price_indices
#check exists_price_scale
#print axioms exists_price_scale

end PartialComposition.Weighted
