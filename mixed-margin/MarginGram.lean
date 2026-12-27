module

public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

namespace MixedMargin.Gram
noncomputable section

open Finset
variable {I J D : Type*} [Fintype I] [Fintype J] [Fintype D] [DecidableEq D]
variable {H G : I → J → ℝ} {P : I → D → ℝ} {h g α σH σG τ δ : ℝ}

def Centered (G : I → J → ℝ) (g σ : ℝ) : Prop :=
  ∀ x : I → ℝ, (∑ j, (∑ i, x i * (G i j - g)) ^ 2) ≤ σ ^ 2 * ∑ i, x i ^ 2

def Ortho (P : I → D → ℝ) : Prop :=
  ∀ u v, (∑ i, P i u * P i v) = if u = v then 1 else 0

def C (P : I → D → ℝ) (G : I → J → ℝ) (j : J) (u v : D) : ℝ :=
  ∑ i, P i u * G i j * P i v

def a (P : I → D → ℝ) (H G : I → J → ℝ) (α : ℝ) (j : J) (u : D) : ℝ :=
  ∑ i, P i u * (H i j - α * G i j)

def gramSq (P : I → D → ℝ) (G : I → J → ℝ) (g : ℝ) (j : J) : ℝ :=
  ∑ u, ∑ v, (C P G j u v - (if u = v then g else 0)) ^ 2

private theorem triangle {x y : J → ℝ} {A B d : ℝ} (ha : 0 ≤ A) (hb : 0 ≤ B)
    (hd : 0 ≤ d) (hx : ∑ j, x j ^ 2 ≤ A ^ 2 * d) (hy : ∑ j, y j ^ 2 ≤ B ^ 2 * d) :
    ∑ j, (x j + y j) ^ 2 ≤ (A + B) ^ 2 * d := by
  have hc := (sum_mul_sq_le_sq_mul_sq univ x y).trans
    (mul_le_mul hx hy (sum_nonneg fun j _ => sq_nonneg _) (mul_nonneg (sq_nonneg _) hd))
  have hcross : ∑ j, x j * y j ≤ A * B * d := by
    have hn := mul_nonneg (mul_nonneg ha hb) hd
    by_contra! ht
    nlinarith [sq_lt_sq' (show -(∑ j, x j * y j) < A * B * d by linarith) ht]
  simp only [add_sq, sum_add_distrib, mul_assoc, ← mul_sum]
  linarith

omit [Fintype D] in
private theorem unit_col (hp : Ortho P) (u : D) : ∑ i, P i u ^ 2 = 1 := by
  simpa [sq] using hp u u

theorem gram_moment (hp : Ortho P) (cap : ∀ i, ∑ u, P i u ^ 2 ≤ τ)
    (hg : Centered G g σG) :
    ∑ j, gramSq P G g j ≤ σG ^ 2 * (τ * Fintype.card D) := by
  unfold gramSq
  rw [sum_comm]
  calc
    _ ≤ ∑ _ : D, σG ^ 2 * τ := by
      refine sum_le_sum fun u _ => ?_
      rw [sum_comm]
      calc
        _ ≤ ∑ v, σG ^ 2 * ∑ i, (P i u * P i v) ^ 2 := by
          refine sum_le_sum fun v _ => ?_
          convert hg (fun i => P i u * P i v) using 1
          refine sum_congr rfl fun j _ => congrArg (· ^ 2) ?_
          simp only [mul_sub, sum_sub_distrib, ← sum_mul, hp u v]
          unfold C
          have he : (∑ i, P i u * G i j * P i v) = ∑ i, P i u * P i v * G i j :=
            sum_congr rfl fun i _ => by ring
          rw [he]
          split <;> simp
        _ ≤ _ := by
          rw [← mul_sum, sum_comm]
          refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
          calc
            _ ≤ ∑ i, P i u ^ 2 * τ := by
              refine sum_le_sum fun i _ => ?_
              simp only [mul_pow, ← mul_sum]
              exact mul_le_mul_of_nonneg_left (cap i) (sq_nonneg _)
            _ = τ := by rw [← sum_mul, unit_col hp, one_mul]
    _ = _ := by simp [mul_comm, mul_assoc, mul_left_comm]

theorem a_moment (hp : Ortho P) (hh : Centered H h σH) (hg : Centered G g σG)
    (hr : h = α * g) (ha : 0 ≤ α) (sh : 0 ≤ σH) (sg : 0 ≤ σG) :
    ∑ j, ∑ u, a P H G α j u ^ 2 ≤ (σH + α * σG) ^ 2 * Fintype.card D := by
  rw [sum_comm]
  calc
    _ ≤ ∑ _ : D, (σH + α * σG) ^ 2 * 1 := by
      refine sum_le_sum fun u _ => ?_
      let x := fun j => ∑ i, P i u * (H i j - h)
      let y := fun j => -α * ∑ i, P i u * (G i j - g)
      have he (j : J) : a P H G α j u = x j + y j := by
        unfold a x y
        rw [mul_sum, ← sum_add_distrib, hr]
        exact sum_congr rfl fun i _ => by ring
      simp_rw [he]
      refine triangle sh (mul_nonneg ha sg) zero_le_one ?_ ?_
      · simpa only [unit_col hp] using hh (fun i => P i u)
      · simp only [y, mul_pow, neg_sq, ← mul_sum, mul_assoc]
        apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
        simpa only [unit_col hp, mul_one] using hg (fun i => P i u)
    _ = _ := by simp [mul_comm]

/-- Any set of columns meeting the rejection threshold, including equality. -/
theorem bad_card (hp : Ortho P) (cap : ∀ i, ∑ u, P i u ^ 2 ≤ τ)
    (hh : Centered H h σH) (hg : Centered G g σG) (hr : h = α * g)
    (ha : 0 ≤ α) (sh : 0 ≤ σH) (sg : 0 ≤ σG) (ht : 0 ≤ τ) (hd : 0 < δ) (gp : 0 < g)
    (s : Finset J) (bad : ∀ j ∈ s, g ≤ √(gramSq P G g j) +
      √τ * √(∑ u, a P H G α j u ^ 2) / δ) :
    (s.card : ℝ) ≤ τ * ((σG + (σH + α * σG) / δ) / g) ^ 2 * Fintype.card D := by
  let x := fun j => √(gramSq P G g j)
  let y := fun j => √τ * √(∑ u, a P H G α j u ^ 2) / δ
  have hx : ∑ j, x j ^ 2 ≤ σG ^ 2 * (τ * Fintype.card D) := by
    have hn (j : J) : 0 ≤ gramSq P G g j :=
      sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
    simpa only [x, Real.sq_sqrt (hn _)] using gram_moment hp cap hg
  have hy : ∑ j, y j ^ 2 ≤ ((σH + α * σG) / δ) ^ 2 * (τ * Fintype.card D) := by
    have hn (j : J) : 0 ≤ ∑ u, a P H G α j u ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
    simp only [y, mul_pow, Real.sq_sqrt ht, Real.sq_sqrt (hn _),
      div_eq_mul_inv, ← sum_mul, ← mul_sum]
    apply le_trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (a_moment hp hh hg hr ha sh sg) ht) (sq_nonneg δ⁻¹))
    exact le_of_eq (by ring)
  have hm := triangle sg (div_nonneg (add_nonneg sh (mul_nonneg ha sg)) hd.le)
    (mul_nonneg ht (Nat.cast_nonneg _)) hx hy
  rw [div_pow, ← mul_div_assoc, div_mul_eq_mul_div, le_div_iff₀ (pow_pos gp 2)]
  calc
    _ = ∑ _ ∈ s, g ^ 2 := by simp
    _ ≤ ∑ j ∈ s, (x j + y j) ^ 2 := sum_le_sum fun j hj => pow_le_pow_left₀ gp.le (bad j hj) _
    _ ≤ ∑ j, (x j + y j) ^ 2 := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => sq_nonneg _
    _ ≤ _ := hm.trans_eq (by ring)

end
end MixedMargin.Gram
