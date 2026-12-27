module

public import PachFrameTilt

/-! Finite determinant powers and independent replacement of a single color. -/

@[expose] public section

namespace PachSelection

open Finset

variable {d : ℕ} {ι : Fin d → Type*} [∀ i, Fintype (ι i)]

noncomputable def capWeight (p : ∀ i, ι i → ℝ) (v : ∀ i, ι i → Fin d → ℝ)
    (m : ℕ) (J : ∀ i, ι i) : ℝ :=
  (∏ i, p i (J i)) * |(Matrix.of fun i => v i (J i)).det| ^ m

noncomputable def capZ (p : ∀ i, ι i → ℝ) (v : ∀ i, ι i → Fin d → ℝ) (m : ℕ) : ℝ :=
  ∑ J, capWeight p v m J

/-- The irrelevant coordinate `J i` is integrated out, so all colors use the same sample space. -/
noncomputable def capMoment (p : ∀ i, ι i → ℝ) (v : ∀ i, ι i → Fin d → ℝ)
    (m : ℕ) (i : Fin d) (x : Fin d → ℝ) : ℝ :=
  ∑ J : ∀ k, ι k, (∏ k, p k (J k)) * |((Matrix.of fun k => v k (J k)).updateRow i x).det| ^ m

noncomputable def capRescale (y : ∀ i, ι i → Fin d → ℝ) (r : Fin d → ℝ)
    (i : Fin d) (j : ι i) : Fin d → ℝ := (r i)⁻¹ • y i j

variable {p : ∀ i, ι i → ℝ} {v : ∀ i, ι i → Fin d → ℝ} {m : ℕ}

omit [∀ i, Fintype (ι i)] in
theorem capWeight_nonneg (hp : ∀ i j, 0 ≤ p i j) (J : ∀ i, ι i) :
    0 ≤ capWeight p v m J :=
  mul_nonneg (prod_nonneg fun _ _ => hp _ _) (pow_nonneg (abs_nonneg _) _)

theorem capZ_pos (hp : ∀ i j, 0 < p i j) (hsum : ∀ i, ∑ j, p i j = 1)
    (hdet : ∀ J : ∀ i, ι i, (Matrix.of fun i => v i (J i)).det ≠ 0) : 0 < capZ p v m := by
  obtain ⟨J, hJ, _⟩ := exists_ne_zero_of_sum_ne_zero ((sum_frameProduct hsum).trans_ne one_ne_zero)
  exact sum_pos (fun K _ => mul_pos (prod_pos fun _ _ => hp _ _)
    (pow_pos (abs_pos.mpr (hdet K)) _)) ⟨J, hJ⟩

/-- Resampling one color preserves the independent product distribution. -/
theorem cap_resample (hsum : ∀ i, ∑ j, p i j = 1) (i : Fin d) (f : (∀ k, ι k) → ℝ) :
    (∑ J : ∀ k, ι k, (∏ k, p k (J k)) * ∑ j, p i j * f (Function.update J i j)) =
      ∑ J : ∀ k, ι k, (∏ k, p k (J k)) * f J := by
  let swap := fun u : (∀ k, ι k) × ι i => (Function.update u.1 i u.2, u.1 i)
  have inv : Function.Involutive swap := by
    rintro ⟨J, j⟩
    simp [swap]
  let e : ((∀ k, ι k) × ι i) ≃ ((∀ k, ι k) × ι i) := ⟨swap, swap, inv, inv⟩
  let g := fun u : (∀ k, ι k) × ι i => (∏ k, p k (u.1 k)) * f u.1 * p i u.2
  calc
    _ = ∑ u, g (e u) := by
      rw [Fintype.sum_prod_type]
      refine sum_congr rfl fun J _ => ?_
      rw [mul_sum]
      refine sum_congr rfl fun j _ => ?_
      change _ = (∏ k, p k (Function.update J i j k)) * f (Function.update J i j) * p i (J i)
      rw [← mul_prod_erase univ (fun k => p k (J k)) (mem_univ i),
        ← mul_prod_erase univ (fun k => p k (Function.update J i j k)) (mem_univ i),
        Function.update_self]
      have h : (∏ k ∈ univ.erase i, p k (Function.update J i j k)) =
          ∏ k ∈ univ.erase i, p k (J k) := prod_congr rfl fun k hk => by
        rw [Function.update_of_ne (mem_erase.mp hk).1]
      rw [h]
      ring
    _ = ∑ u, g u := e.sum_comp g
    _ = _ := by simp only [Fintype.sum_prod_type, g, ← mul_sum, hsum, mul_one]

variable [∀ i, DecidableEq (ι i)]

theorem capWeight_fiber (hsum : ∀ i, ∑ j, p i j = 1) (v : ∀ i, ι i → Fin d → ℝ)
    (m : ℕ) (i : Fin d) (j : ι i) :
    (∑ J ∈ univ.filter (fun J : ∀ k, ι k => J i = j), capWeight p v m J) =
      p i j * capMoment p v m i (v i j) := by
  let f := fun J : ∀ k, ι k => if J i = j then |(Matrix.of fun k => v k (J k)).det| ^ m else 0
  rw [sum_filter, capMoment, mul_sum]
  calc
    _ = ∑ J : ∀ k, ι k, (∏ k, p k (J k)) * f J := by simp [f, capWeight, mul_ite]
    _ = _ := by
      rw [← cap_resample hsum i f]
      refine sum_congr rfl fun J _ => ?_
      simp only [f, Function.update_self, mul_ite, mul_zero, Fintype.sum_ite_eq']
      have he : (Matrix.of fun k => v k (Function.update J i j k)) =
          (Matrix.of fun k => v k (J k)).updateRow i (v i j) := by
        ext k l
        by_cases h : k = i
        · subst k; simp
        · simp [h]
      rw [he, mul_left_comm]

end PachSelection

end
