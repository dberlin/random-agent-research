module

public import PachJoint

/-! Radial normalization with the original probabilities, not an optimized auxiliary law. -/

@[expose] public section

namespace PachSelection

open Matrix Finset Real

/-- An auxiliary law cannot increase the weighted geometric mean of the likelihood ratio.
This lets us use the inverse-moment competitor while keeping the sampling law fixed. -/
private theorem radial_multiplier {J : Type*} [Fintype J] {p q a b : J → ℝ} {c : ℝ}
    (hp : ∀ j, 0 < p j) (hs : ∑ j, p j = 1) (ht : ∑ j, q j = 1)
    (ha : ∀ j, 0 < a j) (hc : 0 < c) (he : ∀ j, q j * b j = c * (p j * a j))
    (hb : ∀ j, 0 ≤ b j) (hm : ∏ j, b j ^ p j ≤ ∏ j, a j ^ p j) : c ≤ 1 := by
  have hq (j : J) : 0 < q j :=
    pos_of_mul_pos_left ((mul_pos hc (mul_pos (hp j) (ha j))).trans_eq (he j).symm) (hb j)
  have hbp (j : J) : 0 < b j :=
    pos_of_mul_pos_right ((mul_pos hc (mul_pos (hp j) (ha j))).trans_eq (he j).symm) (hq j).le
  have hlog := log_le_log (prod_pos fun j _ => rpow_pos_of_pos (hbp j) (p j)) hm
  rw [log_prod (fun j _ => (rpow_pos_of_pos (hbp j) (p j)).ne'),
    log_prod (fun j _ => (rpow_pos_of_pos (ha j) (p j)).ne')] at hlog
  simp_rw [log_rpow (hbp _), log_rpow (ha _)] at hlog
  have hterm (j : J) : p j * log c + p j * log (a j) ≤
      q j - p j + p j * log (b j) := by
    have h := congrArg log (he j)
    rw [log_mul (hq j).ne' (hbp j).ne', log_mul hc.ne' (mul_pos (hp j) (ha j)).ne',
      log_mul (hp j).ne' (ha j).ne'] at h
    have h' := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (div_pos (hq j) (hp j)))
      (hp j).le
    rw [log_div (hq j).ne' (hp j).ne', mul_sub (p j) (_ / _), mul_div_cancel₀ _ (hp j).ne'] at h'
    linarith only [h', congrArg (fun r => p j * r) h]
  have h := sum_le_sum (s := univ) (fun j _ => hterm j)
  rw [sum_add_distrib, ← sum_mul, sum_add_distrib, sum_sub_distrib, ht, hs] at h
  apply (log_le_log_iff hc zero_lt_one).mp
  rw [log_one]
  linarith

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {κ : ι → Type*}
  [∀ i, Fintype (κ i)] [∀ i, Nonempty (κ i)]

/-- All rainbow determinants stay nonzero at a maximizing configuration. Its second
moment is exactly the identity for the *given* product law. -/
theorem exists_radial_frame (V : ∀ i, κ i → ι → ℝ) (p : ∀ i, κ i → ℝ)
    (hV : ∀ i j, V i j ⬝ᵥ V i j = 1)
    (hd : ∀ J : ∀ i, κ i, (Matrix.of fun i => V i (J i)).det ≠ 0)
    (hp : ∀ i j, 0 < p i j) (hs : ∀ i, ∑ j, p i j = 1) :
    ∃ X ∈ closure (frameOrbit V), (∀ i j, X i j ⬝ᵥ X i j = 1) ∧
      (∀ J : ∀ i, κ i, (Matrix.of fun i => X i (J i)).det ≠ 0) ∧
      ∑ i, frameMoment (p i) (X i) = 1 := by
  classical
  let P := fun J : ∀ i, κ i => ∏ i, p i (J i)
  let D := fun (Y : ∀ i, κ i → ι → ℝ) (J : ∀ i, κ i) => (Matrix.of fun i => Y i (J i)).det
  let G := fun Y => ∏ J, (D Y J ^ 2) ^ P J
  have hP (J : ∀ i, κ i) : 0 < P J := prod_pos fun i _ => hp i _
  have hcont : Continuous G := by
    refine continuous_finsetProd _ fun J _ => ?_
    have hD : Continuous (fun Y => D Y J) := by
      apply Continuous.matrix_det
      apply continuous_matrix
      intro i j
      simp only [of_apply]
      fun_prop
    exact (hD.pow 2).rpow_const fun _ => Or.inr (hP J).le
  have hmem : V ∈ closure (frameOrbit V) := subset_closure (self_mem_frameOrbit hV)
  obtain ⟨X, hx, hm⟩ := (isCompact_closure_frameOrbit V).exists_isMaxOn ⟨V, hmem⟩ hcont.continuousOn
  have hg : 0 < G X := (prod_pos fun J _ =>
    rpow_pos_of_pos (sq_pos_of_ne_zero (hd J)) (P J)).trans_le (hm hmem)
  have hn (J : ∀ i, κ i) : D X J ≠ 0 := by
    intro hz
    apply hg.ne'
    exact prod_eq_zero (mem_univ J) (by rw [hz, zero_pow (by decide : 2 ≠ 0), zero_rpow (hP J).ne'])
  have hu := unit_of_mem_closure_frameOrbit hV hx
  refine ⟨X, hx, hu, hn, ?_⟩
  let J₀ : ∀ i, κ i := fun i => Classical.choice inferInstance
  have hw : 0 < frameWeight p X J₀ := mul_pos (hP J₀) (sq_pos_of_ne_zero (hn J₀))
  obtain ⟨hS, hc, L, _, _, hmemL, _, hprob, he⟩ :=
    exists_frame_normalization hx hu (fun i j => (hp i j).le) hs hw
  apply isotropy_of_normalization_max (fun i => frameMoment (p i) (X i))
    (fun i => frameMoment_psd (fun j => (hp i j).le) _) (fun i => frameMoment_trace (hs i) (hu i))
    rfl hS
  exact radial_multiplier (a := fun J => D X J ^ 2) (b := fun J => D (frameAction L X) J ^ 2)
    hP (sum_frameProduct hs) (sum_frameProduct fun i => (hprob i).2)
    (fun J => sq_pos_of_ne_zero (hn J)) hc he (fun J => sq_nonneg _) (hm hmemL)

end PachSelection

end
