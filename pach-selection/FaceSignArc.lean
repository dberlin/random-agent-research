module

public import ArcLaw

@[expose] public section
noncomputable section
namespace PachSelection.Spherical.Arc
open MeasureTheory Orthant Real Matrix Finset
open scoped MatrixOrder
variable {ι κ : Type} [Fintype κ]

def spin (u x : κ → ℝ) : ℝ := if 0 < u ⬝ᵥ x then 1 else -1

lemma spin_formula {u v : κ → ℝ} (hu : u ⬝ᵥ u = 1) (hv : v ⬝ᵥ v = 1) :
    (fun x => spin u x * spin v x) =ᵐ[iid κ]
      fun x => (1:ℝ) - 2 * (cut u v x + cut v u x) := by
  have hn : u ≠ 0 := by intro h; simp [h] at hu
  have hm : v ≠ 0 := by intro h; simp [h] at hv
  filter_upwards [row_nonzero_ae _ hn,row_nonzero_ae _ hm] with x hx hy
  rcases hx.lt_or_gt with h | h <;> rcases hy.lt_or_gt with k | k <;>
    norm_num [cut_eq,spin,h,k,not_lt.mpr h.le,not_lt.mpr k.le]

lemma spin_integrable {u v : κ → ℝ} (hu : u ⬝ᵥ u = 1) (hv : v ⬝ᵥ v = 1) :
    Integrable (fun x => spin u x * spin v x) (iid κ) := by
  have _ : IsProbabilityMeasure (iid κ) := by unfold iid; infer_instance
  have h : Integrable (cut u v) (iid κ) := mask_integrable _ _
  have k : Integrable (cut v u) (iid κ) := mask_integrable _ _
  exact ((integrable_const (1:ℝ)).sub ((h.add k).const_mul 2)).congr (spin_formula hu hv).symm

lemma spin_correlation {u v : κ → ℝ} (hu : u ⬝ᵥ u = 1) (hv : v ⬝ᵥ v = 1) :
    π * (∫ x, spin u x * spin v x ∂iid κ) = 2 * arcsin (u ⬝ᵥ v) := by
  have _ : IsProbabilityMeasure (iid κ) := by unfold iid; infer_instance
  have h : Integrable (cut u v) (iid κ) := mask_integrable _ _
  have k : Integrable (cut v u) (iid κ) := mask_integrable _ _
  have hsum : Integrable (fun x => 2 * (cut u v x + cut v u x)) (iid κ) := (h.add k).const_mul 2
  rw [integral_congr_ae (spin_formula hu hv),integral_sub (integrable_const (1:ℝ)) hsum,
    integral_const_mul,integral_add h k,integral_const,probReal_univ,one_smul]
  have a := transition hu hv
  have b := transition hv hu
  rw [dotProduct_comm v u] at b
  rw [arccos_eq_pi_div_two_sub_arcsin] at a b
  change π * (1 - 2*(drop u v + drop v u)) = _
  linarith only [a,b]

lemma arcsin_payment {x : ℝ} (hx : -1 ≤ x) (hx' : x ≤ 1) : x^2 ≤ x * arcsin x := by
  have h := Real.abs_sin_sub_sin_le (arcsin x) 0
  rw [Real.sin_arcsin hx hx',Real.sin_zero,sub_zero,sub_zero] at h
  rcases le_total 0 x with e | e
  · rw [abs_of_nonneg e,abs_of_nonneg (Real.arcsin_nonneg.mpr e)] at h
    exact (sq x).trans_le (mul_le_mul_of_nonneg_left h e)
  have k : arcsin x ≤ 0 := by simpa using Real.arcsin_le_arcsin e
  rw [abs_of_nonpos e,abs_of_nonpos k] at h
  exact (sq x).trans_le (mul_le_mul_of_nonpos_left (neg_le_neg_iff.mp h) e)

variable [Fintype ι]

lemma realize_signs {G : Matrix ι ι ℝ} (h : G.PosSemidef) (hd : ∀ i, G i i = 1) :
    ∃ w : ι → ι → ℝ, (∀ i, w i ⬝ᵥ w i = 1) ∧ ∀ i j, w i ⬝ᵥ w j = G i j := by
  classical
  let W := CFC.sqrt G
  have hw : Wᵀ = W := by
    have he : Wᴴ = W := (CFC.sqrt_nonneg G).isSelfAdjoint
    simpa using he
  have hh : W * Wᵀ = G := by rw [hw]; exact CFC.sqrt_mul_sqrt_self _ h.nonneg
  have hg (i j) : W i ⬝ᵥ W j = G i j := congrArg (fun M : Matrix ι ι ℝ => M i j) hh
  exact ⟨fun i => W i,fun i => (hg i i).trans (hd i),hg⟩

/-- A pointwise sign budget controls the ordered Frobenius square;
semidefinite covariance suffices, and no density assumption is made. -/
theorem quadratic_sign_budget (D : ι → ι → ℝ) {G : Matrix ι ι ℝ} (h : G.PosSemidef)
    (hd : ∀ i, G i i = 1) {r b : ℝ} (hr : 0 < r)
    (hc : ∀ i j, D i j = 0 ∨ D i j = r * G i j)
    (hb : ∀ s : ι → ℝ, (∀ i, s i = 1 ∨ s i = -1) →
      (∑ i, ∑ j, D i j * (s i * s j)) ≤ b) :
    2 * (∑ i, ∑ j, D i j ^ 2) ≤ r * π * b := by
  have _ : IsProbabilityMeasure (iid ι) := by unfold iid; infer_instance
  obtain ⟨w,hw,he⟩ := realize_signs h hd
  let q (i j : ι) (x : ι → ℝ) := D i j * (spin (w i) x * spin (w j) x)
  have hi (i j : ι) : Integrable (q i j) (iid ι) := (spin_integrable (hw i) (hw j)).const_mul _
  have hi' (i : ι) : Integrable (fun x => ∑ j, q i j x) (iid ι) :=
    integrable_finsetSum _ fun j _ => hi i j
  have hi'' : Integrable (fun x => ∑ i, ∑ j, q i j x) (iid ι) :=
    integrable_finsetSum _ fun i _ => hi' i
  have ht : (∫ x, ∑ i, ∑ j, q i j x ∂iid ι) ≤ b := by
    refine (integral_mono hi'' (integrable_const b) (fun x => hb (fun i => spin (w i) x) ?_)).trans_eq
      (by simp)
    intro i; unfold spin; split <;> simp
  rw [integral_finsetSum _ (fun i _ => hi' i)] at ht
  refine le_trans ?_ (mul_le_mul_of_nonneg_left ht (mul_pos hr pi_pos).le)
  rw [Finset.mul_sum,Finset.mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [integral_finsetSum _ (fun j _ => hi i j),Finset.mul_sum,Finset.mul_sum]
  refine sum_le_sum fun j _ => ?_
  unfold q
  rw [integral_const_mul]
  rcases hc i j with hij | hij
  · rw [hij]; ring_nf; exact le_rfl
  rw [hij,← he]
  have a := spin_correlation (hw i) (hw j)
  have k := unit_range (hw i) (hw j)
  have m := arcsin_payment k.1 k.2
  linarith only [mul_le_mul_of_nonneg_left m (sq_nonneg r),
    congrArg (fun z => r^2*(w i ⬝ᵥ w j)*z) a]

end PachSelection.Spherical.Arc
