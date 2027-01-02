module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-! # The diagonal score obstruction for the signed frame

The two error splits differ in their baseline and in the affine charge for
exceptional pairs. The single comparison below treats both, including a zero
slope. All moments over pairs include the cone probability in their weights.
-/

@[expose] public section

noncomputable section

namespace SphericalCovering.SignedScore

open Real

/-- Scalar upper endpoints after the cone budget has been applied. `base` is
`M₀`, whereas `M` is the separate upper bound on the mean square score. -/
structure Envelope where
  x : ℝ
  Z : ℝ
  r : ℝ
  ν : ℝ
  M : ℝ
  base : ℝ
  offset : ℝ
  slope : ℝ
  hx : 0 ≤ x
  hZ : 0 < Z
  hr : 0 ≤ r
  hν : 0 ≤ ν
  hM : 0 < M
  hbase : 0 < base
  hoffset : 0 ≤ offset
  hslope : 0 ≤ slope

namespace Envelope

variable (p : Envelope)

def V (T : ℝ) : ℝ := 2 * (√p.x + √(p.x + 2*T))^2 + 108*p.Z + 4*p.r*T

def E (T : ℝ) : ℝ := p.offset + p.slope*T

def charge (T : ℝ) : ℝ :=
  2*T*√p.base + min (√(p.V T * p.E T)) (3*p.E T / √p.base)

def rhs (T : ℝ) : ℝ := p.Z * (p.M + 1.335*p.ν * p.charge T)

lemma V_nonneg {T : ℝ} (hT : 0 ≤ T) : 0 ≤ p.V T := by
  have := p.hZ
  have := p.hr
  unfold V
  positivity

lemma E_nonneg {T : ℝ} (hT : 0 ≤ T) : 0 ≤ p.E T :=
  add_nonneg p.hoffset (mul_nonneg p.hslope hT)

lemma charge_nonneg {T : ℝ} (hT : 0 ≤ T) : 0 ≤ p.charge T := by
  have := p.E_nonneg hT
  unfold charge
  exact add_nonneg (by positivity) (le_min (by positivity) (by positivity))

lemma rhs_pos {T : ℝ} (hT : 0 ≤ T) : 0 < p.rhs T :=
  mul_pos p.hZ (add_pos_of_pos_of_nonneg p.hM
    (mul_nonneg (mul_nonneg (by norm_num) p.hν) (p.charge_nonneg hT)))

/-- Completing the square in the diagonal second-moment estimate. -/
lemma diagonal_bound {U x T : ℝ} (hU : 0 ≤ U) (hx : 0 ≤ x)
    (h : U ≤ 2*T + 2*√(U*x)) : U ≤ (√x + √(x + 2*T))^2 := by
  rw [Real.sqrt_mul hU] at h
  have hd : (√U - √x)^2 ≤ x + 2*T := by
    linarith only [h, Real.sq_sqrt hU, Real.sq_sqrt hx]
  have hs := Real.le_sqrt_of_sq_le hd
  have hu : √U ≤ √x + √(x + 2*T) := by linarith only [hs]
  exact (Real.sq_sqrt hU).symm.le.trans ((sq_le_sq₀ (by positivity) (by positivity)).2 hu)

/-- From the expansion of the pair second moment and the per-cone test. -/
lemma second_moment {U T b₂ t₂ : ℝ} (hU : 0 ≤ U)
    (hdiag : U ≤ 2*T + 2*√(U*p.x)) (ht : t₂ ≤ 36*p.Z)
    (hexp : b₂ ≤ 2*U + 3*t₂ + 4*p.r*T) : b₂ ≤ p.V T := by
  unfold V
  linarith only [hexp, ht, diagonal_bound hU p.hx hdiag]

/-- Dilation costs at most the first power, not the second. -/
lemma V_scale {a : ℝ} (ha : 1 ≤ a) (T : ℝ) : p.V (a*T) ≤ a*p.V T := by
  have ha₀ : 0 ≤ a := by linarith only [ha]
  have hx := le_mul_of_one_le_left p.hx ha
  have h : √p.x + √(p.x + 2*(a*T)) ≤ √a * (√p.x + √(p.x + 2*T)) := by
    rw [mul_add, ← Real.sqrt_mul ha₀, ← Real.sqrt_mul ha₀]
    exact add_le_add (Real.sqrt_le_sqrt hx) (Real.sqrt_le_sqrt (by linarith only [hx]))
  have hs := (sq_le_sq₀ (by positivity) (by positivity)).2 h
  rw [mul_pow, Real.sq_sqrt ha₀] at hs
  unfold V
  linarith only [hs, le_mul_of_one_le_left p.hZ.le ha]

lemma E_scale {a : ℝ} (ha : 1 ≤ a) (T : ℝ) : p.E (a*T) ≤ a*p.E T := by
  unfold E
  linarith only [le_mul_of_one_le_left p.hoffset ha]

lemma charge_scale {a T : ℝ} (ha : 1 ≤ a) (hT : 0 ≤ T) :
    p.charge (a*T) ≤ a*p.charge T := by
  have ha₀ : 0 ≤ a := by linarith only [ha]
  have hv := p.V_scale ha T
  have he := p.E_scale ha T
  have hprod := mul_le_mul hv he (p.E_nonneg (mul_nonneg ha₀ hT))
    (mul_nonneg ha₀ (p.V_nonneg hT))
  have hs : √(p.V (a*T) * p.E (a*T)) ≤ a * √(p.V T * p.E T) := by
    rw [show a*p.V T * (a*p.E T) = a^2 * (p.V T * p.E T) by ring] at hprod
    simpa only [Real.sqrt_mul (sq_nonneg a), Real.sqrt_sq ha₀] using Real.sqrt_le_sqrt hprod
  have hd : 3*p.E (a*T) / √p.base ≤ a * (3*p.E T / √p.base) := by
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (by linarith only [he]) (by positivity)
  unfold charge
  rw [mul_add a, mul_min_of_nonneg _ _ ha₀]
  exact add_le_add (by apply le_of_eq; ring) (min_le_min hs hd)

lemma rhs_scale {a T : ℝ} (ha : 1 ≤ a) (hT : 0 ≤ T) : p.rhs (a*T) ≤ a*p.rhs T := by
  have hc := mul_le_mul_of_nonneg_left (p.charge_scale ha hT)
    (mul_nonneg (show (0:ℝ) ≤ 1.335 by norm_num) p.hν)
  unfold rhs
  rw [mul_left_comm a]
  exact mul_le_mul_of_nonneg_left
    (by linarith only [hc, le_mul_of_one_le_left p.hM.le ha]) p.hZ.le

private lemma ratio_le {f : ℝ → ℝ} {t T : ℝ} (ht : 0 < t) (hle : t ≤ T)
    (hs : ∀ a : ℝ, 1 ≤ a → f (a*t) ≤ a*f t) : f T / T ≤ f t / t := by
  have h := hs (T/t) ((one_le_div ht).2 hle)
  rw [div_mul_cancel₀ _ ht.ne', div_mul_eq_mul_div] at h
  rw [div_le_div_iff₀ (ht.trans_le hle) ht, mul_comm (f t)]
  exact (le_div_iff₀ ht).1 h

lemma V_relative {t T : ℝ} (ht : 0 < t) (hle : t ≤ T) : p.V T / T ≤ p.V t / t :=
  ratio_le ht hle fun _ ha => p.V_scale ha t

lemma E_relative {t T : ℝ} (ht : 0 < t) (hle : t ≤ T) : p.E T / T ≤ p.E t / t :=
  ratio_le ht hle fun _ ha => p.E_scale ha t

/-- The relative right side is strictly decreasing even when `E` is constant. -/
theorem relative_decreasing {t T : ℝ} (ht : 0 < t) (hle : t < T) :
    p.rhs T / T^2 < p.rhs t / t^2 := by
  have hT := ht.trans hle
  have h : p.rhs T / T ≤ p.rhs t / t :=
    ratio_le ht hle.le fun _ ha => p.rhs_scale ha ht.le
  rw [sq, sq, ← div_div, ← div_div]
  exact (div_le_div_of_nonneg_right h hT.le).trans_lt
    (div_lt_div_of_pos_left (div_pos (p.rhs_pos ht.le) ht) ht hle)

/-- A single strict comparison excludes every larger nuclear average. -/
theorem excluded {t T : ℝ} (ht : 0 < t) (hle : t ≤ T) (hgate : p.rhs t < t^2)
    (hscore : T^2 ≤ p.rhs T) : False := by
  rcases hle.eq_or_lt with rfl | hlt
  · exact (not_lt_of_ge hscore) hgate
  have h := p.relative_decreasing ht hlt
  exact (not_lt_of_ge ((one_le_div (pow_pos (ht.trans hlt) 2)).2 hscore))
    (h.trans ((div_lt_one (pow_pos ht 2)).2 hgate))

end Envelope

/-- Frame lower endpoint after paying for the missed fraction and signed trace. -/
def threshold (B P δ₀ m₀ k x₀ : ℝ) : ℝ :=
  2 * (B*(1+δ₀) - (P-1/2)*δ₀ - m₀ - (1/2 + 1/(k-1))*x₀)

theorem frame_lower {B P δ δ₀ m₀ k x x₀ F T : ℝ} (hk : 1 < k)
    (hP : 1/2 + B ≤ P) (hδ : δ ≤ δ₀) (hx : x ≤ x₀)
    (hframe : B*(1+δ) - P*δ ≤ F)
    (hpenalty : F ≤ m₀ - δ/2 + T/2 + (1/2 + 1/(k-1))*x) :
    threshold B P δ₀ m₀ k x₀ ≤ T := by
  have hc : 0 ≤ 1/2 + 1/(k-1) := by have := sub_pos.mpr hk; positivity
  unfold threshold
  linarith only [hframe, hpenalty, mul_le_mul_of_nonneg_left hx hc,
    mul_nonneg (sub_nonneg.mpr hP) (sub_nonneg.mpr hδ)]

/-- The score and penalty inequalities need only hold under the provisional
upper budget on `δ`. `F` denotes the frame deficit already divided by `d`. -/
theorem score_contradiction (p : Envelope) {B P δ δ₀ m₀ k x F T : ℝ} (hk : 1 < k)
    (hP : 1/2 + B ≤ P) (hframe : B*(1+δ) - P*δ ≤ F)
    (hx : δ ≤ δ₀ → x ≤ p.x)
    (hpenalty : δ ≤ δ₀ → F ≤ m₀ - δ/2 + T/2 + (1/2 + 1/(k-1))*x)
    (hscore : δ ≤ δ₀ → T^2 ≤ p.rhs T)
    (ht : 0 < threshold B P δ₀ m₀ k p.x)
    (hgate : p.rhs (threshold B P δ₀ m₀ k p.x) < (threshold B P δ₀ m₀ k p.x)^2) :
    δ₀ < δ := by
  by_contra! hδ
  exact p.excluded ht (frame_lower hk hP hδ (hx hδ) hframe (hpenalty hδ)) hgate (hscore hδ)

/-! ## The two alternatives in the mixed pair charge -/

/-- Pass from the loss inequality for the difference to the pair inequality
using the Gaussian cross bound. The linear term contains `b`, not `σ*ξ`. -/
lemma pair_inequality {b ψ ξ ν σ : ℝ} (hψ : 0 ≤ ψ) (hb₀ : 0 ≤ b)
    (hb : b ≤ σ*ξ) (hσ : σ^2 ≤ ψ*(2 + 2.67*ν*σ)) :
    b^2 ≤ ψ*(2*ξ^2 + 2.67*ν*b*ξ) := by
  by_cases hsmall : b ≤ ψ*2.67*ν*ξ
  · linarith only [mul_le_mul_of_nonneg_right hsmall hb₀, mul_nonneg hψ (sq_nonneg ξ)]
  have hl : 0 ≤ b - ψ*2.67*ν*ξ := sub_nonneg.mpr (le_of_not_ge hsmall)
  have hprod := mul_le_mul hb (sub_le_sub_right hb (ψ*2.67*ν*ξ)) hl (hb₀.trans hb)
  linarith only [hprod, mul_le_mul_of_nonneg_right hσ (sq_nonneg ξ)]

section Pairs

variable {ι : Type*} [Fintype ι]

private lemma weighted_cauchy (w b f g : ι → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hf : ∀ i, 0 ≤ f i) (hg : ∀ i, 0 ≤ g i)
    (hb : ∀ i, b i ^ 2 ≤ f i * g i) :
    ∑ i, w i * b i ≤ √((∑ i, w i * f i) * ∑ i, w i * g i) := by
  have hf' (i) := mul_nonneg (hw i) (hf i)
  have hg' (i) := mul_nonneg (hw i) (hg i)
  rw [Real.sqrt_mul (Finset.sum_nonneg fun i _ => hf' i)]
  refine le_trans (Finset.sum_le_sum fun i _ => ?_)
    (Real.sum_sqrt_mul_sqrt_le Finset.univ hf' hg')
  rw [← Real.sqrt_mul (hf' i)]
  apply Real.le_sqrt_of_sq_le
  calc
    _ = (w i)^2 * b i^2 := mul_pow _ _ _
    _ ≤ (w i)^2 * (f i * g i) := mul_le_mul_of_nonneg_left (hb i) (sq_nonneg _)
    _ = _ := by ring

/-- Cauchy applied to the pair inequality, retaining the mixed moment. -/
theorem averaged_pair_score (w b ξ ψ : ι → ℝ) {T Z M ν : ℝ}
    (hw : ∀ i, 0 ≤ w i) (hb : ∀ i, 0 ≤ b i) (hξ : ∀ i, 0 ≤ ξ i)
    (hψ : ∀ i, 0 ≤ ψ i) (hν : 0 ≤ ν) (hmean : ∑ i, w i * b i = 2*T)
    (hpair : ∀ i, b i ^ 2 ≤ ψ i * (2 * ξ i ^ 2 + 2.67*ν*b i*ξ i))
    (hloss : ∑ i, w i * ψ i ≤ 2*Z) (hscore : ∑ i, w i * ξ i ^ 2 ≤ M) :
    T^2 ≤ Z*(M + 1.335*ν * ∑ i, w i * (b i * ξ i)) := by
  let g := fun i => 2 * ξ i ^ 2 + 2.67*ν*b i*ξ i
  have hg (i) : 0 ≤ g i := by
    have := hb i
    have := hξ i
    unfold g
    positivity
  have h := weighted_cauchy w b ψ g hw hψ hg hpair
  rw [hmean] at h
  have hT : 0 ≤ 2*T := hmean ▸ Finset.sum_nonneg (fun i _ => mul_nonneg (hw i) (hb i))
  have hl := Finset.sum_nonneg (s := Finset.univ) fun i _ => mul_nonneg (hw i) (hψ i)
  have hr := Finset.sum_nonneg (s := Finset.univ) fun i _ => mul_nonneg (hw i) (hg i)
  have hsum : ∑ i, w i * g i ≤ 2*M + 2.67*ν * ∑ i, w i * (b i * ξ i) := by
    calc
      _ = 2 * (∑ i, w i * ξ i ^ 2) + 2.67*ν * ∑ i, w i * (b i * ξ i) := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ => by unfold g; ring
      _ ≤ _ := by linarith only [hscore]
  have hsq := (Real.le_sqrt hT (mul_nonneg hl hr)).mp h
  have hu := hsq.trans (mul_le_mul hloss hsum hr (hl.trans hloss))
  linarith only [hu]

/-- Both the square-root and tangent alternatives hold for the same error
split; neither a pointwise choice of branch nor a lower bound on `e` is used. -/
theorem mixed_charge (w b ξ e : ι → ℝ) {T M₀ V E : ℝ}
    (hw : ∀ i, 0 ≤ w i) (hb : ∀ i, 0 ≤ b i) (hb₆ : ∀ i, b i ≤ 6)
    (he : ∀ i, 0 ≤ e i) (hbase : 0 < M₀) (hmean : ∑ i, w i * b i = 2*T)
    (hsplit : ∀ i, ξ i ^ 2 ≤ M₀ + e i)
    (hV : ∑ i, w i * b i ^ 2 ≤ V) (hE : ∑ i, w i * e i ≤ E) :
    ∑ i, w i * (b i * ξ i) ≤ 2*T*√M₀ + min (√(V*E)) (3*E / √M₀) := by
  have hroot (i) : ξ i ≤ √M₀ + √(e i) := by
    apply le_of_sq_le_sq _ (by positivity)
    linarith only [hsplit i, Real.sq_sqrt hbase.le, Real.sq_sqrt (he i),
      mul_nonneg (Real.sqrt_nonneg M₀) (Real.sqrt_nonneg (e i))]
  have htan (i) : b i * (ξ i - √M₀) ≤ 3*e i / √M₀ := by
    have ht : (ξ i - √M₀) * √M₀ ≤ e i / 2 := by
      linarith only [sq_nonneg (ξ i - √M₀), hsplit i, Real.sq_sqrt hbase.le]
    rw [le_div_iff₀ (Real.sqrt_pos_of_pos hbase), mul_assoc]
    linarith only [mul_le_mul_of_nonneg_left ht (hb i),
      mul_le_mul_of_nonneg_right (hb₆ i) (he i)]
  have hb₂ := Finset.sum_nonneg (s := Finset.univ) fun i _ => mul_nonneg (hw i) (sq_nonneg (b i))
  have he₀ := Finset.sum_nonneg (s := Finset.univ) fun i _ => mul_nonneg (hw i) (he i)
  have hcs := weighted_cauchy w (fun i => b i * √(e i)) (fun i => b i ^ 2) e
    hw (fun _ => sq_nonneg _) he (by intro i; rw [mul_pow, Real.sq_sqrt (he i)])
  calc
    _ = 2*T*√M₀ + ∑ i, w i * (b i * (ξ i - √M₀)) := by
      rw [← hmean, Finset.sum_mul, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    _ ≤ _ := by
      apply add_le_add (le_refl _)
      apply le_min
      · refine le_trans (Finset.sum_le_sum fun i _ => ?_) (hcs.trans
          (Real.sqrt_le_sqrt (mul_le_mul hV hE he₀ (hb₂.trans hV))))
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (by linarith only [hroot i]) (hb i)) (hw i)
      · calc
          _ ≤ 3 * (∑ i, w i * e i) / √M₀ := by
            rw [Finset.mul_sum, div_eq_mul_inv, Finset.sum_mul]
            exact Finset.sum_le_sum fun i _ => by
              convert mul_le_mul_of_nonneg_left (htan i) (hw i) using 1
              ring
          _ ≤ _ := div_le_div_of_nonneg_right (by linarith only [hE]) (by positivity)

/-- The score inequality entering the one-dimensional contradiction, from
the actual finite weighted cone/pair sums. -/
theorem Envelope.of_pairs (p : Envelope) (w b ξ ψ e : ι → ℝ) {T : ℝ}
    (hw : ∀ i, 0 ≤ w i) (hb : ∀ i, 0 ≤ b i) (hb₆ : ∀ i, b i ≤ 6)
    (hξ : ∀ i, 0 ≤ ξ i) (hψ : ∀ i, 0 ≤ ψ i) (he : ∀ i, 0 ≤ e i)
    (hmean : ∑ i, w i * b i = 2*T)
    (hpair : ∀ i, b i ^ 2 ≤ ψ i * (2 * ξ i ^ 2 + 2.67*p.ν*b i*ξ i))
    (hloss : ∑ i, w i * ψ i ≤ 2*p.Z) (hscore : ∑ i, w i * ξ i ^ 2 ≤ p.M)
    (hsplit : ∀ i, ξ i ^ 2 ≤ p.base + e i)
    (hV : ∑ i, w i * b i ^ 2 ≤ p.V T) (hE : ∑ i, w i * e i ≤ p.E T) :
    T^2 ≤ p.rhs T := by
  have h := averaged_pair_score w b ξ ψ hw hb hξ hψ p.hν hmean hpair hloss hscore
  have hc := mixed_charge w b ξ e hw hb hb₆ he p.hbase hmean hsplit hV hE
  exact h.trans (mul_le_mul_of_nonneg_left (add_le_add (le_refl _)
    (mul_le_mul_of_nonneg_left hc (mul_nonneg (by norm_num) p.hν))) p.hZ.le)

/-- Mixed moment bound for the per-cone test. Here `E b = 2t` and `t ≤ 2`,
so `b ≤ 6` yields `E b² ≤ 24`. -/
lemma cone_mixed (w b ξ : ι → ℝ) {t M : ℝ} (hw : ∀ i, 0 ≤ w i)
    (hb : ∀ i, 0 ≤ b i) (hb₆ : ∀ i, b i ≤ 6)
    (hmean : ∑ i, w i * b i = 2*t) (ht : t ≤ 2)
    (hM : ∑ i, w i * ξ i ^ 2 ≤ M) :
    ∑ i, w i * (b i * ξ i) ≤ √(24*M) := by
  have h₂ : ∑ i, w i * b i ^ 2 ≤ 24 := by
    calc
      _ ≤ 6 * ∑ i, w i * b i := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun i _ => ?_
        rw [mul_left_comm (6:ℝ), sq]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hb₆ i) (hb i)) (hw i)
      _ ≤ _ := by linarith only [ht, hmean]
  have hcs := weighted_cauchy w (fun i => b i * ξ i) (fun i => b i ^ 2)
    (fun i => ξ i ^ 2) hw (fun _ => sq_nonneg _) (fun _ => sq_nonneg _)
    (fun _ => (mul_pow _ _ _).le)
  exact hcs.trans (Real.sqrt_le_sqrt (mul_le_mul h₂ hM
    (Finset.sum_nonneg fun i _ => mul_nonneg (hw i) (sq_nonneg _)) (by norm_num)))

/-- Direct exclusion from the frame, cone penalty and weighted pair inputs.
No aggregate score bound or monotonicity hypothesis is required. -/
theorem pair_contradiction (p : Envelope) (w b ξ ψ e σ : ι → ℝ)
    {B P δ δ₀ m₀ k x F T U t₂ : ℝ} (hk : 1 < k) (hP : 1/2 + B ≤ P)
    (hδ : δ ≤ δ₀) (hx : x ≤ p.x) (hframe : B*(1+δ) - P*δ ≤ F)
    (hpenalty : F ≤ m₀ - δ/2 + T/2 + (1/2 + 1/(k-1))*x)
    (hw : ∀ i, 0 ≤ w i) (hb : ∀ i, 0 ≤ b i) (hb₆ : ∀ i, b i ≤ 6)
    (hξ : ∀ i, 0 ≤ ξ i) (hψ : ∀ i, 0 ≤ ψ i) (he : ∀ i, 0 ≤ e i)
    (hmean : ∑ i, w i * b i = 2*T)
    (hcross : ∀ i, b i ≤ σ i * ξ i)
    (hσ : ∀ i, σ i ^ 2 ≤ ψ i * (2 + 2.67*p.ν*σ i))
    (hloss : ∑ i, w i * ψ i ≤ 2*p.Z) (hscore : ∑ i, w i * ξ i ^ 2 ≤ p.M)
    (hsplit : ∀ i, ξ i ^ 2 ≤ p.base + e i) (hE : ∑ i, w i * e i ≤ p.E T)
    (hU : 0 ≤ U) (hdiag : U ≤ 2*T + 2*√(U*x)) (ht₂ : t₂ ≤ 36*p.Z)
    (hexp : ∑ i, w i * b i ^ 2 ≤ 2*U + 3*t₂ + 4*p.r*T)
    (ht : 0 < threshold B P δ₀ m₀ k p.x)
    (hgate : p.rhs (threshold B P δ₀ m₀ k p.x) < (threshold B P δ₀ m₀ k p.x)^2) :
    False := by
  have hT := frame_lower hk hP hδ hx hframe hpenalty
  have hdiag' := hdiag.trans (add_le_add (le_refl _) (mul_le_mul_of_nonneg_left
    (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hx hU)) (by norm_num)))
  have hV := p.second_moment hU hdiag' ht₂ hexp
  have hpair (i) := pair_inequality (hψ i) (hb i) (hcross i) (hσ i)
  exact p.excluded ht hT hgate
    (p.of_pairs w b ξ ψ e hw hb hb₆ hξ hψ he hmean hpair hloss hscore hsplit hV hE)

end Pairs

/-! ## Cone budget and the two error splits -/

/-- The finite-band solution of the missed-fraction quadratic, before
subtracting `δ/2`. -/
def missed (μ₀ δ₀ : ℝ) : ℝ := (μ₀ + √(μ₀^2 + 8*μ₀*(1 + δ₀/2))) / 4

lemma missed_bound {μ μ₀ δ δ₀ e : ℝ} (hμ : 0 ≤ μ) (hle : μ ≤ μ₀)
    (hδ : 0 ≤ δ) (hd : δ ≤ δ₀) (he : 0 ≤ e)
    (h : e^2 ≤ 2*μ*(1 + (δ+e)/2)) : e/2 ≤ missed μ₀ δ₀ := by
  have hu := mul_le_mul hle (show 1 + (δ+e)/2 ≤ 1 + (δ₀+e)/2 by linarith only [hd])
    (by positivity) (hμ.trans hle)
  have hs : (2*e - μ₀)^2 ≤ μ₀^2 + 8*μ₀*(1 + δ₀/2) := by linarith only [h, hu]
  unfold missed
  linarith only [Real.le_sqrt_of_sq_le hs]

lemma missed_large_bound {μ μ₀ δ e : ℝ} (hμ : 0 ≤ μ) (hle : μ ≤ μ₀)
    (hu : μ₀ ≤ 0.0015) (hδ : 0 ≤ δ) (hd : δ ≤ 0.0015) (he : 0 ≤ e)
    (h : e^2 ≤ 2*μ*(1 + (δ+e)/2)) : e/2 ≤ 0.72*√μ₀ := by
  have h₁ := mul_le_mul_of_nonneg_right (hle.trans hu)
    (show 0 ≤ 1 + (δ+e)/2 by positivity)
  have he' : e ≤ 0.07 := by
    linarith only [hd, h, h₁, sq_nonneg (e - 0.07)]
  have h₂ := mul_le_mul hle (show 1 + (δ+e)/2 ≤ 1 + (0.0015+0.07)/2 by
    linarith only [hd, he']) (by positivity) (hμ.trans hle)
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, Real.sq_sqrt (hμ.trans hle)]
  linarith only [h, h₂, hμ.trans hle]

/-- Splitting the signed trace in the joint budget. Here `a` and `b` are
`1/((1−2r)A)` and `k/(A(N−2))`, respectively. -/
theorem trace_finite {x a b D c μ β δ₀ : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hD : 0 ≤ D) (hμ : 0 ≤ μ) (hβ : 0 < β) (hbudget : μ/β + D ≤ δ₀)
    (h : x ≤ a*D + (√(b*D) + c*√μ)^2) :
    x ≤ δ₀ * max (a + 21*b) (1.05*c^2*β) := by
  have hy : (√(b*D) + c*√μ)^2 ≤ 21*(√(b*D))^2 + 1.05*c^2*(√μ)^2 := by
    linarith only [sq_nonneg (20*√(b*D) - c*√μ)]
  rw [Real.sq_sqrt (mul_nonneg hb hD), Real.sq_sqrt hμ] at hy
  let L := max (a + 21*b) (1.05*c^2*β)
  have hl : 0 ≤ L := le_trans (by positivity) (le_max_left _ _)
  have h₁ := mul_le_mul_of_nonneg_left (show a + 21*b ≤ L from le_max_left _ _) hD
  have h₂ := mul_le_mul_of_nonneg_left (show 1.05*c^2*β ≤ L from le_max_right _ _)
    (div_nonneg hμ hβ.le)
  rw [← mul_assoc, mul_right_comm, div_mul_cancel₀ _ hβ.ne'] at h₂
  change x ≤ δ₀ * L
  linarith only [h, hy, h₁, h₂, mul_le_mul_of_nonneg_right hbudget hl]

/-- Large dimensions have separate rather than joint bounds on `D` and `μ`. -/
theorem trace_large {x a b D c μ β δ₀ : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hc : 0 ≤ c) (hβ : 0 ≤ β) (hd : 0 ≤ δ₀) (hD : D ≤ δ₀) (hμ : μ ≤ β*δ₀)
    (h : x ≤ a*D + (√(b*D) + c*√μ)^2) :
    x ≤ (a + (√b + c*√β)^2)*δ₀ := by
  have hs : √(b*D) + c*√μ ≤ (√b + c*√β)*√δ₀ := by
    rw [add_mul, mul_assoc, ← Real.sqrt_mul hb, ← Real.sqrt_mul hβ]
    exact add_le_add (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hD hb))
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hμ) hc)
  have hs' := (sq_le_sq₀ (by positivity) (by positivity)).2 hs
  rw [mul_pow, Real.sq_sqrt hd] at hs'
  linarith only [h, hs', mul_le_mul_of_nonneg_left hD ha]

/-- Common row data. `r = 1/N`, `k` is the lower band edge, `μ` and `x`
are upper endpoints rather than the unknown true averages. -/
structure Band where
  r : ℝ
  k : ℝ
  γ : ℝ
  ν : ℝ
  μ : ℝ
  x : ℝ
  hr : 0 < r
  hr' : r < 1
  hk : 1 < k
  hγ : 0 < γ
  hν : 0 ≤ ν
  hμ : 0 ≤ μ
  hx : 0 ≤ x

namespace Band

variable (p : Band)

def α : ℝ := 1 - p.r

def t₂ : ℝ := (p.k - 1)^2 / (p.k + 1 + p.r)

def factor : ℝ := 2*(1 + 2*p.r)^2

def s (z : ℝ) : ℝ := 2*z / p.α^2

def M (z : ℝ) : ℝ :=
  p.factor * (1 + 6/p.t₂ + 2*√(p.s z)/p.t₂ + p.s z/p.t₂^2)

def Z (a b z : ℝ) : ℝ := (1 + a*p.r/p.t₂)*z / (p.α^2*p.γ) + b*p.r^2

lemma α_pos : 0 < p.α := sub_pos.mpr p.hr'

lemma t₂_pos : 0 < p.t₂ := by
  have := p.hr
  have := sub_pos.mpr p.hk
  have hk : 0 < p.k := by linarith only [p.hk]
  unfold t₂
  positivity

lemma factor_pos : 0 < p.factor := by
  have := p.hr
  unfold factor
  positivity

lemma M_pos {z : ℝ} (hz : 0 ≤ z) : 0 < p.M z := by
  have := p.factor_pos
  have := p.t₂_pos
  have := p.α_pos
  unfold M s
  positivity

lemma M_mono : Monotone p.M := by
  intro u v huv
  have hs : p.s u ≤ p.s v := div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left huv (by norm_num)) (sq_nonneg _)
  exact mul_le_mul_of_nonneg_left (add_le_add
    (add_le_add (le_refl _) (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hs) (by norm_num)) p.t₂_pos.le))
    (div_le_div_of_nonneg_right hs (sq_nonneg _))) p.factor_pos.le

lemma Z_pos {a b z : ℝ} (ha : 0 ≤ a) (hb : 0 < b) (hz : 0 ≤ z) : 0 < p.Z a b z := by
  have := p.hr
  have := p.t₂_pos
  have := p.α_pos
  have := p.hγ
  unfold Z
  positivity

lemma Z_mono {a b : ℝ} (ha : 0 ≤ a) : Monotone (p.Z a b) := by
  have := p.hr
  have := p.t₂_pos
  have := p.hγ
  intro u v huv
  exact add_le_add (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left huv
    (by positivity)) (by positivity)) (le_refl _)

/-- The large-dimension split: all of the Schur product is exceptional. -/
def large : Envelope where
  x := p.x
  Z := p.Z 16 5.6 p.μ
  r := p.r
  ν := p.ν
  M := p.M p.μ
  base := p.M 0
  offset := p.M p.μ - p.M 0 + p.factor/p.t₂
  slope := 0
  hx := p.hx
  hZ := p.Z_pos (by norm_num) (by norm_num) p.hμ
  hr := p.hr.le
  hν := p.hν
  hM := p.M_pos p.hμ
  hbase := p.M_pos le_rfl
  hoffset := add_nonneg (sub_nonneg.mpr (p.M_mono p.hμ))
    (div_nonneg p.factor_pos.le p.t₂_pos.le)
  hslope := le_rfl

/-- The finite split uses the band upper edge `u` and pays only for the
positive spectral excess of the Schur product. -/
def finite (u : ℝ) (hu : 1 ≤ u) : Envelope where
  x := p.x
  Z := p.Z 11 2.3 p.μ
  r := p.r
  ν := p.ν
  M := p.M p.μ
  base := p.M 0 + p.factor/p.t₂
  offset := p.M p.μ - p.M 0 + p.factor * ((u-1)/(1/p.r-1) + p.x + √p.x) / p.t₂
  slope := p.factor / (2*p.t₂)
  hx := p.hx
  hZ := p.Z_pos (by norm_num) (by norm_num) p.hμ
  hr := p.hr.le
  hν := p.hν
  hM := p.M_pos p.hμ
  hbase := add_pos (p.M_pos le_rfl) (div_pos p.factor_pos p.t₂_pos)
  hoffset := by
    have hN := sub_pos.mpr ((one_lt_div p.hr).2 p.hr')
    have := sub_nonneg.mpr hu
    have := p.hx
    have := p.factor_pos
    have := p.t₂_pos
    exact add_nonneg (sub_nonneg.mpr (p.M_mono p.hμ)) (by positivity)
  hslope := div_nonneg p.factor_pos.le (mul_nonneg (by norm_num) p.t₂_pos.le)

lemma large_error (T : ℝ) : p.large.E T = p.M p.μ - p.M 0 + p.factor/p.t₂ := by
  simp [Envelope.E, large]

lemma finite_error {u : ℝ} (hu : 1 ≤ u) (T : ℝ) :
    (p.finite u hu).E T = p.M p.μ - p.M 0 +
      p.factor * ((u-1)/(1/p.r-1) + T/2 + p.x + √p.x) / p.t₂ := by
  simp only [Envelope.E, finite]
  ring

/-- Threshold in the large-dimension regime (`r = 1/400`). -/
def largeThreshold (B δ₀ : ℝ) : ℝ := threshold B 0.65 δ₀ (0.72*√p.μ) p.k p.x

def finiteThreshold (B P δ₀ : ℝ) : ℝ := threshold B P δ₀ (missed p.μ δ₀) p.k p.x

theorem large_contradiction {B δ δ₀ μ e x F T : ℝ} (hB : B ≤ 0.15)
    (hδ : 0 ≤ δ) (hd : δ₀ ≤ 0.0015) (hμ : 0 ≤ μ) (hu : p.μ ≤ 0.0015)
    (he : 0 ≤ e) (hquad : e^2 ≤ 2*μ*(1 + (δ+e)/2))
    (hframe : B*(1+δ) - 0.65*δ ≤ F)
    (hpenalty : F ≤ e/2 - δ/2 + T/2 + (1/2 + 1/(p.k-1))*x)
    (hbudget : δ ≤ δ₀ → μ ≤ p.μ ∧ x ≤ p.x)
    (hscore : δ ≤ δ₀ → T^2 ≤ p.large.rhs T)
    (ht : 0 < p.largeThreshold B δ₀)
    (hgate : p.large.rhs (p.largeThreshold B δ₀) < (p.largeThreshold B δ₀)^2) :
    δ₀ < δ := by
  refine score_contradiction p.large (x := x) (m₀ := 0.72*√p.μ) p.hk
    (by linarith only [hB]) hframe (fun h => (hbudget h).2) ?_ hscore ht hgate
  intro h
  linarith only [hpenalty, missed_large_bound hμ (hbudget h).1 hu hδ (h.trans hd) he hquad]

theorem finite_contradiction {u B P δ δ₀ μ e x F T : ℝ} (hu : 1 ≤ u)
    (hP : 1/2 + B ≤ P) (hδ : 0 ≤ δ) (hμ : 0 ≤ μ)
    (he : 0 ≤ e) (hquad : e^2 ≤ 2*μ*(1 + (δ+e)/2))
    (hframe : B*(1+δ) - P*δ ≤ F)
    (hpenalty : F ≤ e/2 - δ/2 + T/2 + (1/2 + 1/(p.k-1))*x)
    (hbudget : δ ≤ δ₀ → μ ≤ p.μ ∧ x ≤ p.x)
    (hscore : δ ≤ δ₀ → T^2 ≤ (p.finite u hu).rhs T)
    (ht : 0 < p.finiteThreshold B P δ₀)
    (hgate : (p.finite u hu).rhs (p.finiteThreshold B P δ₀) < (p.finiteThreshold B P δ₀)^2) :
    δ₀ < δ := by
  refine score_contradiction (p.finite u hu) (x := x) (m₀ := missed p.μ δ₀) p.hk
    hP hframe (fun h => (hbudget h).2) ?_ hscore ht hgate
  intro h
  linarith only [hpenalty, missed_bound hμ (hbudget h).1 hδ h he hquad]

end Band

/-! ## Centering the exit loss

The following algebraic Taylor estimate requires no smoothness hypotheses
on the conditional law, and works across the change of sign at zero. -/

def loss (ν y : ℝ) : ℝ := y^2 / (2 + ν*|y|)

def lossSlope (ν s : ℝ) : ℝ := s*(4 + ν*|s|) / (2 + ν*|s|)^2

lemma loss_nonneg {ν : ℝ} (hν : 0 ≤ ν) (y : ℝ) : 0 ≤ loss ν y := by
  unfold loss
  positivity

lemma loss_quadratic {ν : ℝ} (hν : 0 ≤ ν) (y : ℝ) : loss ν y ≤ y^2/2 :=
  div_le_div_of_nonneg_left (sq_nonneg y) (by norm_num)
    (le_add_of_nonneg_right (mul_nonneg hν (abs_nonneg y)))

lemma loss_mono {ν x y : ℝ} (hν : 0 ≤ ν) (h : |x| ≤ |y|) : loss ν x ≤ loss ν y := by
  unfold loss
  rw [div_le_div_iff₀ (by positivity) (by positivity), ← sq_abs x, ← sq_abs y]
  have hs := (sq_le_sq₀ (abs_nonneg x) (abs_nonneg y)).2 h
  linarith only [hs, mul_le_mul_of_nonneg_left h
    (mul_nonneg hν (mul_nonneg (abs_nonneg x) (abs_nonneg y)))]

lemma lossSlope_bound {ν : ℝ} (hν : 0 ≤ ν) (s : ℝ) :
    |lossSlope ν s| * |s| ≤ 2 * loss ν s := by
  have hm : 0 ≤ ν*|s| := mul_nonneg hν (abs_nonneg _)
  unfold lossSlope loss
  rw [abs_div, abs_of_nonneg (sq_nonneg (2 + ν*|s|)), abs_mul,
    abs_of_nonneg (by positivity : 0 ≤ 4 + ν*|s|),
    div_mul_eq_mul_div, ← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity),
    ← sq_abs s]
  linarith only [mul_nonneg (mul_nonneg (sq_nonneg |s|) hm)
    (show 0 ≤ 2 + ν*|s| by positivity)]

private lemma loss_taylor_nonneg {ν s : ℝ} (hν : 0 ≤ ν) (hs : 0 ≤ s) (y : ℝ) :
    loss ν y ≤ loss ν s + lossSlope ν s * (y-s) + (y-s)^2/2 := by
  have hd : 0 < 2 + ν*s := by positivity
  rcases le_total 0 y with hy | hy
  · have hy' : 0 < 2 + ν*y := by positivity
    have hid : loss ν y - (loss ν s + lossSlope ν s * (y-s)) =
        4*(y-s)^2 / ((2 + ν*s)^2 * (2 + ν*y)) := by
      unfold loss lossSlope
      rw [abs_of_nonneg hy, abs_of_nonneg hs]
      field_simp
      ring
    have hs₂ : 4 ≤ (2 + ν*s)^2 := by
      linarith only [sq_nonneg (ν*s), mul_nonneg hν hs]
    have hden := mul_le_mul hs₂ (show 2 ≤ 2 + ν*y by
      exact le_add_of_nonneg_right (mul_nonneg hν hy)) (by norm_num) (sq_nonneg _)
    have h := div_le_div_of_nonneg_left (show 0 ≤ 4*(y-s)^2 by positivity)
      (by norm_num : (0:ℝ) < 4*2) hden
    linarith only [h, hid]
  · have hsl : lossSlope ν s ≤ s := by
      unfold lossSlope
      rw [abs_of_nonneg hs, div_le_iff₀ (by positivity)]
      have haux : 4 + ν*s ≤ (2 + ν*s)^2 := by
        linarith only [mul_nonneg hν hs, sq_nonneg (ν*s)]
      exact mul_le_mul_of_nonneg_left haux hs
    have hconst : lossSlope ν s * s - loss ν s ≤ s^2/2 := by
      have hid : lossSlope ν s * s - loss ν s = 2*s^2/(2 + ν*s)^2 := by
        unfold lossSlope loss
        rw [abs_of_nonneg hs]
        field_simp
        ring
      rw [hid, div_le_div_iff₀ (by positivity) (by norm_num)]
      have hs₂ : 4 ≤ (2 + ν*s)^2 := by
        linarith only [sq_nonneg (ν*s), mul_nonneg hν hs]
      linarith only [mul_le_mul_of_nonneg_left hs₂ (sq_nonneg s)]
    linarith only [loss_quadratic hν y, hconst, mul_le_mul_of_nonpos_right hsl hy]

lemma loss_taylor {ν : ℝ} (hν : 0 ≤ ν) (s y : ℝ) :
    loss ν y ≤ loss ν s + lossSlope ν s * (y-s) + (y-s)^2/2 := by
  rcases le_total 0 s with hs | hs
  · exact loss_taylor_nonneg hν hs y
  have h := loss_taylor_nonneg hν (neg_nonneg.mpr hs) (-y)
  unfold loss lossSlope at *
  rw [abs_neg, abs_neg, neg_sq, neg_sq, neg_mul, neg_div] at h
  linarith only [h]

/-- Both endpoints of the coupling are controlled by the *same* affine
term in the centered error. This is stronger than taking absolute values
before averaging. -/
theorem centered_exit {ν s ε y : ℝ} (hν : 0 ≤ ν)
    (hy : (ε ≤ y ∧ y ≤ s+ε) ∨ (s+ε ≤ y ∧ y ≤ ε)) :
    loss ν y ≤ loss ν s + lossSlope ν s * ε + ε^2 := by
  have ht := loss_taylor hν s (s+ε)
  rw [add_sub_cancel_left] at ht
  have hl := (loss_nonneg hν _).trans ht
  have hm : |y| ≤ max |ε| |s+ε| := by
    rcases hy with h | h
    · exact abs_le_max_abs_abs h.1 h.2
    · rw [max_comm]
      exact abs_le_max_abs_abs h.1 h.2
  rcases le_max_iff.mp hm with h | h
  · exact (loss_mono hν h).trans (by linarith only [loss_quadratic hν ε, hl])
  · exact (loss_mono hν h).trans (by linarith only [ht, sq_nonneg ε])

namespace Band

variable (p : Band)

/-- `m` and `q` are the conditional first and second moments of the
centered error. `cost` is the expectation of the coupled exit loss. -/
theorem centered_bound {a b c d z s m q cost : ℝ}
    (hc : 0 ≤ c) (ha : 0 ≤ a) (hcd : 2*c + d ≤ a)
    (hloss : p.α^2*p.γ * loss p.ν s ≤ z)
    (hm : |m| ≤ c * p.r/p.t₂ * |s|)
    (hq : q ≤ b*p.r^2 + d*p.r/p.t₂ * loss p.ν s)
    (hcost : cost ≤ loss p.ν s + lossSlope p.ν s * m + q) :
    cost ≤ p.Z a b z := by
  have ht := p.t₂_pos
  have hr := p.hr
  have hγ := p.hγ
  have hα := p.α_pos
  have h₁ : lossSlope p.ν s * m ≤ c*p.r/p.t₂ * (2 * loss p.ν s) := by
    refine le_trans (le_abs_self _) ?_
    rw [abs_mul]
    refine (mul_le_mul_of_nonneg_left hm (abs_nonneg _)).trans ?_
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (lossSlope_bound p.hν s) (by positivity)
  have h₂ := mul_le_mul_of_nonneg_right hcd
    (mul_nonneg (show 0 ≤ p.r/p.t₂ by positivity) (loss_nonneg p.hν s))
  have h₃ : loss p.ν s ≤ z / (p.α^2*p.γ) := by
    rw [le_div_iff₀ (by positivity), mul_comm]
    exact hloss
  unfold Z
  rw [mul_div_assoc _ z]
  apply le_trans _ (add_le_add (mul_le_mul_of_nonneg_left h₃ (by positivity)) (le_refl _))
  rw [mul_div_assoc c] at h₁
  rw [mul_div_assoc d] at hq
  rw [mul_div_assoc a]
  linarith only [hcost, h₁, h₂, hq]

lemma centered_finite {z s m q cost : ℝ}
    (hloss : p.α^2*p.γ * loss p.ν s ≤ z)
    (hm : |m| ≤ 4.2*p.r/p.t₂ * |s|)
    (hq : q ≤ 2.3*p.r^2 + 2*p.r/p.t₂ * loss p.ν s)
    (hcost : cost ≤ loss p.ν s + lossSlope p.ν s * m + q) :
    cost ≤ p.Z 11 2.3 z :=
  p.centered_bound (by norm_num) (by norm_num) (by norm_num) hloss hm hq hcost

lemma centered_large {z s m q cost : ℝ}
    (hloss : p.α^2*p.γ * loss p.ν s ≤ z)
    (hm : |m| ≤ 5.5*p.r/p.t₂ * |s|)
    (hq : q ≤ 5.6*p.r^2 + 5*p.r/p.t₂ * loss p.ν s)
    (hcost : cost ≤ loss p.ν s + lossSlope p.ν s * m + q) :
    cost ≤ p.Z 16 5.6 z :=
  p.centered_bound (by norm_num) (by norm_num) (by norm_num) hloss hm hq hcost

/-- Absorb the coarse second moment when the exit is outside the central
interval. The scalar comparison is at the *minimum* possible displacement. -/
lemma far_variance {s q β b L d : ℝ} (hν : p.ν ≤ 2)
    (hβ : 0 ≤ β) (hL : 0 ≤ L) (hd : 0 ≤ d)
    (hgate : L*p.r*(2 + 2*β*p.t₂) ≤ d*β^2*p.t₂)
    (hs : β*p.t₂ ≤ |s|) (hq : q ≤ (b+L)*p.r^2) :
    q ≤ b*p.r^2 + d*p.r/p.t₂ * loss p.ν s := by
  have hr := p.hr
  have ht := p.t₂_pos
  have hβt := mul_nonneg hβ ht.le
  have hm := loss_mono p.hν (show |β*p.t₂| ≤ |s| by rwa [abs_of_nonneg hβt])
  have h₁ : L*p.r^2 ≤ d*p.r/p.t₂ * loss p.ν (β*p.t₂) := by
    have hν₀ := p.hν
    unfold loss
    rw [abs_of_nonneg hβt, div_mul_div_comm, le_div_iff₀ (by positivity)]
    have hden : 2 + p.ν*(β*p.t₂) ≤ 2 + 2*β*p.t₂ := by
      linarith only [mul_le_mul_of_nonneg_right hν hβt]
    have haux := (mul_le_mul_of_nonneg_left hden (mul_nonneg hL hr.le)).trans hgate
    linarith only [mul_le_mul_of_nonneg_right haux (mul_nonneg hr.le ht.le)]
  have h₂ := h₁.trans (mul_le_mul_of_nonneg_left hm (by positivity))
  linarith only [hq, h₂]

lemma finite_variance {s q : ℝ} (hν : p.ν ≤ 2)
    (hr : p.r ≤ 1/200) (ht : 4.49 ≤ p.t₂)
    (h : q ≤ 1.95/0.85 * p.r^2 ∨ (0.15*p.t₂ ≤ |s| ∧ q ≤ 7.8*p.r^2)) :
    q ≤ 2.3*p.r^2 + 2*p.r/p.t₂ * loss p.ν s := by
  rcases h with h | ⟨hs, hq⟩
  · have hh := mul_nonneg (div_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) p.hr.le)
      p.t₂_pos.le) (loss_nonneg p.hν s)
    linarith only [h, hh, sq_nonneg p.r]
  refine p.far_variance (L := 5.5) hν (by norm_num) (by norm_num) (by norm_num)
    ?_ hs (by linarith only [hq])
  have := p.t₂_pos
  linarith only [ht, mul_le_mul_of_nonneg_right hr
    (show 0 ≤ 2 + 2*0.15*p.t₂ by positivity)]

lemma large_variance {s q : ℝ} (hν : p.ν ≤ 2)
    (hr : p.r ≤ 1/400) (ht : 1.88^2 ≤ p.t₂)
    (h : q ≤ 4.8/0.9 * p.r^2 ∨ (0.1*p.t₂ ≤ |s| ∧ q ≤ 19.2*p.r^2)) :
    q ≤ 5.6*p.r^2 + 5*p.r/p.t₂ * loss p.ν s := by
  rcases h with h | ⟨hs, hq⟩
  · have hh := mul_nonneg (div_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 5) p.hr.le)
      p.t₂_pos.le) (loss_nonneg p.hν s)
    linarith only [h, hh, sq_nonneg p.r]
  refine p.far_variance (L := 13.6) hν (by norm_num) (by norm_num) (by norm_num)
    ?_ hs (by linarith only [hq])
  have := p.t₂_pos
  linarith only [ht, mul_le_mul_of_nonneg_right hr
    (show 0 ≤ 2 + 2*0.1*p.t₂ by positivity)]

/-- The two scalar tests at `0.15` control every cone. -/
lemma cone_test {a b z t mixed : ℝ} (ha : 0 ≤ a) (hb : 0 < b) (hz : 0 ≤ z)
    (ht : t^2 ≤ 4)
    (hscore : t^2 ≤ p.Z a b z * (p.M z + 1.335*p.ν*mixed))
    (hmix : mixed ≤ √(24*p.M z))
    (h₁ : p.M 0.15 + 1.335*p.ν*√(24*p.M 0.15) ≤ 36)
    (h₂ : 4 ≤ 36*p.Z a b 0.15) : t^2 ≤ 36*p.Z a b z := by
  rcases le_total z 0.15 with h | h
  · have hm := p.M_mono h
    have hm' := hmix.trans (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hm (by norm_num : (0:ℝ) ≤ 24)))
    have hle := (add_le_add hm (mul_le_mul_of_nonneg_left hm'
      (mul_nonneg (by norm_num : (0:ℝ) ≤ 1.335) p.hν))).trans h₁
    rw [mul_comm 36]
    exact hscore.trans (mul_le_mul_of_nonneg_left hle (p.Z_pos ha hb hz).le)
  · exact ht.trans (h₂.trans (mul_le_mul_of_nonneg_left (p.Z_mono ha h) (by norm_num)))

end Band

/-! ## Local-to-global moment bounds -/

/-- The trace normalization in the block splitting. `j` is the positive
trace of the transverse block, and `v` is the norm of the off-diagonal
vector. The block inequality is used before dividing by the dimension. -/
lemma positive_trace {n K d x t j v tr : ℝ} (hn : 1 < n)
    (hd : d = 1 - (K-1)/(n-1)) (hj : j ≤ n*d*t/2) (hv : v ≤ n*d*√x)
    (hblock : tr ≤ K - d + n*d*x + v + j) :
    tr/n ≤ (K-1)/(n-1) + d*(x + √x + t/2) := by
  have hn' : 0 < n := by linarith only [hn]
  have h : K - d = n * ((K-1)/(n-1)) := by
    rw [hd]
    have hne := (sub_pos.mpr hn).ne'
    field_simp
    ring
  rw [div_le_iff₀ hn']
  linarith only [hblock, h, hj, hv]

section Averages

variable {ι : Type*} [Fintype ι] (w : ι → ℝ)

private lemma avg_add (f g : ι → ℝ) :
    ∑ i, w i * (f i + g i) = (∑ i, w i * f i) + ∑ i, w i * g i := by
  simp only [mul_add, Finset.sum_add_distrib]

private lemma avg_mul (a : ℝ) (f : ι → ℝ) :
    ∑ i, w i * (a * f i) = a * ∑ i, w i * f i := by
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

private lemma avg_const (hw : ∑ i, w i = 1) (a : ℝ) :
    ∑ i, w i * a = a := by rw [← Finset.sum_mul, hw, one_mul]

lemma avg_sqrt (x : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (h₁ : ∑ i, w i = 1)
    (hx : ∀ i, 0 ≤ x i) : ∑ i, w i * √(x i) ≤ √(∑ i, w i * x i) := by
  have h := weighted_cauchy w (fun i => √(x i)) (fun _ => 1) x hw
    (fun _ => zero_le_one) hx (by intro i; rw [Real.sq_sqrt (hx i), one_mul])
  simpa only [mul_one, h₁, one_mul] using h

/-- Jensen for the actual square-root price function, allowing an upper
endpoint rather than the exact mean. -/
lemma Band.avg_M (p : Band) (z : ι → ℝ) (hw : ∀ i, 0 ≤ w i)
    (h₁ : ∑ i, w i = 1) (hz : ∀ i, 0 ≤ z i) (hμ : ∑ i, w i * z i ≤ p.μ) :
    ∑ i, w i * p.M (z i) ≤ p.M p.μ := by
  have hs (i) : 0 ≤ p.s (z i) := by
    have := hz i
    unfold s
    positivity
  have hroot := avg_sqrt w (fun i => p.s (z i)) hw h₁ hs
  have hs' : ∑ i, w i * p.s (z i) = p.s (∑ i, w i * z i) := by
    have h (y : ℝ) : p.s y = (2/p.α^2)*y := by unfold s; ring
    simp only [h, avg_mul]
  rw [hs'] at hroot
  have he (y : ℝ) : p.M y = p.M 0 + (2*p.factor/p.t₂)*√(p.s y) +
      (p.factor/p.t₂^2)*p.s y := by
    have h₀ : p.s 0 = 0 := by simp [s]
    unfold M
    rw [h₀, Real.sqrt_zero]
    ring
  refine le_trans ?_ (p.M_mono hμ)
  conv_lhs => enter [2, i, 2]; rw [he]
  rw [he (∑ i, w i * z i), avg_add, avg_add, avg_const w h₁, avg_mul, avg_mul, hs']
  exact add_le_add (add_le_add (le_refl _) (mul_le_mul_of_nonneg_left hroot
    (div_nonneg (mul_nonneg (by norm_num) p.factor_pos.le) p.t₂_pos.le))) (le_refl _)

lemma Band.avg_Z (p : Band) (z : ι → ℝ) {a b : ℝ} (ha : 0 ≤ a)
    (h₁ : ∑ i, w i = 1) (hμ : ∑ i, w i * z i ≤ p.μ) :
    ∑ i, w i * p.Z a b (z i) ≤ p.Z a b p.μ := by
  refine le_trans ?_ (p.Z_mono ha hμ)
  have h (y : ℝ) : p.Z a b y = ((1 + a*p.r/p.t₂)/(p.α^2*p.γ))*y + b*p.r^2 := by
    unfold Z
    ring
  simp only [h, avg_add, avg_const w h₁, avg_mul, le_refl]

/-- Jensen and the block trace estimate produce the affine exceptional
charge, including the `T/2` term that is absent in the large split. -/
theorem Band.avg_finite_error (p : Band) (z x t e : ι → ℝ) {u T : ℝ} (hu : 1 ≤ u)
    (hw : ∀ i, 0 ≤ w i) (h₁ : ∑ i, w i = 1)
    (hz : ∀ i, 0 ≤ z i) (hx : ∀ i, 0 ≤ x i)
    (hμ : ∑ i, w i * z i ≤ p.μ) (hx' : ∑ i, w i * x i ≤ p.x)
    (ht : ∑ i, w i * t i = T)
    (he : ∀ i, e i ≤ p.M (z i) - p.M 0 +
      p.factor * ((u-1)/(1/p.r-1) + t i/2 + x i + √(x i)) / p.t₂) :
    ∑ i, w i * e i ≤ (p.finite u hu).E T := by
  have hM := p.avg_M w z hw h₁ hz hμ
  have hroot := (avg_sqrt w x hw h₁ hx).trans (Real.sqrt_le_sqrt hx')
  let a := (u-1)/(1/p.r-1)
  have h (i) : e i ≤ p.M (z i) + (-p.M 0) +
      (p.factor / p.t₂) * (a + (1/2)*t i + x i + √(x i)) := by
    refine (he i).trans_eq ?_
    unfold a
    ring
  refine (Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h i) (hw i)).trans ?_
  rw [avg_add, avg_add, avg_const w h₁, avg_mul, avg_add, avg_add, avg_add,
    avg_const w h₁, avg_mul, ht, p.finite_error hu]
  have hsum := add_le_add (add_le_add (le_refl (a + 1/2*T)) hx') hroot
  have hu' := mul_le_mul_of_nonneg_left hsum (div_nonneg p.factor_pos.le p.t₂_pos.le)
  refine (add_le_add (add_le_add hM (le_refl _)) hu').trans_eq ?_
  unfold a
  ring

/-- In the large split the exceptional term contains a constant rather
than a transverse trace. -/
theorem Band.avg_large_error (p : Band) (z e : ι → ℝ) {T : ℝ}
    (hw : ∀ i, 0 ≤ w i) (h₁ : ∑ i, w i = 1)
    (hz : ∀ i, 0 ≤ z i) (hμ : ∑ i, w i * z i ≤ p.μ)
    (he : ∀ i, e i ≤ p.M (z i) - p.M 0 + p.factor/p.t₂) :
    ∑ i, w i * e i ≤ p.large.E T := by
  have h (i) : e i ≤ p.M (z i) + (-p.M 0 + p.factor/p.t₂) := by
    linarith only [he i]
  refine (Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h i) (hw i)).trans ?_
  rw [avg_add, avg_const w h₁, p.large_error]
  linarith only [p.avg_M w z hw h₁ hz hμ]

end Averages

/-- Eliminate the normalized tail once both price comparisons are known. -/
theorem strict_covering {m q n δ₀ Ψ : ℝ} (hq : 0 < q) (hn : 0 < n)
    (hregular : q*Ψ/n - 1 ≤ δ₀) (hscore : δ₀ < m*q/n - 1) : Ψ < m := by
  have h := hregular.trans_lt hscore
  rw [sub_lt_sub_iff_right, div_lt_div_iff_of_pos_right hn, mul_comm q] at h
  exact lt_of_mul_lt_mul_right h hq.le

end SphericalCovering.SignedScore
