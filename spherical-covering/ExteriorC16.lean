module

public import ExteriorC14Tail
public import ExteriorBase

@[expose] public section
noncomputable section
namespace SphericalCovering.AngularLoss.Exterior.C16
open Real SignedTangent Set Filter Topology Diagonal C14 Slope

/-! Moment contribution to (C16). Use a common order, 182 exclusive, for
all derivatives. C14 bounds the second derivative directly; integrating
twice from the common initial conditions preserves cancellation. -/

variable {s : Strip} {n m j : ℕ} {K x : ℝ}

/-- Signed coefficients should be combined before using the two base
bounds. In particular an exactly cancelled coefficient costs no error. -/
def project (a : Affine) (t : ℝ) := a.c+a.u*base₀ t+a.v*base₁ t

theorem project_error (hn : 41 ≤ (n:ℝ)) (a : Affine) :
    |a.eval n-project a (1/n)| ≤ (|(a.u:ℝ)|+|(a.v:ℝ)|)/10^24 := by
  unfold Affine.eval project
  rw [show (a.c:ℝ)+a.u*moment n 0 0 0+a.v*moment n 0 1 0-
      (a.c+a.u*base₀ (1/(n:ℝ))+a.v*base₁ (1/(n:ℝ))) =
      a.u*(moment n 0 0 0-base₀ (1/(n:ℝ)))+a.v*(moment n 0 1 0-base₁ (1/(n:ℝ))) by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul]
  exact (add_le_add (mul_le_mul_of_nonneg_left (error₀ hn) (abs_nonneg _))
    (mul_le_mul_of_nonneg_left (error₁ hn) (abs_nonneg _))).trans_eq (by ring)

def delta (n m j : ℕ) (x : ℝ) := moment n x m j-series n m j 182 x

def delta' (n m j : ℕ) (x : ℝ) := -factor n m*(moment n x (m+2) (j+1)-series n (m+2) (j+1) 181 x)

lemma delta_deriv (hn : 41 ≤ (n:ℝ)) (hj : j ≤ m) (hx : x ∈ band n) :
    HasDerivAt (delta n m j) (delta' n m j x) x := by
  refine ((moment_deriv (by linarith) hx hj).sub (series_deriv n m j 181 x)).congr_deriv ?_
  rw [delta',mul_sub]
  rfl

lemma delta_second (hn : 41 ≤ (n:ℝ)) (hj : j ≤ m) (hx : x ∈ band n) :
    HasDerivAt (delta' n m j) (factor n m*factor n (m+2)*
      (moment n x (m+4) (j+2)-series n (m+4) (j+2) 180 x)) x := by
  have h := moment_deriv (by linarith : 3 < (n:ℝ)) hx (show j+1 ≤ m+2 by omega)
  refine ((h.sub (series_deriv n (m+2) (j+1) 180 x)).const_mul (-factor n m)).congr_deriv ?_
  unfold factor
  ring

private lemma control (hx : 0 ≤ x) {f g : ℝ → ℝ} {M : ℝ} (h₀ : f 0 = 0)
    (hd : ∀ y ∈ Icc 0 x, HasDerivAt f (g y) y) (h : ∀ y ∈ Icc 0 x, |g y| ≤ M) :
    |f x| ≤ M*x := by
  have hmono {u v : ℝ → ℝ} (hu : ∀ y ∈ Icc 0 x, HasDerivAt u (v y) y)
      (hv : ∀ y ∈ Icc 0 x, 0 ≤ v y) : u 0 ≤ u x := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 x)
      (fun y hy => (hu y hy).continuousAt.continuousWithinAt)
      (fun y hy => (hu y (interior_subset hy)).differentiableAt.differentiableWithinAt)
      (fun y hy => by rw [(hu y (interior_subset hy)).deriv];exact hv y (interior_subset hy))
      (left_mem_Icc.mpr hx) (right_mem_Icc.mpr hx) hx
  have hm (y : ℝ) : HasDerivAt (fun t => M*t) M y :=
    ((hasDerivAt_id' y).const_mul M).congr_deriv (mul_one _)
  have h₁ := hmono (u := fun y => M*y+f y) (v := fun y => M+g y)
    (fun y hy => (hm y).add (hd y hy)) (fun y hy => by linarith [(abs_le.mp (h y hy)).1])
  have h₂ := hmono (u := fun y => M*y-f y) (v := fun y => M-g y)
    (fun y hy => (hm y).sub (hd y hy)) (fun y hy => sub_nonneg.mpr (abs_le.mp (h y hy)).2)
  rw [abs_le]
  constructor <;> linarith

private lemma inside (hn : 41 ≤ (n:ℝ)) (hx : x ∈ Icc (0:ℝ) 2.1) : x ∈ band n :=
  ⟨(neg_neg_of_pos (sqrt_pos.mpr (by linarith : 0 < (n:ℝ)))).trans_le hx.1,
    hx.2.trans_lt (Real.lt_sqrt_of_sq_lt (by linarith))⟩

lemma bound₂ (hn : 41 ≤ (n:ℝ)) (hm : m ≤ 25) (hj : j ≤ m)
    (hx : x ∈ Icc (0:ℝ) 2.1) :
    |factor n m*factor n (m+2)*(moment n x (m+4) (j+2)-series n (m+4) (j+2) 180 x)| ≤
      20/10^24 := by
  have hf (k : ℕ) (hk : k ≤ 29) : factor n k ≤ 2 := by
    have hp : 0 < (n:ℝ) := by linarith
    have hk' : (k:ℝ) ≤ 29 := by exact_mod_cast hk
    unfold factor
    field_simp
    linarith
  rw [abs_mul,abs_of_pos (mul_pos (factor_pos _ _) (factor_pos _ _))]
  have he := (truncation (by linarith) (inside hn hx) hx.1 (by omega : j+2 ≤ m+4) 180).trans
    (tail180 hn (by omega) (by omega) hx.1 hx.2)
  exact (mul_le_mul (mul_le_mul (hf m (by omega)) (hf (m+2) (by omega))
    (factor_pos _ _).le (by norm_num)) he (abs_nonneg _) (by norm_num)).trans (by norm_num)

lemma bound₁ (hn : 41 ≤ (n:ℝ)) (hm : m ≤ 25) (hj : j ≤ m)
    (hx : x ∈ Icc (0:ℝ) 2.1) : |delta' n m j x| ≤ 42/10^24 := by
  have he : delta' n m j 0 = 0 := by simp [delta',series,Finset.sum_range_succ',coef]
  refine (control hx.1 he (g := fun y => factor n m*factor n (m+2)*
    (moment n y (m+4) (j+2)-series n (m+4) (j+2) 180 y))
    (fun _ hy => delta_second hn hj (inside hn ⟨hy.1,hy.2.trans hx.2⟩))
    (fun _ hy => bound₂ hn hm hj ⟨hy.1,hy.2.trans hx.2⟩)).trans ?_
  linarith only [hx.2]

private lemma bound₀ (hn : 41 ≤ (n:ℝ)) (hm : m ≤ 25) (hj : j ≤ m)
    (hx : x ∈ Icc (0:ℝ) 2.1) : |delta n m j x| ≤ 89/10^24 := by
  have he : delta n m j 0 = 0 := by simp [delta,series,Finset.sum_range_succ',coef]
  refine (control hx.1 he (g := delta' n m j)
    (fun _ hy => delta_deriv hn hj (inside hn ⟨hy.1,hy.2.trans hx.2⟩))
    (fun _ hy => bound₁ hn hm hj ⟨hy.1,hy.2.trans hx.2⟩)).trans ?_
  linarith only [hx.2]

local notation "I₀" => Set.Icc (0:ℝ) 1

theorem uniform (hs : s.Covers n K) (hm : m ≤ 25) (hj : j ≤ m) :
    Two (fun t => delta n m j (axis n K t)) (89/10^24) (89/10^24) (89/10^24) := by
  obtain ⟨hb,hb'⟩ := Axis.speed_bounds hs
  have hu := hb'.trans (by cases s <;> norm_num [Axis.cut] : Axis.cut s ≤ 2.1)
  have hx (t) (ht : t ∈ I₀) : axis n K t ∈ Icc (0:ℝ) 2.1 :=
    ⟨(axis_band hs ht).1,(mul_le_of_le_one_right hb ht.2).trans hu⟩
  let f (t : ℝ) := delta n m j (axis n K t)
  have hd (t) (ht : axis n K t ∈ band n) :
      HasDerivAt f (delta' n m j (axis n K t)*Axis.speed n K) t :=
    (delta_deriv hs.1 hj ht).comp t (Axis.axis_deriv t)
  have he (t) (ht : t ∈ I₀) : ∀ᶠ u in 𝓝 t, axis n K u ∈ band n :=
    (Axis.axis_deriv t).continuousAt.eventually (isOpen_Ioo.mem_nhds (axis_band hs ht).2)
  have hdd (t) (ht : t ∈ I₀) := by
    have h := ((delta_second hs.1 hj (axis_band hs ht).2).comp t (Axis.axis_deriv t)).mul_const
      (Axis.speed n K)
    exact h.congr_of_eventuallyEq (show deriv f =ᶠ[𝓝 t] _ from (he t ht).mono fun u hu => (hd u hu).deriv)
  refine ⟨⟨fun t ht => bound₀ hs.1 hm hj (hx t ht),
    fun t ht => (hd t (axis_band hs ht).2).differentiableAt,?_⟩,
    fun t ht => (he t ht).mono fun u hu => (hd u hu).differentiableAt,
    fun t ht => (hdd t ht).differentiableAt,?_⟩
  · intro t ht
    change |deriv f t| ≤ _
    rw [(hd t (axis_band hs ht).2).deriv,abs_mul,abs_of_nonneg hb]
    exact (mul_le_mul (bound₁ hs.1 hm hj (hx t ht)) hu hb (by norm_num)).trans (by norm_num)
  intro t ht
  change |deriv (deriv f) t| ≤ _
  rw [(hdd t ht).deriv,abs_mul,abs_mul,abs_of_nonneg hb]
  exact (mul_le_mul (mul_le_mul (bound₂ hs.1 hm hj (hx t ht)) hu hb (by norm_num))
    hu hb (by norm_num)).trans (by norm_num)

end SphericalCovering.AngularLoss.Exterior.C16
