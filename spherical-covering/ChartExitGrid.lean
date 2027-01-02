module

public import ChartExitTail
public import ChartErrors

@[expose] public section

/-! # Scalar interval certificates for the concentration mesh

All derivative checks are comparisons after multiplication by the positive
first-moment speed. Thus neither an inverse change of variables nor the
derivative of a positive part is needed. -/
noncomputable section
namespace SphericalCovering.ChartExitGrid
open Real Set ChartConcentration ChartExitTail ChartIdent SignedTangent

variable {n : ℕ} {r a b c x y t D k j u v p e lo : ℝ} {F : ℝ → ℝ}

/-- Scalar test on one block. A block can also be a half-open tail. -/
def Block (s : Reference n) (F : ℝ → ℝ) (D : ℝ) (I : Set ℝ) : Prop :=
  ∀ c ∈ I, F c ^ 2 ≤ D^2 * exitP s c

variable {s : Reference n} {I J : Set ℝ}

theorem Block.mono (h : Block s F D I) (hJ : J ⊆ I) : Block s F D J :=
  fun _ hc => h _ (hJ hc)

theorem Block.union (h : Block s F D I) (h' : Block s F D J) : Block s F D (I ∪ J) :=
  fun _ hc => hc.elim (h _) (h' _)

theorem error {h : Initial n r} (he : 0 ≤ e) (hD : D^2*h.ref.fSq h.Δ ≤ e^2)
    (cover : ∀ c ∈ Ioo (-1:ℝ) 1, lo ≤ c → ∃ I, c ∈ I ∧ Block h.ref F D I) :
    Error h lo F e := by
  refine ⟨he,D,hD,?_⟩
  intro c hc hl
  obtain ⟨I,hI,hB⟩ := cover c hc hl
  exact hB c hI

/-- Endpoint-square hull test, including the case of a signed quantity. -/
theorem hull (hF : ∀ c ∈ I, F c ∈ Icc u v) (hp : ∀ c ∈ I, p ≤ exitP s c)
    (hu : u^2 ≤ D^2*p) (hv : v^2 ≤ D^2*p) : Block s F D I := by
  intro c hc
  have h := hF c hc
  apply le_trans _ (mul_le_mul_of_nonneg_left (hp c hc) (sq_nonneg D))
  rcases le_total 0 (F c) with h₁|h₁
  · exact (pow_le_pow_left₀ h₁ h.2 2).trans hv
  · exact (by simpa using pow_le_pow_left₀ (neg_nonneg.mpr h₁) (neg_le_neg h.1) 2 :
      F c^2 ≤ u^2).trans hu

/-- For the downward correction only the lower hull endpoint matters. -/
theorem deficitHull (hF : ∀ c ∈ I, u ≤ F c) (hp : ∀ c ∈ I, p ≤ exitP s c)
    (hu : max (v-u) 0 ^ 2 ≤ D^2*p) : Block s (fun c => max (v-F c) 0) D I := by
  intro c hc
  exact (pow_le_pow_left₀ (le_max_right _ _) (max_le_max (sub_le_sub_left (hF c hc) v)
    le_rfl) 2).trans (hu.trans (mul_le_mul_of_nonneg_left (hp c hc) (sq_nonneg D)))

private lemma mid (hx : x ∈ Ioo (-1:ℝ) 1) (hy : y ∈ Ioo (-1:ℝ) 1) (hc : c ∈ uIcc x y) :
    c ∈ Ioo (-1:ℝ) 1 :=
  ⟨(lt_min hx.1 hy.1).trans_le hc.1,hc.2.trans_lt (max_lt hx.2 hy.2)⟩

theorem curve_of_pointwise (hn : 3 < n) (h : ∀ z ∈ uIcc t c, CurvAt n t z k) :
    Curvature n (√(n:ℝ)*t) (√(n:ℝ)*c) (k/n) := by
  intro z hz
  have hp : 0 < √(n:ℝ) := by positivity
  have ha : z/√(n:ℝ) ∈ uIcc t c := by
    rw [mem_uIcc]
    simp only [le_div_iff₀ hp,div_le_iff₀ hp,mul_comm _ (√(n:ℝ))]
    exact mem_uIcc.mp hz
  have he := h _ ha
  unfold CurvAt at he
  rwa [mul_div_cancel₀ _ hp.ne'] at he

theorem curve_zero (hn : 3 < n) (ht : t ∈ Ioo (-1:ℝ) 1) (hc : c ∈ Ioo (-1:ℝ) 1) :
    Curvature n (√(n:ℝ)*t) (√(n:ℝ)*c) (0/n) := by
  apply curve_of_pointwise hn
  intro z hz
  rw [curvAt_iff hn ht (mid ht hc hz)]
  simpa using (div_pos (psi_pos n (mid ht hc hz).2) (psi_pos n ht.2)).le

/-- The supporting line at any exit, not just the reference. -/
theorem support (hn : 3 < n) (ht : t ∈ Ioo (-1:ℝ) 1) (s : Reference n) :
    ∃ d : ℝ, ∀ c ∈ Ioo (-1:ℝ) 1, d*(exitH (n-1) c-exitH (n-1) t) ≤ exitP s c-exitP s t := by
  refine ⟨exitPsi n t/s.ψ*(1/(exitH (n-1) t-t))-s.C*(s.l+s.h*exitSlope n t),?_⟩
  intro c hc
  have hp := psi_pos n ht.2
  have hu := mul_le_mul_of_nonneg_left (psi_tangent hn ht hc (curve_zero hn ht hc))
    (div_pos hp s.ψpos).le
  have hb := mul_nonneg (mul_pos s.Cpos s.hpos).le (ell_tangent hn ht hc)
  have he : exitPsi n t/s.ψ*(exitPsi n c/exitPsi n t) = exitPsi n c/s.ψ := by field_simp
  rw [mul_sub,mul_sub,he] at hu
  unfold exitP
  linarith only [hu,hb]

variable (h : Initial n r)

lemma ref_mem : h.t ∈ Ioo (-1:ℝ) 1 := ⟨lt_of_lt_of_le (by norm_num) h.ht.1,h.ht.2⟩

lemma ref_slope : h.ref.C*(h.ref.l+h.ref.h*h.ref.b) = 1/(h.ref.h-h.t) := by
  have hp := add_pos h.ref.lpos (mul_pos h.ref.hpos h.ref.bpos)
  change 1/((h.ref.h-h.t)*(h.ref.l+h.ref.h*h.ref.b))*(h.ref.l+h.ref.h*h.ref.b) = _
  rw [← div_div,div_mul_cancel₀ _ hp.ne']

lemma price_eq (c : ℝ) : exitP h.ref c =
    (exitPsi n c/exitPsi n h.t-1-1/(exitH (n-1) h.t-h.t)*(exitH (n-1) c-exitH (n-1) h.t))+
    h.ref.C*h.ref.h*(exitEll n c-exitEll n h.t+exitSlope n h.t*(exitH (n-1) c-exitH (n-1) h.t)) := by
  change exitP h.ref c = (exitPsi n c/h.ref.ψ-1-1/(h.ref.h-h.t)*(exitH (n-1) c-h.ref.h))+
    h.ref.C*h.ref.h*(exitEll n c-h.ref.l+h.ref.b*(exitH (n-1) c-h.ref.h))
  rw [← ref_slope h,exitP]
  ring

theorem price_nonneg (hc : c ∈ Ioo (-1:ℝ) 1) : 0 ≤ exitP h.ref c := by
  rw [price_eq]
  exact add_nonneg (by simpa using psi_tangent h.dim (ref_mem h) hc (curve_zero h.dim (ref_mem h) hc))
    (mul_nonneg (mul_pos h.ref.Cpos h.ref.hpos).le (ell_tangent h.dim (ref_mem h) hc))

lemma price_ref : exitP h.ref h.t = 0 := by
  rw [price_eq]
  simp [(psi_pos n h.ht.2).ne']

/-- The closer endpoint is a lower bound, including on the negative side. -/
theorem nearer (hc : c ∈ Ioo (-1:ℝ) 1) (hx : x ∈ uIcc h.t c) :
    exitP h.ref x ≤ exitP h.ref c := by
  have ht := ref_mem h
  have hx' := mid ht hc hx
  obtain ⟨d,hd⟩ := support h.dim hx' h.ref
  have hm := H_mono (by have := h.dim; omega : 2 < n-1)
  have hl := hd _ ht
  rw [price_ref] at hl
  have hr := hd _ hc
  have hpc := price_nonneg h hc
  rcases mem_uIcc.mp hx with hx|hx
  · rcases le_total 0 d with hd|hd
    · linarith only [hr,mul_nonneg hd (sub_nonneg.mpr (hm hx' hc hx.2))]
    · linarith only [hl,hpc,mul_nonneg_of_nonpos_of_nonpos hd (sub_nonpos.mpr (hm ht hx' hx.1))]
  · rcases le_total 0 d with hd|hd
    · linarith only [hl,hpc,mul_nonneg hd (sub_nonneg.mpr (hm hx' ht hx.2))]
    · linarith only [hr,mul_nonneg_of_nonpos_of_nonpos hd (sub_nonpos.mpr (hm hc hx' hx.1))]

/-- A whole off-reference block can use the same endpoint comparison. -/
theorem off (hF : ∀ c ∈ I, F c ∈ Icc u v) (hin : I ⊆ Ioo (-1:ℝ) 1)
    (hx : ∀ c ∈ I, x ∈ uIcc h.t c) (hp : p ≤ exitP h.ref x)
    (hu : u^2 ≤ D^2*p) (hv : v^2 ≤ D^2*p) : Block h.ref F D I :=
  hull hF (fun c hc => hp.trans (nearer h (hin hc) (hx c hc))) hu hv

theorem tail_floor (hx : x ∈ Ioo (0:ℝ) 1) (hc : c ∈ Ico x 1) :
    exitPsi n x/h.ref.ψ-1+h.ref.C*(h.ref.h/(n:ℝ)-h.ref.l) ≤ exitP h.ref c := by
  have hc' : c ∈ Ioo (-1:ℝ) 1 := ⟨by linarith [hx.1,hc.1],hc.2⟩
  have hq := psi_mono h.dim (show x ∈ Ioo (-1:ℝ) 1 from ⟨by linarith [hx.1],hx.2⟩) hc' hc.1
  have hh := exitH_bounds (by have := h.dim; omega : 0 < n-1) ⟨hx.1.le.trans hc.1,hc.2⟩
  unfold exitP
  refine add_le_add (sub_le_sub ?_ le_rfl) (mul_le_mul_of_nonneg_left ?_ h.ref.Cpos.le)
  · exact div_le_div_of_nonneg_right hq h.ref.ψpos.le
  · rw [div_eq_mul_inv]
    exact sub_le_sub (mul_le_mul_of_nonneg_left (ell_lower h.dim hc') h.ref.hpos.le)
      (mul_le_of_le_one_right h.ref.lpos.le hh.2)

/-! ## Price and derivative comparisons in the reference window -/

def rate (n : ℕ) (z : ℝ) := speed n (√(n:ℝ)*z)

lemma rate_pos (hn : 3 < n) (hc : c ∈ Ioo (-1:ℝ) 1) : 0 < rate n c :=
  speed_pos (by exact_mod_cast hn : (3:ℝ) < n) (band_cos (by positivity) hc)

lemma mean_deriv (hn : 3 < n) (hc : c ∈ Ioo (-1:ℝ) 1) :
    HasDerivAt (exitH (n-1)) (rate n c) c := by
  have hp : 0 < (n:ℝ) := by positivity
  have hs := sqrt_pos.mpr hp
  have hd := ((H_deriv (by exact_mod_cast hn : (3:ℝ) < n) (band_cos hp hc)).comp c
    ((hasDerivAt_id' c).const_mul (√(n:ℝ)))).div_const (√(n:ℝ))
  rw [mul_one,mul_div_cancel_right₀ _ hs.ne'] at hd
  apply hd.congr_of_eventuallyEq
  filter_upwards [isOpen_Ioo.mem_nhds hc] with z hz
  exact (div_eq_iff hs.ne').mpr (by rw [mul_comm]; exact H_cos hn hz) |>.symm

lemma ell_deriv (hn : 3 < n) (hc : c ∈ Ioo (-1:ℝ) 1) :
    HasDerivAt (exitEll n) (-exitSlope n c*rate n c) c := by
  have hp : 0 < (n:ℝ) := by positivity
  have hs := sqrt_pos.mpr hp
  have hd := ((L_deriv (by exact_mod_cast hn : (3:ℝ) < n) (band_cos hp hc)).comp c
    ((hasDerivAt_id' c).const_mul (√(n:ℝ)))).div_const (√(n:ℝ))
  rw [mul_one,mul_div_cancel_right₀ _ hs.ne',slope_cos hn hc] at hd
  apply hd.congr_of_eventuallyEq
  filter_upwards [isOpen_Ioo.mem_nhds hc] with z hz
  exact (div_eq_iff hs.ne').mpr (by rw [mul_comm]; exact L_cos hn hz) |>.symm

lemma rise {g : ℝ → ℝ} (hxy : x ≤ y)
    (hd : ∀ z ∈ Icc x y, ∃ d, HasDerivAt g d z ∧ 0 ≤ d) : g x ≤ g y := by
  have hc : ContinuousOn g (Icc x y) := by
    intro z hz
    obtain ⟨_,h',_⟩ := hd z hz
    exact h'.continuousAt.continuousWithinAt
  apply monotoneOn_of_deriv_nonneg (convex_Icc x y) hc _ _ (left_mem_Icc.mpr hxy)
    (right_mem_Icc.mpr hxy) hxy
  · intro z hz
    obtain ⟨_,h',_⟩ := hd z (interior_subset hz)
    exact h'.differentiableAt.differentiableWithinAt
  · intro z hz
    obtain ⟨_,h',hd'⟩ := hd z (interior_subset hz)
    rwa [h'.deriv]

/-- Optional bonus from the second derivative of the transverse moment.
The zero bonus needs no differentiability check. -/
def Bonus (n : ℕ) (j : ℝ) (I : Set ℝ) : Prop :=
  j = 0 ∨ ∀ z ∈ I, ∃ d, HasDerivAt (exitSlope n) d z ∧ 2*j*rate n z ≤ -d

theorem ell_floor (hn : 3 < n) (ht : t ∈ Ioo (-1:ℝ) 1) (hc : c ∈ Ioo (-1:ℝ) 1)
    (hI : uIcc t c ⊆ I) (hb : Bonus n j I) :
    j*(exitH (n-1) c-exitH (n-1) t)^2 ≤
      exitEll n c-exitEll n t+exitSlope n t*(exitH (n-1) c-exitH (n-1) t) := by
  rcases hb with rfl|hb
  · simpa using ell_tangent hn ht hc
  let f := fun z => exitSlope n t-exitSlope n z-2*j*(exitH (n-1) z-exitH (n-1) t)
  let g := fun z => exitEll n z + exitSlope n t*(exitH (n-1) z-exitH (n-1) t)
    - j*(exitH (n-1) z-exitH (n-1) t)^2
  have hm {x y : ℝ} (hxy : x ≤ y) (hsub : Icc x y ⊆ uIcc t c) : f x ≤ f y := by
    apply rise hxy
    intro z hz
    obtain ⟨d,hd,hle⟩ := hb z (hI (hsub hz))
    exact ⟨_,(hd.const_sub _).sub (((mean_deriv hn (mid ht hc (hsub hz))).sub_const _).const_mul _),
      sub_nonneg.mpr hle⟩
  have hd (z) (hz : z ∈ uIcc t c) : HasDerivAt g (f z * rate n z) z := by
    have hz' := mid ht hc hz
    have hv := (mean_deriv hn hz').sub_const (exitH (n-1) t)
    refine (((ell_deriv hn hz').add (hv.const_mul _)).sub ((hv.pow 2).const_mul _)).congr_deriv ?_
    dsimp [f]; ring
  have hf : f t = 0 := by simp [f]
  suffices g t ≤ g c by
    simp only [g,sub_self,mul_zero,add_zero,zero_pow (by decide : 2 ≠ 0),sub_zero] at this
    linarith only [this]
  rcases le_total t c with htc|hct
  · apply rise htc
    intro z hz
    have hi : Icc t c ⊆ uIcc t c := by rw [uIcc_of_le htc]
    have he := hm hz.1 ((Icc_subset_Icc le_rfl hz.2).trans hi)
    rw [hf] at he
    exact ⟨_,hd z (hi hz),mul_nonneg he (rate_pos hn (mid ht hc (hi hz))).le⟩
  apply neg_le_neg_iff.mp
  apply rise (g := fun z => -g z) hct
  intro z hz
  have hi : Icc c t ⊆ uIcc t c := by rw [uIcc_of_ge hct]
  have he := hm hz.2 ((Icc_subset_Icc hz.1 le_rfl).trans hi)
  rw [hf] at he
  exact ⟨_,(hd z (hi hz)).neg,neg_nonneg.mpr
    (mul_nonpos_of_nonpos_of_nonneg he (rate_pos hn (mid ht hc (hi hz))).le)⟩

structure Window (h : Initial n r) (I : Set ℝ) (k j : ℝ) : Prop where
  inside : I ⊆ Ioo (-1:ℝ) 1
  segment : ∀ c ∈ I, uIcc h.t c ⊆ I
  psi : ∀ z ∈ I, CurvAt n h.t z k
  ell : Bonus n j I

variable {h}

theorem Window.floor (w : Window h I k j) (hc : c ∈ I) :
    (k+h.ref.C*h.ref.h*j)*(exitH (n-1) c-exitH (n-1) h.t)^2 ≤ exitP h.ref c := by
  have he := psi_tangent h.dim (ref_mem h) (w.inside hc)
    (curve_of_pointwise h.dim (fun z hz => w.psi z (w.segment c hc hz)))
  have hl := ell_floor h.dim (ref_mem h) (w.inside hc) (w.segment c hc) w.ell
  rw [price_eq]
  linarith only [he,mul_le_mul_of_nonneg_left hl (mul_pos h.ref.Cpos h.ref.hpos).le]

/-- Derivative hull after multiplying through by the first-moment speed. -/
def Derivs (n : ℕ) (F : ℝ → ℝ) (I : Set ℝ) (u v : ℝ) : Prop :=
  ∀ z ∈ I, ∃ d, HasDerivAt F d z ∧ u*rate n z ≤ d ∧ d ≤ v*rate n z

theorem Derivs.secant (d : Derivs n F I u v) (hn : 3 < n) (hi : I ⊆ Ioo (-1:ℝ) 1)
    (hxy : x ≤ y) (hsub : Icc x y ⊆ I) :
    F y-F x ∈ Icc (u*(exitH (n-1) y-exitH (n-1) x)) (v*(exitH (n-1) y-exitH (n-1) x)) := by
  constructor
  · have he : F x-u*exitH (n-1) x ≤ F y-u*exitH (n-1) y := by
      apply rise (g := fun z => F z-u*exitH (n-1) z) hxy
      intro z hz
      obtain ⟨_,hd,hl,_⟩ := d z (hsub hz)
      exact ⟨_,hd.sub ((mean_deriv hn (hi (hsub hz))).const_mul u),sub_nonneg.mpr hl⟩
    linarith only [he]
  · have he : v*exitH (n-1) x-F x ≤ v*exitH (n-1) y-F y := by
      apply rise (g := fun z => v*exitH (n-1) z-F z) hxy
      intro z hz
      obtain ⟨_,hd,_,hr⟩ := d z (hsub hz)
      exact ⟨_,((mean_deriv hn (hi (hsub hz))).const_mul v).sub hd,sub_nonneg.mpr hr⟩
    linarith only [he]

theorem Derivs.square (d : Derivs n F I (-v) v) (hn : 3 < n) (hi : I ⊆ Ioo (-1:ℝ) 1)
    (hI : uIcc t c ⊆ I) :
    (F c-F t)^2 ≤ v^2*(exitH (n-1) c-exitH (n-1) t)^2 := by
  rcases le_total t c with hl|hl
  · rw [uIcc_of_le hl] at hI
    have hs := d.secant hn hi hl hI
    nlinarith only [mul_nonneg (sub_nonneg.mpr hs.1) (sub_nonneg.mpr hs.2)]
  · rw [uIcc_of_ge hl] at hI
    have hs := d.secant hn hi hl hI
    nlinarith only [mul_nonneg (sub_nonneg.mpr hs.1) (sub_nonneg.mpr hs.2)]

theorem Window.near (w : Window h I k j) (d : Derivs n F I (-v) v)
    (hv : v^2 ≤ D^2*(k+h.ref.C*h.ref.h*j)) :
    Block h.ref (fun c => F c-F h.t) D I := by
  intro c hc
  have he := d.square h.dim w.inside (w.segment c hc)
  exact he.trans ((mul_le_mul_of_nonneg_right hv (sq_nonneg _)).trans
    (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (w.floor hc) (sq_nonneg D)))

/-- Only the lower derivative bound is needed on the right. On the left
the deficit is identically zero by the strict order of `κ₁`. -/
theorem Window.deficit (w : Window h I k j) (hI : ∀ c ∈ I, 0 ≤ c)
    (d : ∀ z ∈ I, h.t ≤ z → ∃ d, HasDerivAt (kappaOne n) d z ∧ -v*rate n z ≤ d)
    (hv : v^2 ≤ D^2*(k+h.ref.C*h.ref.h*j)) :
    Block h.ref (fun c => max (kappaOne n h.t-kappaOne n c) 0) D I := by
  intro c hc
  dsimp only
  have hp := mul_nonneg (sq_nonneg D) (price_nonneg h (w.inside hc))
  rcases le_total c h.t with hl|hl
  · rw [kappaOne_no_left_deficit (by have := h.dim; omega : 3 ≤ n) (hI c hc) hl h.ht.2]
    simpa using hp
  have hi := w.segment c hc
  rw [uIcc_of_le hl] at hi
  have he : kappaOne n h.t+v*exitH (n-1) h.t ≤ kappaOne n c+v*exitH (n-1) c := by
    apply rise (g := fun z => kappaOne n z+v*exitH (n-1) z) hl
    intro z hz
    obtain ⟨_,hd,hd'⟩ := d z (hi hz) hz.1
    exact ⟨_,hd.add ((mean_deriv h.dim (w.inside (hi hz))).const_mul v),by linarith only [hd']⟩
  rcases le_total (kappaOne n h.t-kappaOne n c) 0 with hs|hs
  · rw [max_eq_right hs]
    simpa using hp
  rw [max_eq_left hs]
  have hx : kappaOne n h.t-kappaOne n c ≤ v*(exitH (n-1) c-exitH (n-1) h.t) := by linarith only [he]
  have hl' := pow_le_pow_left₀ hs hx 2
  rw [mul_pow] at hl'
  exact hl'.trans ((mul_le_mul_of_nonneg_right hv (sq_nonneg _)).trans
    (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (w.floor hc) (sq_nonneg D)))

/-! ## Explicit cell data for the window checks -/

/-- The zeroth-order enclosure is an endpoint hull even on signed cells. -/
theorem endpoints (hn : 3 < n) (ha : a ∈ Ioo (-1:ℝ) 1) (hb : b ∈ Ioo (-1:ℝ) 1)
    (hc : c ∈ Icc a b) :
    exitH (n-1) c ∈ Icc (exitH (n-1) a) (exitH (n-1) b) ∧
    exitH n c ∈ Icc (exitH n a) (exitH n b) ∧
    exitPsi n c ∈ Icc (exitPsi n a) (exitPsi n b) ∧
    exitEll n c ∈ Icc (exitEll n b) (exitEll n a) ∧
    exitH (n-1) c-c ∈ Icc (exitH (n-1) b-b) (exitH (n-1) a-a) := by
  have hi : c ∈ Ioo (-1:ℝ) 1 := ⟨ha.1.trans_le hc.1,hc.2.trans_lt hb.2⟩
  have hm := H_mono (by omega : 2 < n-1)
  have hH := H_mono (by omega : 2 < n)
  have hg := gap_anti (by omega : 2 < n-1)
  exact ⟨⟨hm ha hi hc.1,hm hi hb hc.2⟩,⟨hH ha hi hc.1,hH hi hb hc.2⟩,
    ⟨psi_mono hn ha hi hc.1,psi_mono hn hi hb hc.2⟩,
    ⟨ell_anti hn hi hb hc.2,ell_anti hn ha hi hc.1⟩,⟨hg hi hb hc.2,hg ha hi hc.1⟩⟩

/-- The price test on a positive cell involves just the moments and the
positive gap; the first-moment rate is given by `speed_cos`. -/
theorem curvature_cell (hn : 3 < n) (ht : t ∈ Ioo (-1:ℝ) 1) (hc : c ∈ Ico (0:ℝ) 1) :
    CurvAt n t c k ↔ 2*k*(((n:ℝ)-1)*exitH (n-1) c*excess (exitH (n-1)) c)*
      (exitH (n-1) c-c)^2 ≤ exitPsi n c/exitPsi n t := by
  rw [curvAt_iff hn ht ⟨by linarith [hc.1],hc.2⟩,speed_cos hn hc]

def dH (n : ℕ) (c : ℝ) := n*exitH n c*excess (exitH n) c

def dOne (n : ℕ) (c : ℝ) :=
  -(dH n c*excess (exitH (n-1)) c+exitH n c*riccati ((n:ℝ)-1) c (excess (exitH (n-1)) c))

def dTwo (n : ℕ) (c : ℝ) :=
  -(dH n c*exitEll n c+exitH n c*(-exitSlope n c*rate n c))

def dLine (n : ℕ) (c : ℝ) :=
  (-dOne n c*exitH (n-1) c-exitH n c*excess (exitH (n-1)) c*rate n c)/exitH (n-1) c^2

def dSlope (n : ℕ) (c : ℝ) :=
  (dTwo n c*(exitH n c*(exitH (n-1) c-c))-kappaTwo n c*
    (dH n c*(exitH (n-1) c-c)+exitH n c*(rate n c-1)))/(exitH n c*(exitH (n-1) c-c))^2

structure Derivatives (n : ℕ) (c : ℝ) : Prop where
  axial : HasDerivAt (exitH n) (dH n c) c
  one : HasDerivAt (kappaOne n) (dOne n c) c
  two : HasDerivAt (kappaTwo n) (dTwo n c) c
  line : HasDerivAt (exitL n) (dLine n c) c
  slope : HasDerivAt (exitSlope n) (dSlope n c) c

/-- No derivatives are left as hypotheses in the positive window. -/
theorem derivatives (hn : 3 < n) (hc : c ∈ Ico (0:ℝ) 1) : Derivatives n c := by
  have hi : c ∈ Ioo (-1:ℝ) 1 := ⟨by linarith [hc.1],hc.2⟩
  have hH := exitH_deriv (by omega : 0 < n) hc
  have hm := mean_deriv hn hi
  have he := exitH_deriv (by omega : 0 < n-1) hc
  rw [Nat.cast_sub (by omega : 1 ≤ n),Nat.cast_one] at he
  have hx := hH.fun_mul (excess_deriv hc he)
  have h₁ : HasDerivAt (kappaOne n) (dOne n c) c := hx.const_sub _
  have h₂ : HasDerivAt (kappaTwo n) (dTwo n c) c := (hH.fun_mul (ell_deriv hn hi)).const_sub _
  have hp := (exitH_bounds (by omega : 0 < n-1) hc).1
  have hq := (exitH_bounds (by omega : 0 < n) hc).1
  refine ⟨hH,h₁,h₂,?_,?_⟩
  · unfold dLine dOne
    rw [neg_neg]
    exact hx.fun_div hm (hc.1.trans_lt hp).ne'
  · exact h₂.fun_div (hH.fun_mul (hm.fun_sub (hasDerivAt_id' c)))
      (mul_pos (hc.1.trans_lt hq) (sub_pos.mpr hp)).ne'

theorem bonus_of_bound (hn : 3 < n) (hi : I ⊆ Ico (0:ℝ) 1)
    (hd : ∀ c ∈ I, 2*j*rate n c ≤ -dSlope n c) : Bonus n j I :=
  Or.inr fun c hc => ⟨_,(derivatives hn (hi hc)).slope,hd c hc⟩

theorem derivs_of_bound {d : ℝ → ℝ} (hf : ∀ c ∈ I, HasDerivAt F (d c) c)
    (hd : ∀ c ∈ I, d c ∈ Icc (u*rate n c) (v*rate n c)) : Derivs n F I u v :=
  fun c hc => ⟨_,hf c hc,hd c hc⟩

theorem Derivatives.transverse (d : Derivatives n c) (m : ℝ) :
    HasDerivAt (fun z => exitH n z-m*exitL n z) (dH n c-m*dLine n c) c :=
  d.axial.fun_sub (d.line.const_mul m)

theorem Derivatives.correction (d : Derivatives n c) (m : ℝ) :
    HasDerivAt (fun z => kappaTwo n z-m*kappaOne n z) (dTwo n c-m*dOne n c) c :=
  d.two.fun_sub (d.one.const_mul m)

theorem Window.kappa (w : Window h I k j) (hi : I ⊆ Ico (0:ℝ) 1)
    (hd : ∀ z ∈ I, h.t ≤ z → -v*rate n z ≤ dOne n z)
    (hv : v^2 ≤ D^2*(k+h.ref.C*h.ref.h*j)) :
    Block h.ref (fun c => max (kappaOne n h.t-kappaOne n c) 0) D I :=
  w.deficit (fun _ hc => (hi hc).1)
    (fun z hz ht => ⟨_,(derivatives h.dim (hi hz)).one,hd z hz ht⟩) hv

end SphericalCovering.ChartExitGrid
end
