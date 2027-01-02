module

public import ChartIdent
public import ChartExitLaw

@[expose] public section

/-! # Endpoint enclosures for spherical exits

The bounds on `L` and the first correction use a lower barrier for the
normalized mean excess. The cap coordinates in the curvature comparison
are converted back to the standardized first moment without differentiating
an inverse function. -/
noncomputable section
namespace SphericalCovering.ChartExitTail
open Real Set SignedTangent ChartConcentration ChartIdent

variable {n m : ℕ} {x y c t k : ℝ}

private lemma inside (hc : c ∈ Ico (0:ℝ) 1) : c ∈ Ioo (-1:ℝ) 1 :=
  ⟨lt_of_lt_of_le (by norm_num) hc.1,hc.2⟩

private lemma gap (hc : c ∈ Ico (0:ℝ) 1) : 0 < 1-c^2 := by nlinarith [hc.1,hc.2]

/-- Both axial means increase on the entire signed interval. -/
theorem H_mono (hm : 2 < m) : MonotoneOn (exitH m) (Ioo (-1:ℝ) 1) := by
  intro x hx y hy hxy
  have hn : 3 < m+1 := by omega
  have hn' : (3:ℝ) < ((m+1:ℕ):ℝ) := by exact_mod_cast hn
  have hp : 0 < ((m+1:ℕ):ℝ) := by positivity
  have h := (order hn' (band_cos hp hx) (band_cos hp hy)
    (mul_le_mul_of_nonneg_left hxy (sqrt_nonneg _))).2.1
  rw [H_cos hn hx,H_cos hn hy,Nat.add_sub_cancel] at h
  exact le_of_mul_le_mul_left h (sqrt_pos.mpr hp)

/-- In particular the adjacent density's mean excess has the opposite
monotonicity. This uses the increasing hazard of the actual cap law. -/
theorem gap_anti (hm : 2 < m) : AntitoneOn (fun x => exitH m x-x) (Ioo (-1:ℝ) 1) := by
  intro x hx y hy hxy
  have hm' : (2:ℝ) < m := by exact_mod_cast hm
  have he (c : ℝ) (hc : c ∈ Ioo (-1:ℝ) 1) :
      A 1 m c/q 1 m c = exitH m c-c := by
    have h := mean_exitH zero_lt_one hm hc
    rw [sqrt_one,one_mul,one_mul] at h
    rw [A,sub_div,h,mul_div_cancel_right₀ _ (q_pos zero_lt_one hm'
      (by simpa only [band,sqrt_one] using hc)).ne']
  change exitH m y-y ≤ exitH m x-x
  rw [← he x hx,← he y hy]
  exact excess_mono zero_lt_one hm' (by simpa only [band,sqrt_one] using hx)
    (by simpa only [band,sqrt_one] using hy) hxy

theorem ell_anti (hn : 3 < n) : AntitoneOn (exitEll n) (Ioo (-1:ℝ) 1) := by
  intro x hx y hy hxy
  have hp : 0 < (n:ℝ) := by positivity
  have h := (order (by exact_mod_cast hn : (3:ℝ) < n) (band_cos hp hx) (band_cos hp hy)
    (mul_le_mul_of_nonneg_left hxy (sqrt_nonneg _))).2.2
  rw [L_cos hn hx,L_cos hn hy] at h
  exact le_of_mul_le_mul_left h (sqrt_pos.mpr hp)

theorem psi_pos (n : ℕ) (hc : c < 1) : 0 < exitPsi n c :=
  div_pos (exitI_pos _ (by norm_num)) (exitI_pos _ hc)

private lemma total_pos (hn : 3 < n) : 0 < q n (n-1) (√(n:ℝ)*(-1)) := by
  have hp : 0 < (n:ℝ) := by positivity
  rw [mul_neg_one,q_total hn]
  have hn' : (3:ℝ) < n := by exact_mod_cast hn
  exact mul_pos (by norm_num) (q_pos hp (by linarith)
    ⟨neg_neg_of_pos (sqrt_pos.mpr hp),sqrt_pos.mpr hp⟩)

theorem psi_mono (hn : 3 < n) : MonotoneOn (exitPsi n) (Ioo (-1:ℝ) 1) := by
  intro x hx y hy hxy
  have hp : 0 < (n:ℝ) := by positivity
  have hn' : (3:ℝ) < n := by exact_mod_cast hn
  rw [← psi_cos hn hx,← psi_cos hn hy]
  exact div_le_div_of_nonneg_left (total_pos hn).le (q_pos hp (by linarith) (band_cos hp hy))
    (order hn' (band_cos hp hx) (band_cos hp hy) (mul_le_mul_of_nonneg_left hxy (sqrt_nonneg _))).1

/-- A constant barrier for the normalized residual life. Were it crossed,
`(1-c²)` times the difference would be decreasing into the endpoint. -/
theorem excess_lower (hn : 3 < n) : ∀ c ∈ Ico (0:ℝ) 1,
    1/((n:ℝ)+1) < excess (exitH (n-1)) c := by
  have hn' : (3:ℝ) < n := by exact_mod_cast hn
  have hp : 0 < (n:ℝ)+1 := by positivity
  have hm : 0 < n-1 := by omega
  let b := 1/((n:ℝ)+1)
  have hb : ((n:ℝ)+1)*b = 1 := mul_div_cancel₀ _ hp.ne'
  have h (c : ℝ) (hc : c ∈ Ico (0:ℝ) 1) : 0 < excess (exitH (n-1)) c :=
    div_pos (sub_pos.mpr (exitH_bounds hm hc).1) (gap hc)
  have he : ∀ c ∈ Ico (0:ℝ) 1, 0 < excess (exitH (n-1)) c - b := by
    apply positive_of_scaled_deriv
    · intro c hc
      have h₁ : b ≤ 1 := (div_le_one hp).mpr (by linarith)
      linarith only [h c hc,h₁]
    intro c hc
    have hd := exitH_deriv hm hc
    rw [Nat.cast_sub (by omega : 1 ≤ n),Nat.cast_one] at hd
    have hx := excess_deriv hc hd
    refine ⟨_,(((hasDerivAt_id' c).fun_pow 2).const_sub 1).fun_mul (hx.sub_const b),?_⟩
    intro hf
    change excess (exitH (n-1)) c - b ≤ 0 at hf
    have h₁ := mul_le_mul_of_nonneg_left (sub_nonpos.mp hf)
      (by linarith : 0 ≤ (n:ℝ)-1)
    have h₂ := mul_lt_mul_of_pos_right hc.2 (by unfold b; positivity : 0 < b)
    have h₃ := mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (h c hc).le (exitH_bounds hm hc).2)
      (by linarith : 0 ≤ (n:ℝ)-1)
    have h₄ : (1-c^2)*excess (exitH (n-1)) c = exitH (n-1) c-c := mul_div_cancel₀ _ (gap hc).ne'
    have h₅ := mul_div_cancel₀ (((n:ℝ)-1+2)*c*excess (exitH (n-1)) c+
      ((n:ℝ)-1)*(1-c^2)*excess (exitH (n-1)) c^2-1) (gap hc).ne'
    norm_num only [Nat.cast_ofNat,Nat.reduceSub,pow_one,mul_one,one_mul]
    unfold riccati
    linarith only [h₅,congrArg (fun z => ((n:ℝ)-1)*z*excess (exitH (n-1)) c) h₄,h₃,h₂,h₁,hb]
  exact fun _ hc => sub_pos.mp (he _ hc)

/-- In fact `H*g/d` alone dominates the requested lower bound for `L`. -/
theorem product_lower (hn : 3 < n) (hx : x ∈ Ioo (0:ℝ) 1) (hc : c ∈ Ico x 1) :
    x^2/((n:ℝ)+x^2) ≤ exitH n c * excess (exitH (n-1)) c := by
  have hn' : (3:ℝ) < n := by exact_mod_cast hn
  have hc' : c ∈ Ico (0:ℝ) 1 := ⟨hx.1.le.trans hc.1,hc.2⟩
  have hH := (exitH_bounds (by omega : 0 < n) hc').1
  have he := excess_lower hn _ hc'
  refine le_trans (b := x*(1/((n:ℝ)+1))) ?_ (mul_le_mul (hc.1.trans hH.le) he.le
    (by positivity) (hc'.1.trans hH.le))
  rw [← mul_div_assoc,mul_one,div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [mul_nonneg (mul_nonneg hx.1.le (sub_nonneg.mpr hx.2.le))
    (by linarith [hx.2] : 0 ≤ (n:ℝ)-x)]

structure Tail (n : ℕ) (x c : ℝ) : Prop where
  H : exitH n c ∈ Icc x 1
  ell : exitEll n c ∈ Icc (1/(n:ℝ)) (1/(n*x:ℝ))
  L : exitL n c ∈ Icc (x^2/((n:ℝ)+x^2)) (1/(n*x:ℝ))
  one : kappaOne n c ∈ Icc (0:ℝ) (((n:ℝ)-(n-2)*x^2)/(n*(n+x^2)))
  two : kappaTwo n c ∈ Icc (0:ℝ) ((1-x)/n)

theorem tail (hn : 3 < n) (hx : x ∈ Ioo (0:ℝ) 1) (hc : c ∈ Ico x 1) : Tail n x c := by
  have hn' : (3:ℝ) < n := by exact_mod_cast hn
  have hp : 0 < (n:ℝ) := by positivity
  have hx' := hx.1
  have hc' : c ∈ Ico (0:ℝ) 1 := ⟨hx.1.le.trans hc.1,hc.2⟩
  have hH := exitH_bounds (by omega : 0 < n) hc'
  have hh := exitH_bounds (by omega : 0 < n-1) hc'
  have h₁ := kappaOne_pos (by omega : 3 ≤ n) hc'
  have h₂ := kappaTwo_pos (by omega : 3 ≤ n) hc'
  have hℓ : 1/(n:ℝ) ≤ exitEll n c := by rw [one_div]; exact ell_lower hn (inside hc')
  have h₃ := product_lower hn hx hc
  have h₄ := mul_le_mul (hc.1.trans hH.1.le) hℓ (by positivity) (hc'.1.trans hH.1.le)
  refine ⟨⟨hc.1.trans hH.1.le,hH.2⟩,⟨hℓ,?_⟩,⟨?_,?_⟩,⟨h₁.le,?_⟩,⟨h₂.le,?_⟩⟩
  · rw [← div_div,le_div_iff₀ hx']
    exact (mul_le_mul_of_nonneg_left (hc.1.trans hH.1.le) (le_trans (by positivity) hℓ)).trans
      (by rw [mul_comm]; exact (sub_pos.mp h₂).le)
  · rw [exitL,le_div_iff₀ (hc'.1.trans_lt hh.1)]
    exact (mul_le_of_le_one_right (by positivity) hh.2).trans h₃
  · rw [exitL,← div_div]
    exact (div_le_div_of_nonneg_right (sub_pos.mp h₁).le (hc'.1.trans hh.1.le)).trans
      (div_le_div_of_nonneg_left (by positivity) hx' (hc.1.trans hh.1.le))
  · apply le_trans (sub_le_sub_left h₃ _ : kappaOne n c ≤ 1/(n:ℝ)-x^2/(n+x^2))
    field_simp
    linarith only [sq_nonneg x]
  · rw [kappaTwo,sub_div]
    rw [← mul_div_assoc,mul_one] at h₄
    exact sub_le_sub_left h₄ _

/-! ## Curvature of the normalized price -/

/-- Exact standardized curvature comparison at the cosine `c`, with price
normalized at an independent reference `t`. -/
def CurvAt (n : ℕ) (t c k : ℝ) : Prop :=
  let z := √(n:ℝ)*c
  2*(k/n)*speed n z ≤ q n (n-1) (√(n:ℝ)*t)*q n (n-1) z/A n (n-1) z^2

lemma curvAt_iff (hn : 3 < n) (ht : t ∈ Ioo (-1:ℝ) 1) (hc : c ∈ Ioo (-1:ℝ) 1) :
    CurvAt n t c k ↔
      2*k*speed n (√(n:ℝ)*c)*(exitH (n-1) c-c)^2 ≤ exitPsi n c/exitPsi n t := by
  have hp : 0 < (n:ℝ) := by positivity
  have hn' : (3:ℝ) < n := by exact_mod_cast hn
  have hm : 2 < (n:ℝ)-1 := by linarith
  have hz := band_cos hp hc
  have hq := q_pos hp hm hz
  have hA := A_pos hp hm hz
  have ht' := total_pos hn
  have he : A n (n-1) (√(n:ℝ)*c) = q n (n-1) (√(n:ℝ)*c)*√(n:ℝ)*(exitH (n-1) c-c) := by
    have h := H_cos hn hc
    rw [H,div_eq_iff hq.ne'] at h
    rw [A,h]; ring
  unfold CurvAt
  dsimp only
  rw [← psi_cos hn hc,← psi_cos hn ht,div_div_div_cancel_left₀ _ _ ht'.ne',
    le_div_iff₀ (sq_pos_of_pos hA),he,mul_pow,mul_pow,sq_sqrt hp.le,
    le_div_iff₀ hq]
  field_simp

lemma speed_cos (hn : 3 < n) (hc : c ∈ Ico (0:ℝ) 1) :
    speed n (√(n:ℝ)*c) = ((n:ℝ)-1)*exitH (n-1) c*excess (exitH (n-1)) c := by
  have hp : 0 < (n:ℝ) := by positivity
  have hn' : (3:ℝ) < n := by exact_mod_cast hn
  have hd := (H_deriv hn' (band_cos hp (inside hc))).comp c
    ((hasDerivAt_id' c).const_mul (√(n:ℝ)))
  have he := (exitH_deriv (by omega : 0 < n-1) hc).const_mul (√(n:ℝ))
  rw [Nat.cast_sub (by omega : 1 ≤ n),Nat.cast_one] at he
  have h := hd.unique (he.congr_of_eventuallyEq (by
    filter_upwards [isOpen_Ioo.mem_nhds (inside hc)] with z hz
    exact H_cos hn hz))
  rw [mul_one,mul_comm] at h
  exact mul_left_cancel₀ (sqrt_pos.mpr hp).ne' h

/-- The factor `1+c` is retained: `g ≤ 1-c` in the formula for `h_c`. -/
theorem speed_le (hn : 3 < n) (hc : c ∈ Ico (0:ℝ) 1) :
    speed n (√(n:ℝ)*c) ≤ ((n:ℝ)-1)/(1+c) := by
  have hn' : (3:ℝ) < n := by exact_mod_cast hn
  have hh := exitH_bounds (by omega : 0 < n-1) hc
  have hp : 0 < 1+c := by linarith [hc.1]
  have he : excess (exitH (n-1)) c ≤ 1/(1+c) := by
    rw [excess,div_le_div_iff₀ (gap hc) hp]
    linarith only [mul_le_mul_of_nonneg_right hh.2 hp.le]
  rw [speed_cos hn hc]
  refine (mul_le_mul (mul_le_of_le_one_right (by linarith : 0 ≤ (n:ℝ)-1) hh.2)
    he (div_nonneg (sub_nonneg.mpr hh.1.le) (gap hc).le) (by linarith)).trans_eq ?_
  rw [← mul_div_assoc,mul_one]

/-- Unnormalized price curvature at the lower endpoint of the tail. -/
def floorPrice (n : ℕ) (x : ℝ) :=
  exitPsi n x*(1+x)/(((n:ℝ)-1)*(1-x)^2)

/-- One scalar comparison suffices for every exit above `x`. -/
theorem curvature_at (hn : 3 < n) (ht : t ∈ Ioo (-1:ℝ) 1) (hx : x ∈ Ioo (0:ℝ) 1)
    (hk : 0 ≤ k) (hfloor : 2*k*exitPsi n t ≤ floorPrice n x) (hc : c ∈ Ico x 1) :
    CurvAt n t c k := by
  have hn' : (3:ℝ) < n := by exact_mod_cast hn
  have hp : 0 < (n:ℝ) := by positivity
  have hm : 0 < (n:ℝ)-1 := by linarith
  have hx' : 0 < 1+x := by linarith [hx.1]
  have hx'' := sub_pos.mpr hx.2
  have hc' : c ∈ Ico (0:ℝ) 1 := ⟨hx.1.le.trans hc.1,hc.2⟩
  have hh := exitH_bounds (by omega : 0 < n-1) hc'
  have hs' := (speed_le hn hc').trans
    (div_le_div_of_nonneg_left hm.le hx' (add_le_add le_rfl hc.1))
  have hg : exitH (n-1) c-c ≤ 1-x := sub_le_sub hh.2 hc.1
  rw [curvAt_iff hn ht (inside hc'),le_div_iff₀ (psi_pos n ht.2)]
  have hq := psi_mono hn (inside ⟨hx.1.le,hx.2⟩) (inside hc') hc.1
  apply le_trans _ hq
  have h := mul_le_mul (mul_le_mul_of_nonneg_left hs' (by positivity : 0 ≤ 2*k))
    (pow_le_pow_left₀ (sub_nonneg.mpr hh.1.le) hg 2) (sq_nonneg _) (by positivity)
  apply le_trans (mul_le_mul_of_nonneg_right h (psi_pos n ht.2).le)
  rw [floorPrice,le_div_iff₀ (by positivity)] at hfloor
  field_simp
  linarith only [hfloor]

/-- Gluing a verified central interval to the full tail needs no further
reference-placement condition. -/
theorem curvature (hn : 3 < n) (ht : t ∈ Ioo (-1:ℝ) 1) (hx : x ∈ Ioo (0:ℝ) 1)
    (hk : 0 ≤ k) (hfloor : 2*k*exitPsi n t ≤ floorPrice n x)
    (hcore : Curvature n (√(n:ℝ)*t) (√(n:ℝ)*x) (k/n)) (hc : c ∈ Ico x 1) :
    Curvature n (√(n:ℝ)*t) (√(n:ℝ)*c) (k/n) := by
  intro z hz
  have hp : 0 < √(n:ℝ) := by positivity
  have hxc := mul_le_mul_of_nonneg_left hc.1 hp.le
  by_cases h : z ∈ uIcc (√(n:ℝ)*t) (√(n:ℝ)*x)
  · exact hcore z h
  have hz' : z ∈ Icc (√(n:ℝ)*x) (√(n:ℝ)*c) := by
    change min _ _ ≤ z ∧ z ≤ max _ _ at hz
    change ¬ (min _ _ ≤ z ∧ z ≤ max _ _) at h
    have hl := le_trans (min_le_min le_rfl hxc) hz.1
    have hr : max (√(n:ℝ)*t) (√(n:ℝ)*x) < z := lt_of_not_ge (fun he => h ⟨hl,he⟩)
    exact ⟨(le_max_right _ _).trans hr.le,
      (le_max_iff.mp hz.2).resolve_left (not_le_of_gt ((le_max_left _ _).trans_lt hr))⟩
  have hz'' : z/√(n:ℝ) ∈ Ico x 1 := by
    rw [mem_Ico,le_div_iff₀ hp,div_lt_one hp,mul_comm]
    exact ⟨hz'.1,hz'.2.trans_lt (mul_lt_of_lt_one_right hp hc.2)⟩
  have htest := curvature_at hn ht hx hk hfloor hz''
  unfold CurvAt at htest
  rwa [mul_div_cancel₀ _ hp.ne'] at htest

end SphericalCovering.ChartExitTail
end
