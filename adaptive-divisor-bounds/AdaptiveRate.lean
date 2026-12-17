module
public import AdaptiveDeadline
@[expose] public section
noncomputable section
namespace AdaptiveDivisorBounds
open Finset Real Filter
open scoped Topology
variable {m T k W : ℕ}

/-- The paper's binary-logarithm scale. -/
def load (m W : ℕ) := lg (m / space W)
def timeScale (m : ℕ) (L : ℝ) := (m:ℝ) * √(L / lg L)

lemma lg_mono {x y : ℝ} (hx : 0 < x) (h : x ≤ y) : lg x ≤ lg y :=
  div_le_div_of_nonneg_right (log_le_log hx h) (by positivity)

lemma lg_one {x : ℝ} (hx : 2 ≤ x) : 1 ≤ lg x := by
  simpa [lg,div_self (show log (2:ℝ) ≠ 0 by positivity)] using lg_mono (by norm_num : (0:ℝ) < 2) hx

lemma invert {L : ℝ} (hm : 0 < m) (hl : 2^20 ≤ L)
    (hu : L ≤ 512*(budget m T:ℝ)^2*lg (budget m T)) : timeScale m L ≤ 64*T := by
  let k := budget m T
  have hk : 8 ≤ k := le_max_left ..
  have hk' : (8:ℝ) ≤ k := by exact_mod_cast hk
  have kp : 0 < (k:ℝ) := by linarith
  change L ≤ 512*(k:ℝ)^2*lg k at hu
  have hlarge : 8 < k := by
    by_contra! h
    rw [show k = 8 by omega] at hu
    have h8 : lg 8 = 3 := by
      unfold lg; rw [show (8:ℝ) = 2^3 by norm_num,log_pow]; push_cast
      field_simp
    norm_num only [Nat.cast_ofNat,h8] at hu
    linarith
  have lgL := lg_one (show 2 ≤ L by linarith)
  have key : L ≤ 1024*(k:ℝ)^2*lg L := by
    rcases le_total (k:ℝ) L with h|h
    · have hh := mul_le_mul_of_nonneg_left (lg_mono kp h) (sq_nonneg (k:ℝ))
      linarith only [hh,hu,hl]
    · have e : (k:ℝ) ≤ (k:ℝ)^2 := by nlinarith
      linarith [mul_le_mul_of_nonneg_left lgL (sq_nonneg (k:ℝ))]
  have hs : √(L/lg L) ≤ 32*(k:ℝ) := by
    apply Real.sqrt_le_iff.mpr
    exact ⟨by positivity,(div_le_iff₀ (by linarith : 0 < lg L)).mpr (by linarith)⟩
  have he : k = 2 + ⌈(T:ℝ)/m⌉₊ := by unfold k budget at *; omega
  have high : (k:ℝ) ≤ (T:ℝ)/m+3 := by
    rw [he]; push_cast
    linarith [Nat.ceil_lt_add_one (show 0 ≤ (T:ℝ)/m by positivity)]
  have ht := (le_div_iff₀ (show (0:ℝ) < m by positivity)).mp
    (show (k:ℝ)/2 ≤ (T:ℝ)/m by linarith)
  unfold timeScale
  linarith only [ht,mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg (α:=ℝ) m)]

/-- Pointwise version of (2); both the length and the space-ratio thresholds
are uniform in the program, output convention and deadline. -/
theorem deadline_time : ∀ᶠ m : ℕ in atTop, ∀ {W T : ℕ} (P : BP m W) (y : Bool),
    P.Separates T y → ∀ L : ℝ, 2^20 ≤ L → L ≤ load m W → timeScale m L ≤ 64*T := by
  filter_upwards [deadline_space,eventually_ge_atTop 1] with m hs hm W T P y sep L hl hu
  obtain ⟨one,e,_⟩ := hs P y sep
  have hk : 8 ≤ budget m T := le_max_left ..
  apply invert hm hl
  apply hu.trans
  unfold load lg
  rw [← mul_div_assoc]
  exact div_le_div_of_nonneg_right (space_log hk hm one e) (by positivity)

/-- Nonuniform families, with only the deadline imposed on the two promises.
`space W / m → 0` is the sublinear-space condition. -/
theorem sublinear_space (W T : ℕ → ℕ) (y : Bool)
    (hs : ∀ᶠ m in atTop, ∃ P : BP m (W m), P.Separates (T m) y)
    (ho : Tendsto (fun m => space (W m) / m) atTop (𝓝 0)) :
    ∀ᶠ m in atTop, (1/64:ℝ)*timeScale m (load m (W m)) ≤ T m := by
  filter_upwards [hs,deadline_space,deadline_time,eventually_ge_atTop 1,
      ho.eventually (gt_mem_nhds (show 0 < (exp (2^20*log 2))⁻¹ by positivity))] with m sep sp ht hm he
  obtain ⟨P,sep⟩ := sep
  have pos : 0 < space (W m) := by linarith [(sp P y sep).1]
  have bound : 2^20 ≤ load m (W m) := by
    change space (W m) / m < _ at he
    have h := (inv_lt_inv₀ (show 0 < (exp (2^20*log 2))⁻¹ by positivity)
      (show 0 < space (W m)/m by positivity)).mpr he
    rw [inv_inv,inv_div] at h
    unfold load lg
    rw [le_div_iff₀ (by positivity),← exp_le_exp,exp_log (by positivity)]
    exact h.le
  linarith only [ht P y sep _ bound le_rfl]

theorem linear_size (c : ℝ) : ∃ d : ℝ, 0 < d ∧ ∀ᶠ m : ℕ in atTop,
    ∀ {W T : ℕ} (P : BP m W) (y : Bool), P.Separates T y → (T:ℝ) ≤ c*(m+1) →
      (2:ℝ)^(d*(m+1)) ≤ W := by
  let k := 8 + 2*⌈c⌉₊
  have hk : 8 ≤ k := by unfold k; omega
  have kp : 0 < k := by omega
  let d := (q k)^(4*k^2)/(2^33*(k:ℝ)^2)
  have hd : 0 < d := by have := q_pos hk; unfold d; positivity
  refine ⟨d,hd,?_⟩
  have ht := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [marked_density,eventually_ge_atTop 5,ht.eventually (eventually_ge_atTop (10^14))]
    with m dens hm hl W T P y hs time
  have ht' : T+2*m ≤ k*m := by
    have ht : (T:ℝ) ≤ ⌈c⌉₊ * (m+1:ℝ) := time.trans (mul_le_mul_of_nonneg_right (Nat.le_ceil c) (by positivity))
    have n : T ≤ ⌈c⌉₊ * (m+1) := by exact_mod_cast ht
    unfold k; nlinarith [Nat.mul_le_mul_left ⌈c⌉₊ (show m+1 ≤ 2*m by omega)]
  have bound := (explicit_at P hs hk ht' hl hm (dens y)).2
  have e : d*(m+1:ℝ) ≤ space W := by
    have eq : (m:ℝ)*(q k)^(4*k^2)/(2^32*(k:ℝ)^2) = d*(2*m) := by unfold d; field_simp
    rw [eq] at bound
    exact (mul_le_mul_of_nonneg_left (by linarith [show (5:ℝ) ≤ m by exact_mod_cast hm]) hd.le).trans bound
  have wp := Nat.zero_lt_of_lt P.start.isLt
  unfold space lg at e
  rw [le_div_iff₀ (by positivity)] at e
  rw [Real.rpow_def_of_pos (by norm_num),mul_comm,← log_le_log_iff (exp_pos _) (by positivity),log_exp]
  exact e

/-- The polynomial-size specialization uses full bit length `n = m+1`. -/
theorem polynomial_time (d : ℕ) : ∀ᶠ m : ℕ in atTop, ∀ {W T : ℕ} (P : BP m W) (y : Bool),
    P.Separates T y → W ≤ (m+1)^d → timeScale (m+1) (lg (m+1)) ≤ 256*T := by
  have ht : Tendsto (fun m : ℕ => (m:ℝ)+1) atTop atTop :=
    tendsto_atTop_mono (fun m => le_add_of_nonneg_right zero_le_one) tendsto_natCast_atTop_atTop
  filter_upwards [deadline_space,deadline_time,eventually_ge_atTop 1,
    (tendsto_log_atTop.comp ht).eventually (eventually_ge_atTop (2^24*(d+1:ℝ)))] with m sp tm hm hl W T P y hs hw
  let n := (m:ℝ)+1
  change 2^24*(d+1:ℝ) ≤ log n at hl
  have hn : 0 < n := by unfold n; positivity
  have wp := Nat.zero_lt_of_lt P.start.isLt
  have spos : 0 < space W := by linarith [(sp P y hs).1]
  have hlg : 2^21 ≤ lg n := by
    unfold lg; rw [le_div_iff₀ (by positivity)]; linarith [GrowingBudget.log_two_le,Nat.cast_nonneg (α:=ℝ) d]
  have upper : space W ≤ 2*d*log n := by
    have he : (W:ℝ) ≤ n^d := by unfold n; exact_mod_cast hw
    have h := log_le_log (by positivity) he
    rw [log_pow] at h
    unfold space lg; rw [div_le_iff₀ (by positivity)]
    linarith only [h,mul_le_mul_of_nonneg_left GrowingBudget.half_le_log_two (show 0 ≤ (d:ℝ)*log n by
      linarith [log_natCast_nonneg W])]
  have h₁ : exp (log n/2)*space W ≤ m := by
    have h₂ : 2*space W ≤ exp (log n/2) := by
      have h : (log n/4)^2 ≤ exp (log n/2) := by
        rw [show log n/2 = (2:ℕ)*(log n/4) by push_cast; ring,exp_nat_mul]
        exact pow_le_pow_left₀ (by linarith [Nat.cast_nonneg (α:=ℝ) d]) (by linarith [add_one_le_exp (log n/4)]) _
      nlinarith [mul_le_mul_of_nonneg_left hl (show 0 ≤ log n by linarith [Nat.cast_nonneg (α:=ℝ) d])]
    have he : exp (log n/2)*exp (log n/2) = n := by rw [← exp_add,add_halves,exp_log hn]
    have hn' : n ≤ 2*(m:ℝ) := by unfold n; linarith [show (1:ℝ) ≤ m by exact_mod_cast hm]
    linarith only [he,hn',mul_le_mul_of_nonneg_left h₂ (exp_pos (log n/2)).le]
  have h₂ : lg n/2 ≤ load m W := by
    unfold load lg
    rw [div_right_comm]
    exact div_le_div_of_nonneg_right ((Real.le_log_iff_exp_le (by positivity)).mpr ((le_div_iff₀ spos).mpr h₁)) (by positivity)
  have h₃ := tm P y hs _ (show 2^20 ≤ lg n/2 by linarith) h₂
  have l : 0 < lg (lg n/2) := by linarith [lg_one (show 2 ≤ lg n/2 by linarith)]
  have u := lg_mono (show 0 < lg n/2 by linarith) (show lg n/2 ≤ lg n by linarith)
  have sq : √(lg n/lg (lg n)) ≤ 2*√(lg n/2/lg (lg n/2)) := by
    apply Real.sqrt_le_iff.mpr; refine ⟨by positivity,?_⟩
    rw [mul_pow,Real.sq_sqrt (by exact div_nonneg (by linarith) l.le),← mul_div_assoc,
      div_le_div_iff₀ (l.trans_le u) l]
    nlinarith [mul_le_mul_of_nonneg_left u (show 0 ≤ lg n by linarith)]
  unfold timeScale at *
  push_cast
  apply le_trans (b:=2*(m:ℝ)*(2*√(lg n/2/lg (lg n/2))))
  · have hx : (m:ℝ)+1 ≤ 2*m := by linarith [show (1:ℝ) ≤ m by exact_mod_cast hm]
    exact mul_le_mul hx sq (by positivity) (by positivity)
  linarith only [h₃]
#print axioms deadline_time
#print axioms sublinear_space
#print axioms linear_size
#print axioms polynomial_time
end AdaptiveDivisorBounds
