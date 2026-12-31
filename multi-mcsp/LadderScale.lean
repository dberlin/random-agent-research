module

public import LadderRounding

@[expose] public section
noncomputable section
namespace Multi.LadderRounding
open Filter Asymptotics

variable {ι : Type*} {l : Filter ι} {n b p u v : ι → ℕ} {C : ℕ} {ε c : ℝ}

/-- Any fixed log-power is absorbed by the power saving, including all
    constants in the address envelope. -/
theorem pay_log_pow (hn : Tendsto n l atTop) (hε : 0 < ε) {a : ℝ} (ha : 0 < a) (j : ℕ) :
    ∀ᶠ i in l, (Real.logb 2 (n i))^j ≤ a * (n i:ℝ)^ε := by
  have ht : Tendsto (fun i => (n i:ℝ)) l atTop := tendsto_natCast_atTop_atTop.comp hn
  have hl : (fun i => (Real.logb 2 (n i))^j) =o[l] (fun i => (n i:ℝ)^ε) := by
    simpa only [Real.logb, Function.comp_def, Real.rpow_natCast, div_eq_inv_mul, mul_pow, inv_pow] using
      ((isLittleO_log_rpow_rpow_atTop (j:ℝ) hε).comp_tendsto ht).const_mul_left ((Real.log 2)^j)⁻¹
  filter_upwards [hl.bound ha] with i hi
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)] at hi
  exact (Real.le_norm_self _).trans hi

theorem log_one {m : ℕ} (hm : 2 ≤ m) : 1 ≤ Real.logb 2 m := by
  have h := Real.logb_le_logb_of_le (by norm_num : (1:ℝ) < 2) (by norm_num : (0:ℝ) < 2)
    (by exact_mod_cast hm : (2:ℝ) ≤ m)
  rwa [Real.logb_self_eq_one (by norm_num : (1:ℝ) < 2)] at h

def fractionConstant (C : ℕ) : ℝ := 1 / (512 * ((C:ℝ)+1))

theorem fractionConstant_pos (C : ℕ) : 0 < fractionConstant C := by
  unfold fractionConstant; positivity

/-- Charge the integer rounding loss in s and the upward rounding in t.
    The cutoff uses the actual p, not its asymptotic upper envelope. -/
private theorem room {b p t s : ℕ} {L : ℝ} (hp : 1 ≤ p) (ht : 2 ≤ t) (hL : 1 ≤ L)
    (tL : (t:ℝ) ≤ ((C:ℝ)+1)*L) (sl : (s:ℝ) ≤ fractionConstant C * ((b:ℝ)/(p*L)))
    (loss : (p:ℝ)*L ≤ fractionConstant C * b) :
    p ≤ b ∧ s < b ∧ 256*p*t*(s+1) ≤ b := by
  have hp' : 0 < (p:ℝ) := Nat.cast_pos.mpr hp
  have hL' : 0 < L := zero_lt_one.trans_le hL
  rw [← mul_div_assoc, le_div_iff₀ (by positivity)] at sl
  have pay : (256:ℝ)*p*t*(s+1) ≤ b := calc
    _ ≤ 256*p*(((C:ℝ)+1)*L)*(s+1) := by gcongr
    _ = 256*((C:ℝ)+1)*((s:ℝ)*(p*L)+p*L) := by ring
    _ ≤ 256*((C:ℝ)+1)*(fractionConstant C * b + fractionConstant C * b) :=
      mul_le_mul_of_nonneg_left (add_le_add sl loss) (by positivity)
    _ = b := by unfold fractionConstant; field_simp; ring
  have rate : 256*p*t*(s+1) ≤ b := by exact_mod_cast pay
  have pt : p ≤ 256*p*t := (Nat.le_mul_of_pos_left _ (by decide : 0 < 256)).trans
    (Nat.le_mul_of_pos_right _ (by omega))
  exact ⟨pt.trans ((Nat.le_mul_of_pos_right _ (Nat.succ_pos s)).trans rate),
    (Nat.le_mul_of_pos_left (s+1) (hp.trans pt)).trans rate,rate⟩

/-- Simultaneous eventual dyadic band and integer cutoff for linear b. -/
theorem adaptive_schedule (hn : Tendsto n l atTop) (hε : 0 < ε) (hc : 0 < c) (hC : 2 ≤ C)
    (linear : ∀ᶠ i in l, c * (n i:ℝ) ≤ b i ∧ b i ≤ C * n i)
    (queries : ∀ᶠ i in l, 1 ≤ p i ∧ (p i:ℝ) ≤ (n i:ℝ)^(1-ε))
    (width : ∀ᶠ i in l, (u i:ℝ) ≤ C * Real.logb 2 (n i) ∧ (v i:ℝ) ≤ C * Real.logb 2 (n i)) :
    ∀ᶠ i in l,
      let t := ⌈(C:ℝ) * Real.logb 2 (n i)⌉₊
      let s := cutoff (fractionConstant C) (b i) (p i) (n i)
      p i ≤ b i ∧ 2 ≤ t ∧ u i ≤ t ∧ v i ≤ t ∧ b i ≤ 2^t ∧ s < 2^t ∧
        256*p i*t*(s+1) ≤ b i := by
  have pos := fractionConstant_pos C
  have saved := pay_log_pow hn hε (mul_pos pos hc) 1
  filter_upwards [hn.eventually_ge_atTop C, linear, queries, width, saved] with i ni bi pi wi hi
  rw [pow_one] at hi
  obtain ⟨ht,ut,vt,bt,tL,_⟩ := width_rounding hC ni bi.2 wi.1 wi.2
  have np : 0 < (n i:ℝ) := Nat.cast_pos.mpr (by omega)
  have hL := log_one (hC.trans ni)
  have loss : (p i:ℝ)*Real.logb 2 (n i) ≤ fractionConstant C * b i := calc
    _ ≤ (n i:ℝ)^(1-ε) * (fractionConstant C*c*(n i:ℝ)^ε) :=
      mul_le_mul pi.2 hi (by linarith) (by positivity)
    _ = fractionConstant C*(c*(n i:ℝ)) := by
      rw [← mul_assoc, mul_comm _ (fractionConstant C*c), mul_assoc, ← Real.rpow_add np,
        sub_add_cancel, Real.rpow_one, mul_assoc]
    _ ≤ _ := mul_le_mul_of_nonneg_left bi.1 pos.le
  have sl : (cutoff (fractionConstant C) (b i) (p i) (n i) : ℝ) ≤
      fractionConstant C * ((b i:ℝ)/(p i*Real.logb 2 (n i))) := Nat.floor_le (by positivity)
  obtain ⟨pb,sb,scale⟩ := room pi.1 ht hL tL sl loss
  exact ⟨pb,ht,ut,vt,bt,sb.trans_le bt,scale⟩

end Multi.LadderRounding
