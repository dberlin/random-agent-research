module

public import Thm12_FullDomains
public import Thm12_Bands

set_option autoImplicit false
@[expose] public section
namespace SelectiveLookup.Thm12
open Finset Filter Real
open scoped Classical
noncomputable section

/-- Coefficient in the signed-alphabet estimate, uniform over admissible A. -/
def alphabetPrice (lam Cw : ℝ) :=
  4 * (1 + Cw * (1 + (1 + |log lam|) / log (5/4)))

/-- Extra bits charged for all path domains at once. -/
def fullLoss (lam Cw : ℝ) (b : ℕ) :=
  ((lam + 1 + alphabetPrice lam Cw) / log 2) * (1 + log b) * (2^b / (b : ℝ)^lam)

lemma fullLoss_sublinear {lam Cw ε : ℝ} (hl : 0 < lam) (he : 0 < ε) :
    ∀ᶠ b : ℕ in atTop, fullLoss lam Cw b ≤ ε * 2^b := by
  let K := (lam + 1 + alphabetPrice lam Cw) / log 2
  filter_upwards [eventually_ge_atTop 1, eventually_atTop.mpr (ev_log_le_rpow lam (K / ε) hl)]
    with b hb h
  have hb0 : 0 < (b : ℝ) := by exact_mod_cast hb
  change K * _ * _ ≤ _
  rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
  rw [div_mul_eq_mul_div,div_le_iff₀ he] at h
  nlinarith only [mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ (2 : ℝ)^b)]

variable {b B : ℕ} {lam Δ A Cw : ℝ}

lemma probe_twice_le {a h : ℕ} (hok : ProbeOK lam Δ b a h) : 2*h ≤ capH lam b := by
  have hx := (max_le_iff.mp hok).1
  unfold pStar at hx
  have ht : ((2*h : ℕ) : ℝ) ≤ mOf lam b a := by
    push_cast
    linarith [show 0 ≤ (mOf lam b a : ℝ) * (b : ℝ)^(-(lam/40)) by positivity]
  exact (Nat.cast_le.mp ht).trans (min_le_right _ _)

lemma fullDomains_loss (hl : 0 < lam) (hc : 0 < Cw) (hb : 2 ≤ (b : ℝ))
    (ha : lam ≤ A) (hu : A ≤ b / (2 * logb 2 b))
    (C : Circuit b B 5) (hs : Shape C) (ht : TwoFunctions C)
    (hw : (totalWires C : ℝ) ≤ Cw * 2^b * numScales lam A)
    (free : Finset (Fin B × Fin b)) (pin : Fin B → Word b) (h : ℕ)
    (hok : ProbeOK lam Δ b free.card h) :
    ((fullDomains C free pin h).card : ℝ) ≤ (2 : ℝ) ^ fullLoss lam Cw b := by
  let D := 1 + (1 + |log lam|) / log (5/4)
  let K := alphabetPrice lam Cw
  let x := (b : ℝ)^lam
  let t := 1 / (x * b)
  have hb1 : 1 ≤ (b : ℝ) := by linarith
  have hb0 : 0 < (b : ℝ) := by linarith
  have hl5 : 0 < log (5/4) := log_pos (by norm_num)
  have hD : 0 < D := by unfold D; positivity
  have hK : 0 < K := by unfold K alphabetPrice; positivity
  have hx : 1 ≤ x := Real.one_le_rpow hb1 hl.le
  have hx0 : 0 < x := by linarith
  have ht0 : 0 < t := by unfold t; positivity
  have ht1 : t ≤ 1 := (div_le_one (by positivity)).mpr (one_le_mul_of_one_le_of_one_le hx hb1)
  have hJ : (numScales lam A : ℝ) ≤ D * b :=
    (log_scale_count hl ha hb hu).trans (mul_le_mul_of_nonneg_left
      (by linarith [log_le_sub_one_of_pos hb0]) hD.le)
  have hn : ((signedConditions C).card : ℝ) ≤ K * 2^b * b := by
    have h1 : 1 ≤ (2 : ℝ)^b * b := one_le_mul_of_one_le_of_one_le (one_le_pow₀ one_le_two) hb1
    have h2 := hw.trans (mul_le_mul_of_nonneg_left hJ (by positivity))
    have h3 := Nat.cast_le (α := ℝ) |>.mpr (signedConditions_card C hs ht)
    push_cast at h3
    change _ ≤ 4 * (1 + Cw * D) * 2^b * b
    linarith only [h1,h2,h3]
  have hn' : (signedConditions C).card * t ≤ K * ((2 : ℝ)^b / x) := by
    refine (mul_le_mul_of_nonneg_right hn ht0.le).trans ?_
    unfold t; apply le_of_eq; field_simp
  have hh : (h : ℝ) ≤ (2 : ℝ)^b / x := by
    have hh' := probe_twice_le hok
    exact (Nat.cast_le.mpr (by omega : h ≤ capH lam b)).trans (Nat.floor_le (by positivity))
  have htlog : log (1/t) = (lam+1) * log b := by
    unfold t x; rw [one_div_one_div,log_mul (by positivity) (by positivity),log_rpow hb0]; ring
  have h2 := log_pos one_lt_two
  refine (fullDomains_bound C free pin h ht0 ht1).trans ?_
  rw [← log_le_log_iff (by positivity) (by positivity),log_mul (by positivity) (by positivity),
    log_pow,log_exp,log_rpow two_pos,htlog]
  calc _ ≤ ((lam+1) * log b + K) * ((2 : ℝ)^b / x) := by
          rw [add_mul _ K, mul_comm ((lam+1) * log b)]
          exact add_le_add (mul_le_mul_of_nonneg_right hh
            (mul_nonneg (by positivity) (log_nonneg hb1))) hn'
    _ ≤ (lam+1+K) * (1+log b) * ((2 : ℝ)^b / x) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          nlinarith only [hl,mul_nonneg hK.le (log_nonneg hb1)]
    _ = fullLoss lam Cw b * log 2 := by
          unfold fullLoss K x; field_simp

#print axioms fullDomains_loss
#print axioms fullLoss_sublinear
end
end SelectiveLookup.Thm12
