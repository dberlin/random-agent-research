module

public import Thm7_Num4F
public import Thm7_ShortSelect

/-! # The polynomial saving in the sunflower count -/

set_option autoImplicit false

@[expose] public section

namespace SelectiveLookup.Thm7

open Filter

/-- Half the logarithmic sampling exponent pays for the selected dimension,
and the other half pays for an arbitrary sufficiently small power of b. -/
theorem short_scales (d₀ n : ℕ) (hd : 0 < d₀) (K ε : ℝ) (hK : 0 < K) (hε : 0 < ε) :
    ∃ a : ℝ, 0 < a ∧ 8*a ≤ ε ∧ ∀ᶠ b : ℕ in atTop, ∃ p : SelPar,
      p.d₀ = d₀ ∧ ShortOK p n (b/8) ∧ (b : ℝ)^2 ≤ 2^p.u₀ ∧ b ≤ p.T * (p.Q+1) ∧
      K * (1 + (p.T : ℝ)) * p.u₀ * ((b : ℝ)^a)^4 ≤ b := by
  let l := d₀ * (n+1)
  have hl : 0 < l := by unfold l; positivity
  let C := (l+2) * (4*l)
  have hC : 0 < C := by unfold C; positivity
  have hCr : (0 : ℝ) < C := by exact_mod_cast hC
  let a := min (ε / 8) (1 / (16 * C : ℝ))
  have ha : 0 < a := lt_min (by positivity) (by positivity)
  have hac : a * (16 * C) ≤ 1 := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  refine ⟨a, ha, by linarith only [show a ≤ ε / 8 from min_le_left _ _], ?_⟩
  obtain ⟨n₀, hn₀⟩ := n4f_sel l hl (1/8) 1 0 (by norm_num) le_rfl
  obtain ⟨m₀, hm₀⟩ := eventually_atTop.mp (n4f_poly (8*K) (2*C) (by positivity))
  filter_upwards [eventually_ge_atTop (2 ^ (n₀ * (l+2) + m₀ + 2*C))] with b hb
  have hb0 : 0 < b := lt_of_lt_of_le (by positivity) hb
  let ℓ := Nat.log 2 b
  let j := ℓ / (l+2)
  let g := j / (4*l)
  let r := ℓ / (2*C)
  have hℓ : n₀ * (l+2) + m₀ + 2*C ≤ ℓ := Nat.le_log_of_pow_le (by norm_num) hb
  obtain ⟨hsf,hN,hu,_,hg,hF,_⟩ := hn₀ ℓ j g (by omega) rfl rfl
  have hlow : 2^ℓ ≤ b := Nat.pow_log_le_self 2 hb0.ne'
  have hhigh : b ≤ 2^(ℓ+1) := (Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) b).le
  let T := 2^(ℓ+1-g)
  let Q := 2^g - 1
  have hQ : Q+1 = 2^g := Nat.sub_add_cancel Nat.one_le_two_pow
  let p : SelPar := ⟨d₀, T, 0, 2^j, 2*ℓ+2, Q, 1/8⟩
  have hok : ShortOK p n (b/8) := by
    refine ⟨hd, by change 1 ≤ 2*ℓ+2; omega, hN, hu, ?_, ?_⟩
    · change l.factorial * (2^j)^(l+1) < b/8; omega
    · rw [← hQ] at hF; exact hF
  refine ⟨p,rfl,hok,?_,?_,?_⟩
  · change (b : ℝ)^2 ≤ 2^(2*ℓ+2)
    have h2 : (b : ℝ) ≤ 2^(ℓ+1) := by exact_mod_cast hhigh
    refine (pow_le_pow_left₀ (by positivity) h2 2).trans ?_
    rw [← pow_mul, show (ℓ+1)*2 = 2*ℓ+2 by omega]
  · change b ≤ T * (Q+1)
    rw [hQ]; unfold T; rw [← pow_add, Nat.sub_add_cancel hg]; exact hhigh
  change K * (1+(T : ℝ)) * ((2*ℓ+2 : ℕ) : ℝ) * ((b : ℝ)^a)^4 ≤ b
  have hr : 1 ≤ r := (Nat.le_div_iff_mul_le (by positivity)).mpr (by omega)
  have hr2 : 2*r ≤ g := by
    have hg' : g = ℓ / C := by unfold g j C; rw [Nat.div_div_eq_div_mul]
    rw [hg', Nat.le_div_iff_mul_le hC, show 2*r*C = r*(2*C) by ring]
    exact Nat.div_mul_le_self _ _
  have hrr : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hℓ' : (ℓ : ℝ)+1 ≤ 4*C*r := by
    have hlt : ℓ < r*(2*C)+2*C := Nat.lt_div_mul_add (by positivity)
    have hcast : (ℓ : ℝ)+1 ≤ r*(2*C : ℝ)+2*C := by exact_mod_cast hlt
    nlinarith only [hcast, mul_le_mul_of_nonneg_right hrr hCr.le]
  have hpow : ((b : ℝ)^a)^4 ≤ 2^r := by
    have h2 : (b : ℝ) ≤ 2^(ℓ+1) := by exact_mod_cast hhigh
    refine (pow_le_pow_left₀ (by positivity) (Real.rpow_le_rpow (by positivity) h2 ha.le) 4).trans ?_
    rw [← Real.rpow_natCast 2 (ℓ+1), ← Real.rpow_mul (by norm_num),
      ← Real.rpow_natCast _ 4, ← Real.rpow_mul (by norm_num), ← Real.rpow_natCast 2 r]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    push_cast
    linarith only [mul_le_mul_of_nonneg_right hac (by positivity : (0 : ℝ) ≤ r),
      mul_le_mul_of_nonneg_right hℓ' ha.le]
  have hcost : 4*K*((2*ℓ+2 : ℕ) : ℝ) ≤ 2^r := by
    have hp := hm₀ ℓ (by omega)
    have hs : (ℓ : ℝ)+1 ≤ ((ℓ : ℝ)+1)^2 := by nlinarith [Nat.cast_nonneg (α := ℝ) ℓ]
    push_cast
    linarith only [hp, mul_le_mul_of_nonneg_right hs hK.le]
  have hboth : 4*K*((2*ℓ+2 : ℕ) : ℝ)*((b : ℝ)^a)^4 ≤ 2^g := by
    refine (mul_le_mul hcost hpow (by positivity) (by positivity)).trans ?_
    rw [← pow_add, ← two_mul]; exact pow_le_pow_right₀ one_le_two hr2
  have hT : (1 : ℝ) ≤ T := by exact_mod_cast (show 1 ≤ T from Nat.one_le_two_pow)
  have he : (2 : ℝ)^g * T = 2 * 2^ℓ := by unfold T; push_cast; exact n4f_pow_split ℓ g hg
  have hb' : (2 : ℝ)^ℓ ≤ b := by exact_mod_cast hlow
  linarith only [mul_le_mul_of_nonneg_right hboth (Nat.cast_nonneg (α := ℝ) T), he, hb',
    mul_le_mul_of_nonneg_right hT (show 0 ≤ K * ((2*ℓ+2 : ℕ) : ℝ) * ((b : ℝ)^a)^4 by positivity)]

end SelectiveLookup.Thm7
