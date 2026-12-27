module

public import Depth5Numerics
public import Thm7_Depth5Cube
public import Thm7_Prob

/-!
# Theorem 7 (iv): constant many polynomial scales

Set r = 20 ceil(log₂ b) 8^j. The number of bands S depends only on the
fixed constants. Thus 2^r ≤ b^(40·8^S), so we can use the full-row estimates
of Theorem 1, with the uniform target N = M/b^J for a power of two J
strictly larger than 40·8^S + 2. This gives even the estimate without the
log factor in the denominator.
-/

@[expose] public section

namespace SelectiveLookup

open Filter Finset

namespace Thm7

theorem poly_absorb (J : ℕ) (c : ℝ) (hc : 0 < c) :
    ∀ᶠ b : ℕ in atTop, 2 ^ b / (b : ℝ)^J + 4 + b ≤ c * (2 ^ b / (b : ℝ)^J) * b := by
  filter_upwards [d4n_eventually_pow_le 1 one_pos 1 (J + 1),
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop (6 / c),
    eventually_ge_atTop 1] with b he hlarge hb
  rw [one_mul, Real.rpow_one, pow_succ] at he
  have hb' : (1 : ℝ) ≤ b := by exact_mod_cast hb
  have hcb : 6 ≤ (b : ℝ) * c := (div_le_iff₀ hc).1 hlarge
  have hN : (b : ℝ) ≤ 2 ^ b / (b : ℝ)^J := by
    rw [le_div_iff₀ (by positivity), mul_comm]; exact he
  linarith only [hN, hb', mul_le_mul_of_nonneg_left hcb
    (show (0 : ℝ) ≤ 2 ^ b / (b : ℝ)^J by positivity)]

set_option maxHeartbeats 1600000 in
/-- **Uniform numerical estimates on all S scales.** -/
theorem num5F (Cw η c₀ C₀ : ℝ) (hη : 0 < η) (hη1 : η < 1)
    (hc₀ : 0 < c₀) (hC₀ : 0 < C₀) (q : ℕ) (_hq : 2 ≤ q) :
    ∃ S J : ℕ, 0 < S ∧ (∃ j : ℕ, J = 2 ^ j) ∧ ∃ lam m δ γ β Γ : ℝ, 0 < lam ∧ 0 < m ∧ m ≤ 1 ∧ 0 < δ ∧ δ ≤ 1 ∧ 0 ≤ γ ∧
      0 < β ∧ β < 1 ∧
    ∃ b₀ : ℕ, ∀ b ≥ b₀, ∀ B : ℕ, c₀ * 2 ^ b / b ≤ B → (B : ℝ) ≤ C₀ * 2 ^ b / b →
    ∀ a u v t nd : ℕ, a = Nat.clog 2 b →
      u = b / 8 → v = b / 4 → nd = ⌊δ * B / 64⌋₊ →
      t = ⌊δ * B * ((v + 1 - u : ℕ) : ℝ) / 64⌋₊ →
    ∀ D : ℝ, D = 2 ^ b * Real.log 2 * (1 - η / 4) →
      1 ≤ b ∧ 0 < B ∧ 1 ≤ u ∧ u ≤ v ∧ 0 ≤ D ∧
      (nd : ℝ) + (t : ℝ) / ((v + 1 - u : ℕ) : ℝ) ≤ δ * B / 32 ∧
      ∀ j ∈ Finset.range S, ∀ W W0 medW medO : ℕ,
        (W : ℝ) ≤ Cw * 2 ^ b → W0 ≤ W → (medW + medO) * S ≤ W →
        ∀ r lo hi : ℕ, r = 20 * a * 8 ^ j → lo = 2 ^ (r / 3) → hi = 2 ^ (r + 4 * a) →
          13 * γ + δ + 5 * Real.sqrt (2 ^ b / ((B : ℝ) / 2 ^ r / 4 * 2 ^ u)) ≤ Γ ∧
          D ≤ 2 ^ b * (Real.log 2 - (Real.exp (-2 * lam * (1 - β)) + Γ / β) - lam * (1 - m)) ∧
          4 ≤ lam * m * 2 ^ b / (3 * ((B : ℝ) / 2 ^ r)) ∧
          3 * ((B : ℝ) / 2 ^ r) * b ^ 3 * Real.log 2
            + ((1 + (lo : ℝ)) ^ 2 * (3 * ((B : ℝ) / 2 ^ r) * b ^ 3) + (medO : ℝ))
                * Real.log ((max 4 q : ℕ) : ℝ)
            + (W : ℝ) / hi * Real.log 2 + (1 - η) * 2 ^ b * Real.log 2 + Real.log (q + 2)
            + 3 * ((B : ℝ) / 2 ^ r) * b * Real.log 2 ≤ D ∧
          Real.exp ((medW : ℝ) + (W0 : ℝ) / (b : ℝ) ^ 2) * ((3 + Real.exp (-1)) / 4) ^ t
            + 2 ^ B * (Real.exp v * ((1 + Real.exp (-1)) / 2) ^ b) ^ nd
            + Real.exp (-((B : ℝ) / 2 ^ r) / 8) + Real.exp (-((B : ℝ) / 2 ^ r))
            + Real.exp (-(δ * ((B : ℝ) / 2 ^ r)) / 16)
            + 2 * Real.exp (-(γ ^ 2 * ((B : ℝ) / 2 ^ r)) / 32)
            + Real.exp ((W : ℝ) / hi * Real.log 2 + (B : ℝ) / 2 ^ r / 4 * Real.log m
                + 18 * ((B : ℝ) / 2 ^ r) ^ 2 * Real.log 2 / (lam * m * 2 ^ b) * (1 + 2 / (lam * m)))
            ≤ Real.exp (-1 * 2 ^ b / (b : ℝ) ^ J) := by
  obtain ⟨ε, hε, hε1⟩ : ∃ x : ℝ, 0 < x ∧ x < 1 := ⟨1 / 2, by norm_num, by norm_num⟩
  have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hl2' : Real.log 2 < 1 := by
    have := Real.log_two_lt_d9
    linarith
  obtain ⟨lam, c₁, hlam, hc₁, hc₁1, hexp, hlamc⟩ := d5n_consts η hη hη1
  obtain ⟨cρ, hcρ0, hcρ1, hρ⟩ := d5n_rho
  have hlam0 : 0 < lam := by linarith only [hlam]
  obtain ⟨e₀, he₀⟩ : ∃ e₀ : ℝ, e₀ = η * Real.log 2 := ⟨_, rfl⟩
  rw [← he₀] at hexp hlamc
  have he₀0 : 0 < e₀ := by
    rw [he₀]
    positivity
  have he₀1 : e₀ < 1 := by
    rw [he₀]
    nlinarith
  obtain ⟨m, hm⟩ : ∃ m : ℝ, m = 1 - c₁ := ⟨_, rfl⟩
  have hm0 : 0 < m := by linarith only [hm, hc₁1]
  have hm1 : m ≤ 1 := by linarith only [hm, hc₁]
  obtain ⟨β, hβ⟩ : ∃ β : ℝ, β = 1 / 2 := ⟨_, rfl⟩
  obtain ⟨Γ, hΓ⟩ : ∃ Γ : ℝ, Γ = e₀ / 16 := ⟨_, rfl⟩
  obtain ⟨γ, hγ⟩ : ∃ γ : ℝ, γ = e₀ / 1000 := ⟨_, rfl⟩
  obtain ⟨δ, hδ⟩ : ∃ δ : ℝ, δ = e₀ / 100 := ⟨_, rfl⟩
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s = e₀ / 200 := ⟨_, rfl⟩
  have hγ0 : 0 < γ := by linarith only [hγ, he₀0]
  have hδ0 : 0 < δ := by linarith only [hδ, he₀0]
  have hδ1 : δ ≤ 1 := by linarith only [hδ, he₀1]
  have hs0 : 0 < s := by linarith only [hs, he₀0]
  obtain ⟨Q, hQdef⟩ : ∃ Q : ℝ, Q = Real.log ((max 4 q : ℕ) : ℝ) := ⟨_, rfl⟩
  have hQ0 : 0 < Q := by
    rw [hQdef]
    exact Real.log_pos (Nat.one_lt_cast.2 (lt_of_lt_of_le (by norm_num) (le_max_left 4 q)))
  have hQ2 : 0 ≤ Real.log ((q : ℝ) + 2) :=
    Real.log_nonneg (by linarith only [Nat.cast_nonneg (α := ℝ) q])
  obtain ⟨ζ, hζ⟩ : ∃ ζ : ℝ, ζ = min (min (cρ * δ * c₀ * ε / 7168) (ε * e₀ / (48 * Q)))
      (c₀ * c₁ / 16) := ⟨_, rfl⟩
  have hζ0 : 0 < ζ := by
    rw [hζ]
    exact lt_min (lt_min (by positivity) (by positivity)) (by positivity)
  have hζ1 : ζ ≤ cρ * δ * c₀ * ε / 7168 := by
    rw [hζ]
    exact (min_le_left _ _).trans (min_le_left _ _)
  have hζ2 : ζ ≤ ε * e₀ / (48 * Q) := by
    rw [hζ]
    exact (min_le_left _ _).trans (min_le_right _ _)
  have hζ3 : ζ ≤ c₀ * c₁ / 16 := by
    rw [hζ]
    exact min_le_right _ _
  obtain ⟨κb, hκb⟩ : ∃ κ : ℝ, κ = e₀ / 2 / (7 * Real.log 2 + 3 * Q + 1) := ⟨_, rfl⟩
  have hden : 0 < 7 * Real.log 2 + 3 * Q + 1 := by linarith only [hl2, hQ0]
  have hκb0 : 0 < κb := by
    rw [hκb]
    exact div_pos (by positivity) hden
  have hκbeq : κb * (7 * Real.log 2 + 3 * Q + 1) = e₀ / 2 := by
    rw [hκb]
    exact div_mul_cancel₀ _ hden.ne'
  have hκ30 : 0 < c₁ * lam * m / (288 * (1 + 2 / (lam * m))) := by positivity
  have hκ40 : 0 < lam * m / 12 := by positivity
  have hk1 : 0 ≤ 4 * C₀ / κb := by positivity
  have hk2 : 0 ≤ ζ / κb := by positivity
  have hk3 : 0 ≤ Real.log ((q : ℝ) + 2) / κb := div_nonneg hQ2 hκb0.le
  have hk4 : 0 ≤ C₀ / (lam * m / 12) := by positivity
  have hk5 : 0 ≤ C₀ / (c₁ * lam * m / (288 * (1 + 2 / (lam * m)))) := by positivity
  have hk6 : 0 ≤ 3072 / δ := by positivity
  obtain ⟨S, hS⟩ := exists_nat_gt (max 0 (Cw / ζ))
  have hS0 : (0 : ℝ) < S := lt_of_le_of_lt (le_max_left _ _) hS
  have hCw : Cw ≤ ζ * S := by
    have := (div_lt_iff₀ hζ0).1 (lt_of_le_of_lt (le_max_right _ _) hS)
    linarith only [this]
  obtain ⟨J, hJ⟩ : ∃ n : ℕ, n = 2 ^ (40 * 8 ^ S + 2) := ⟨_, rfl⟩
  have hJbig : 40 * 8 ^ S + 2 ≤ J := by rw [hJ]; exact Nat.lt_two_pow_self.le
  have ev := (eventually_ge_atTop 8).and <|
    (d5n_eventually_poly_le_x ε hε 1 (40 * 8 ^ S)).and <|
    ((tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop (Cw / ζ)).and <|
    ((tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop
      (4 * C₀ / κb + ζ / κb + Real.log ((q : ℝ) + 2) / κb + C₀ / (lam * m / 12)
        + C₀ / (c₁ * lam * m / (288 * (1 + 2 / (lam * m)))) + 3072 / δ)).and <|
    (poly_absorb J (cρ * δ * c₀ / 1024) (by positivity)).and <|
    (poly_absorb J c₀ hc₀).and <|
    (poly_absorb J (c₀ / 8) (by positivity)).and <|
    (poly_absorb J (δ * c₀ / 16) (by positivity)).and <|
    (poly_absorb J (γ ^ 2 * c₀ / 32) (by positivity)).and <|
    (poly_absorb J (c₁ * c₀ / 8) (by positivity)).and
    (d5n_eventually_sqrt ε hε1 (4 / (s ^ 2 * c₀)))
  obtain ⟨b₀, hb₀⟩ := eventually_atTop.1 ev
  refine ⟨S, J, by exact_mod_cast hS0, ⟨_, hJ⟩, lam, m, δ, γ, β, Γ, hlam0, hm0, hm1, hδ0, hδ1, hγ0.le, ?_, ?_, b₀, ?_⟩
  · rw [hβ]
    norm_num
  · rw [hβ]
    norm_num
  intro b hb B hB1 hB2 a u v t nd ha hu hv hnd ht D hD
  obtain ⟨h8b, hbx, hCwb, hK, hE1, hE2, hE3, hE4, hE5, hE6, hE7⟩ := hb₀ b hb
  have hK1 : 4 * C₀ / κb ≤ b := by linarith only [hK, hk1, hk2, hk3, hk4, hk5, hk6]
  have hK2 : ζ / κb ≤ b := by linarith only [hK, hk1, hk2, hk3, hk4, hk5, hk6]
  have hK3 : Real.log ((q : ℝ) + 2) / κb ≤ b := by
    linarith only [hK, hk1, hk2, hk3, hk4, hk5, hk6]
  have hK4 : C₀ / (lam * m / 12) ≤ b := by linarith only [hK, hk1, hk2, hk3, hk4, hk5, hk6]
  have hK5 : C₀ / (c₁ * lam * m / (288 * (1 + 2 / (lam * m)))) ≤ b := by
    linarith only [hK, hk1, hk2, hk3, hk4, hk5, hk6]
  have hK6 : 3072 / δ ≤ b := by linarith only [hK, hk1, hk2, hk3, hk4, hk5, hk6]
  clear hK hb₀ ev
  rw [one_mul] at hbx
  rw [← hu] at hE7
  obtain ⟨x, hxdef⟩ : ∃ x : ℝ, x = (2 : ℝ) ^ ((b : ℝ) ^ ε / 4) := ⟨_, rfl⟩
  rw [← hxdef] at hbx hE7
  obtain ⟨X, hXdef⟩ : ∃ X : ℝ, X = (b : ℝ) ^ J := ⟨_, rfl⟩
  obtain ⟨M, hMdef⟩ : ∃ M : ℝ, M = (2 : ℝ) ^ b := ⟨_, rfl⟩
  rw [← hMdef, ← hXdef] at hE1 hE2 hE3 hE4 hE5 hE6
  rw [← hMdef] at hB1 hB2 hD
  rw [← hMdef, ← hXdef, ← hQdef]
  obtain ⟨N, hNdef⟩ : ∃ N : ℝ, N = M / X := ⟨_, rfl⟩
  rw [← hNdef] at hE1 hE2 hE3 hE4 hE5 hE6
  -- basic facts
  have h2b : 2 ≤ b := by omega
  have hbR8 : (8 : ℝ) ≤ b := by exact_mod_cast h8b
  have hbpos : (0 : ℝ) < b := by linarith only [hbR8]
  have hb1 : (1 : ℝ) ≤ b := by linarith only [hbR8]
  have hM : 0 < M := by
    rw [hMdef]
    positivity
  have hbM : (b : ℝ) ≤ M := by
    rw [hMdef]
    exact_mod_cast (Nat.lt_two_pow_self (n := b)).le
  have hX0 : 0 < X := by
    rw [hXdef]
    positivity
  have hNx : N * b ≤ M := by
    rw [hNdef, div_mul_eq_mul_div, div_le_iff₀ hX0, hXdef]
    exact mul_le_mul_of_nonneg_left (le_self_pow₀ hb1 (by omega)) hM.le
  have hN0 : 0 < N := by
    rw [hNdef]
    positivity
  have hgoal : -1 * M / X = -N := by
    rw [hNdef]
    ring
  rw [hgoal]
  -- a and the logarithm
  obtain ⟨ha1, _, ha2, _⟩ := d4n_clog b h2b
  rw [← ha] at ha1 ha2
  -- u, v
  have hu1 : 1 ≤ u := by omega
  have huv : u ≤ v := by omega
  obtain ⟨w, hwdef⟩ : ∃ w : ℕ, w = v + 1 - u := ⟨_, rfl⟩
  rw [← hwdef] at ht
  rw [← hwdef]
  have hwb : b ≤ 8 * w := by omega
  have hwR : (b : ℝ) / 8 ≤ w := by
    have : (b : ℝ) ≤ 8 * (w : ℝ) := by exact_mod_cast hwb
    linarith only [this]
  have hw0 : (0 : ℝ) < w := by linarith only [hwR, hbpos]
  have hvR : (v : ℝ) ≤ (b : ℝ) / 4 := by
    have h4 : 4 * v ≤ b := by omega
    have : 4 * (v : ℝ) ≤ b := by exact_mod_cast h4
    linarith only [this]
  -- B, nd, t
  have hB0R : (0 : ℝ) < B := lt_of_lt_of_le (by positivity) hB1
  have hB0 : 0 < B := by exact_mod_cast hB0R
  have hndle : (nd : ℝ) ≤ δ * B / 64 := by
    rw [hnd]
    exact Nat.floor_le (by positivity)
  have hndgt : δ * B / 64 < nd + 1 := by
    rw [hnd]
    exact Nat.lt_floor_add_one _
  have htle : (t : ℝ) ≤ δ * B * w / 64 := by
    rw [ht]
    exact Nat.floor_le (by positivity)
  have htgt : δ * B * w / 64 < t + 1 := by
    rw [ht]
    exact Nat.lt_floor_add_one _
  have hfl : (nd : ℝ) + (t : ℝ) / (w : ℝ) ≤ δ * B / 32 := by
    have h1 : (t : ℝ) / w ≤ δ * B / 64 := by
      rw [div_le_iff₀ hw0]
      linarith only [htle]
    linarith only [h1, hndle]
  have htlow : δ * c₀ * M / 512 - 1 ≤ t := by
    have h1 : c₀ * M / b * ((b : ℝ) / 8) ≤ B * w :=
      mul_le_mul hB1 hwR (by positivity) hB0R.le
    have e : c₀ * M / b * ((b : ℝ) / 8) = c₀ * M / 8 := by
      field_simp
    have h2 := mul_le_mul_of_nonneg_left h1 hδ0.le
    rw [e] at h2
    linarith only [h2, htgt]
  -- D
  have hD0 : 0 ≤ D := by
    rw [hD]
    exact mul_nonneg (mul_nonneg hM.le hl2.le) (by linarith only [hη1])
  have hDle : D ≤ M * (Real.log 2 - (Real.exp (-2 * lam * (1 - β)) + Γ / β)
      - lam * (1 - m)) := by
    have h1 : Real.exp (-2 * lam * (1 - β)) = e₀ / 16 := by
      rw [hβ, show -2 * lam * (1 - 1 / 2) = -lam by ring, hexp]
    have h2 : Γ / β = e₀ / 8 := by
      rw [hΓ, hβ]
      ring
    have h3 : lam * (1 - m) = e₀ / 16 := by
      rw [hm, ← hlamc]
      ring
    rw [hD, h1, h2, h3, he₀]
    apply le_of_eq
    ring
  refine ⟨by omega, hB0, hu1, huv, hD0, hfl, ?_⟩
  intro j hj W W0 medW medO hW hW0 hmed r lo hi hr hlo hhi
  rw [Finset.mem_range] at hj
  have h8j : 1 ≤ 8 ^ j := Nat.one_le_pow _ _ (by norm_num)
  have hr20 : 20 * a ≤ r := by
    rw [hr]
    exact Nat.le_mul_of_pos_right _ (by omega)
  obtain ⟨R, hRdef⟩ : ∃ R : ℝ, R = (2 : ℝ) ^ r := ⟨_, rfl⟩
  rw [← hRdef]
  have hRpoly : R ≤ (b : ℝ) ^ (40 * 8 ^ S) := by
    have ha' : (2 : ℝ)^a ≤ (b : ℝ)^2 := by
      rw [← Real.rpow_natCast 2 a]
      refine (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) ha2).trans ?_
      rw [mul_comm, Real.rpow_mul (by norm_num),
        Real.rpow_logb (by norm_num) (by norm_num) hbpos, Real.rpow_two]
    rw [hRdef, hr, mul_comm 20 a, mul_assoc, pow_mul]
    refine (pow_le_pow_left₀ (by positivity) ha' _).trans ?_
    rw [← pow_mul, ← mul_assoc]
    exact pow_le_pow_right₀ hb1 (Nat.mul_le_mul_left 40 (Nat.pow_le_pow_right (by norm_num) hj.le))
  have hRx : R ≤ x := hRpoly.trans hbx
  have hr4 : 4 * a ≤ r := by omega
  have hA4 : (b : ℝ) ^ 4 ≤ (2 : ℝ) ^ (4 * a) := by
    rw [mul_comm, pow_mul]
    exact pow_le_pow_left₀ hbpos.le ha1 4
  have hRA : (2 : ℝ) ^ (4 * a) ≤ R := by
    rw [hRdef]
    exact pow_le_pow_right₀ one_le_two hr4
  have hb34 : (b : ℝ) ^ 3 ≤ (b : ℝ) ^ 4 := pow_le_pow_right₀ hb1 (by norm_num)
  have hb24 : (b : ℝ) ^ 2 ≤ (b : ℝ) ^ 4 := pow_le_pow_right₀ hb1 (by norm_num)
  have hApos : 0 < (2 : ℝ) ^ (4 * a) := by positivity
  have hRpos : 0 < R := lt_of_lt_of_le hApos hRA
  have hR1 : 1 ≤ R := by
    rw [hRdef]
    exact one_le_pow₀ one_le_two
  have hloA : (2 : ℝ) ^ (4 * a) ≤ lo := by
    rw [hlo]
    push_cast
    exact pow_le_pow_right₀ one_le_two (by omega)
  have hlo3 : (lo : ℝ) ^ 3 ≤ R := by
    rw [hlo, hRdef]
    push_cast
    rw [← pow_mul]
    exact pow_le_pow_right₀ one_le_two (Nat.div_mul_le_self r 3)
  have hloR : (b : ℝ) ^ 3 ≤ lo := hb34.trans (hA4.trans hloA)
  have hlo1 : (1 : ℝ) ≤ lo := le_trans (one_le_pow₀ hb1) hloR
  have hhiR : (hi : ℝ) = R * (2 : ℝ) ^ (4 * a) := by
    rw [hhi, hRdef]
    push_cast
    rw [pow_add]
  obtain ⟨μ, hμdef⟩ : ∃ μ : ℝ, μ = (B : ℝ) / R := ⟨_, rfl⟩
  rw [← hμdef]
  have hμ0 : 0 < μ := by
    rw [hμdef]
    positivity
  have hμB : μ ≤ B := by
    rw [hμdef]
    exact div_le_self hB0R.le hR1
  have hμC : μ ≤ C₀ * M / b := hμB.trans hB2
  have hμlow : c₀ * N * b ≤ μ := by
    rw [hNdef, hμdef, le_div_iff₀ hRpos]
    refine le_trans ?_ hB1
    rw [le_div_iff₀ hbpos, hXdef]
    have he : c₀ * (M / (b : ℝ)^J) * b * R * b =
        c₀ * M * ((R * (b : ℝ)^2) / (b : ℝ)^J) := by ring
    rw [he]
    apply mul_le_of_le_one_right (by positivity)
    rw [div_le_one (by positivity)]
    refine (mul_le_mul_of_nonneg_right hRpoly (sq_nonneg _)).trans ?_
    rw [← pow_add]
    exact pow_le_pow_right₀ hb1 hJbig
  have hT : μ * (b : ℝ) ^ 3 ≤ B := by
    rw [hμdef, div_mul_eq_mul_div, div_le_iff₀ hRpos]
    exact mul_le_mul_of_nonneg_left (hb34.trans (hA4.trans hRA)) hB0R.le
  have hlo2 : (1 + (lo : ℝ)) ^ 2 * (μ * (b : ℝ) ^ 3) ≤ 4 * B := by
    have h1 : (1 + (lo : ℝ)) ^ 2 ≤ 4 * (lo : ℝ) ^ 2 := d5n_sq _ hlo1
    have h2 : (lo : ℝ) ^ 2 * (b : ℝ) ^ 3 ≤ R := by
      calc (lo : ℝ) ^ 2 * (b : ℝ) ^ 3 ≤ (lo : ℝ) ^ 2 * lo :=
            mul_le_mul_of_nonneg_left hloR (by positivity)
        _ = (lo : ℝ) ^ 3 := by ring
        _ ≤ R := hlo3
    have hμb3 : 0 ≤ μ * (b : ℝ) ^ 3 := by positivity
    have e : 4 * (lo : ℝ) ^ 2 * (μ * (b : ℝ) ^ 3)
        = 4 * B * ((lo : ℝ) ^ 2 * (b : ℝ) ^ 3 / R) := by
      rw [hμdef]
      field_simp
    calc (1 + (lo : ℝ)) ^ 2 * (μ * (b : ℝ) ^ 3)
        ≤ 4 * (lo : ℝ) ^ 2 * (μ * (b : ℝ) ^ 3) := mul_le_mul_of_nonneg_right h1 hμb3
      _ = 4 * B * ((lo : ℝ) ^ 2 * (b : ℝ) ^ 3 / R) := e
      _ ≤ 4 * B := mul_le_of_le_one_right (by positivity) ((div_le_one hRpos).2 h2)
  have hμb : μ * b ≤ B :=
    (mul_le_mul_of_nonneg_left (le_self_pow₀ hb1 (by norm_num)) hμ0.le).trans hT
  -- W / hi
  have hWb : (W : ℝ) ≤ ζ * M * b := by
    have h : Cw ≤ b * ζ := (div_le_iff₀ hζ0).1 hCwb
    linarith only [hW, mul_le_mul_of_nonneg_right h hM.le]
  have hhi_low : R * (b : ℝ) ^ 2 ≤ hi := by
    rw [hhiR]
    exact mul_le_mul_of_nonneg_left (hb24.trans hA4) hRpos.le
  have hWhi0 : 0 ≤ (W : ℝ) / hi := by positivity
  have hWhi : (W : ℝ) / hi ≤ ζ * (M / (R * b)) := by
    have h1 : (W : ℝ) / hi ≤ (ζ * M * b) / (R * (b : ℝ) ^ 2) :=
      div_le_div₀ (by positivity) hWb (by positivity) hhi_low
    have e : (ζ * M * b) / (R * (b : ℝ) ^ 2) = ζ * (M / (R * b)) := by
      field_simp
    linarith only [h1, e]
  have hMRb : c₀ * (M / (R * b)) ≤ μ := by
    rw [hμdef]
    have e : c₀ * (M / (R * b)) = c₀ * M / b / R := by
      field_simp
    rw [e]
    exact div_le_div_of_nonneg_right hB1 hRpos.le
  have hWhiM : (W : ℝ) / hi ≤ ζ * M / b := by
    refine hWhi.trans ?_
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_left hM.le hbpos (le_mul_of_one_le_left hbpos.le hR1)) hζ0.le
  have hWhiμ : (W : ℝ) / hi ≤ c₁ * μ / 16 := by
    have h1 : ζ * (M / (R * b)) ≤ ζ / c₀ * μ := by
      have h := mul_le_mul_of_nonneg_left hMRb (div_nonneg hζ0.le hc₀.le)
      have e : ζ / c₀ * (c₀ * (M / (R * b))) = ζ * (M / (R * b)) := by
        field_simp
      linarith only [h, e]
    have h2 : ζ / c₀ ≤ c₁ / 16 := by
      rw [div_le_iff₀ hc₀]
      linarith only [hζ3]
    linarith only [hWhi, h1, mul_le_mul_of_nonneg_right h2 hμ0.le]
  -- budget
  have e4 : 4 * C₀ * M / b = 4 * (C₀ * M / b) := by ring
  have hTκ : μ * (b : ℝ) ^ 3 ≤ κb * M :=
    d4n_scale _ (4 * C₀) κb M b hκb0 hbpos hM.le (by linarith only [hT, hB2, e4, hB0R]) hK1
  have hloTκ : (1 + (lo : ℝ)) ^ 2 * (μ * (b : ℝ) ^ 3) ≤ κb * M :=
    d4n_scale _ (4 * C₀) κb M b hκb0 hbpos hM.le (by linarith only [hlo2, hB2, e4]) hK1
  have hμbκ : μ * b ≤ κb * M :=
    d4n_scale _ (4 * C₀) κb M b hκb0 hbpos hM.le (by linarith only [hμb, hB2, e4, hB0R]) hK1
  have hWκ : (W : ℝ) / hi ≤ κb * M :=
    d4n_scale _ ζ κb M b hκb0 hbpos hM.le hWhiM hK2
  have hQ2κ : Real.log ((q : ℝ) + 2) ≤ κb * M := by
    have h := hK3
    rw [div_le_iff₀ hκb0] at h
    linarith only [h, mul_le_mul_of_nonneg_right hbM hκb0.le]
  have hmedR : ((medW : ℝ) + medO) * S ≤ W := by exact_mod_cast hmed
  have hmedW0 : (0 : ℝ) ≤ medW := Nat.cast_nonneg _
  have hmedO0 : (0 : ℝ) ≤ medO := Nat.cast_nonneg _
  have hsum : (medW : ℝ) + medO ≤ 6 * ζ * M / ε := by
    have hsmall : (medW : ℝ) + medO ≤ ζ * M := by
      apply le_of_mul_le_mul_right _ hS0
      linarith only [hmedR, hW, mul_le_mul_of_nonneg_right hCw hM.le]
    rw [le_div_iff₀ hε]
    linarith only [hsmall, mul_le_mul_of_nonneg_left hε1.le (add_nonneg hmedW0 hmedO0),
      hmedW0, hmedO0]
  have hmed' : (medW : ℝ) ≤ 6 * ζ * M / ε := by linarith only [hsum, hmedO0]
  have hmedOQ : (medO : ℝ) * Q ≤ e₀ / 8 * M := by
    have a0 : (medO : ℝ) ≤ 6 * ζ * M / ε := by linarith only [hsum, hmedW0]
    have a1 : (medO : ℝ) * ε ≤ 6 * ζ * M := (le_div_iff₀ hε).1 a0
    have a2 : ζ * (48 * Q) ≤ ε * e₀ := (le_div_iff₀ (by positivity)).1 hζ2
    have a3 : ((medO : ℝ) * Q) * ε ≤ (e₀ / 8 * M) * ε := by
      linarith only [mul_le_mul_of_nonneg_right a1 hQ0.le,
        mul_le_mul_of_nonneg_right a2 hM.le]
    exact le_of_mul_le_mul_right a3 hε
  have budget := d5n_budget M μ b ((1 + (lo : ℝ)) ^ 2) ((W : ℝ) / hi) Q
    (Real.log ((q : ℝ) + 2)) medO η κb hM.le hη.le hTκ hloTκ
    (by rw [← he₀]; exact hmedOQ) hWκ hQ2κ hμbκ hQ0.le (by rw [← he₀]; exact hκbeq)
  have hθ := d4n_theta lam m M μ hμ0
    (d4n_scale μ C₀ (lam * m / 12) M b hκ40 hbpos hM.le hμC hK4)
  -- square root
  have hsq : 13 * γ + δ + 5 * Real.sqrt (M / (μ / 4 * (2 : ℝ) ^ u)) ≤ Γ := by
    obtain ⟨U, hUdef⟩ : ∃ U : ℝ, U = (2 : ℝ) ^ u := ⟨_, rfl⟩
    rw [← hUdef] at hE7 ⊢
    have hU0 : 0 < U := by
      rw [hUdef]
      positivity
    have k1 : 4 * (b : ℝ) * R ≤ s ^ 2 * c₀ * U := by
      have h1 : 4 / (s ^ 2 * c₀) * b * R ≤ U :=
        (mul_le_mul_of_nonneg_left hRx (by positivity)).trans hE7
      have e : 4 / (s ^ 2 * c₀) * b * R * (s ^ 2 * c₀) = 4 * b * R := by
        field_simp
      have h2 := mul_le_mul_of_nonneg_right h1 (by positivity : (0 : ℝ) ≤ s ^ 2 * c₀)
      linarith only [h2, e]
    have k2 : c₀ * M ≤ B * b := (div_le_iff₀ hbpos).1 hB1
    have k3 : (4 * R * M) * c₀ ≤ (s ^ 2 * B * U) * c₀ := by
      linarith only [mul_le_mul_of_nonneg_left k2 (by positivity : (0 : ℝ) ≤ 4 * R),
        mul_le_mul_of_nonneg_left k1 hB0R.le]
    have k4 : 4 * R * M ≤ s ^ 2 * B * U := le_of_mul_le_mul_right k3 hc₀
    have hz : M / (μ / 4 * U) ≤ s ^ 2 := by
      rw [div_le_iff₀ (by positivity), hμdef]
      have e : s ^ 2 * ((B : ℝ) / R / 4 * U) = s ^ 2 * B * U / (4 * R) := by
        field_simp
      rw [e, le_div_iff₀ (by positivity)]
      linarith only [k4]
    have hsqrt : Real.sqrt (M / (μ / 4 * U)) ≤ s := Real.sqrt_le_iff.2 ⟨hs0.le, hz⟩
    rw [hγ, hδ, hΓ]
    rw [hs] at hsqrt
    linarith only [hsqrt, he₀0]
  -- first term
  have hW0R : (W0 : ℝ) ≤ W := by exact_mod_cast hW0
  have hW0b : (W0 : ℝ) / (b : ℝ) ^ 2 ≤ ζ * M := by
    rw [div_le_iff₀ (by positivity)]
    have h : ζ * M * b ≤ ζ * M * (b : ℝ) ^ 2 :=
      mul_le_mul_of_nonneg_left (le_self_pow₀ hb1 (by norm_num)) (by positivity)
    linarith only [hW0R.trans hWb, h]
  have hT1 := d5n_term1 medW ((W0 : ℝ) / (b : ℝ) ^ 2) t ζ M ε δ c₀ cρ N b b hε hε1 hδ0 hc₀
    hcρ0 hcρ1 hM.le hbpos.le hζ1 hmed' hW0b htlow hE1 hNx
  have hterm1 : Real.exp ((medW : ℝ) + (W0 : ℝ) / (b : ℝ) ^ 2)
      * ((3 + Real.exp (-1)) / 4) ^ t ≤ Real.exp (-(N + 3)) := by
    rw [hρ t, ← Real.exp_add]
    exact Real.exp_le_exp.2 (by linarith only [hT1])
  -- flag term
  have hδb : 3072 ≤ δ * b := by
    have h := (div_le_iff₀ hδ0).1 hK6
    linarith only [h]
  have hterm2 := d5n_term2 B b v nd δ N hvR (by linarith only [hndgt]) hδb
    (by linarith only [hE2, hμlow, hμB, hB0R, hbpos])
  -- remaining terms
  have h3 : N + 3 ≤ μ / 8 := by linarith only [hE3, hμlow, hbpos]
  have h5 : N + 3 ≤ δ * μ / 16 := by
    linarith only [hE4, mul_le_mul_of_nonneg_left hμlow hδ0.le, hbpos]
  have h6 : N + 3 ≤ γ ^ 2 * μ / 32 := by
    linarith only [hE5, mul_le_mul_of_nonneg_left hμlow (sq_nonneg γ), hbpos]
  have h7N : (N + 1) + 2 ≤ c₁ * μ / 8 := by
    linarith only [hE6, mul_le_mul_of_nonneg_left hμlow hc₁.le, hbpos]
  have h7 := d4n_term6 ((W : ℝ) / hi) μ m lam M c₁ (N + 1) hm hm0 hlam0 hM hμ0.le hWhi0 hWhiμ
    (d4n_scale μ C₀ (c₁ * lam * m / (288 * (1 + 2 / (lam * m)))) M b hκ30 hbpos hM.le hμC
      hK5) h7N
  refine ⟨hsq, hDle, hθ, ?_, ?_⟩
  · rw [hD]
    exact budget
  · exact d5n_final _ _ μ δ γ _ N hterm1 hterm2 h3 hμ0.le h5 h6 (by linarith only [h7])

end Thm7

open Thm7

universe uG

/-- Theorem 7 (iv), with arbitrary linear wire constant. -/
theorem theorem7Depth5Frac : Theorem7Depth5Frac.{uG} := by
  intro Cw η c₀ C₀ hη hη1 hc₀ hC₀ q hq
  obtain ⟨Jn, J, hJn0, hJ, lam, m, δ, γ, β, Γ, hlam, hm0, hm1, hδ, hδ1, hγ, hβ, hβ1, b₀, hnum⟩ :=
    num5F Cw η c₀ C₀ hη hη1 hc₀ hC₀ q hq
  refine ⟨J, hJ, 1, one_pos, max b₀ 4, ?_⟩
  intro b hb B hB1 hB2 G _ u v Cf w hC hCq hW hL
  set C := Cf w
  obtain ⟨hb1, hBpos, hu, huv, hD0, hdef, hs⟩ :=
    hnum b (le_of_max_le_left hb) B hB1 hB2 _ _ _ _ _ rfl rfl rfl rfl rfl _ rfl
  set a := Nat.clog 2 b with ha
  have hT : (range Jn).Nonempty := ⟨0, by simp [hJn0]⟩
  have hdis : ∀ s ∈ range Jn, ∀ s' ∈ range Jn, s < s' →
      2 ^ (20 * a * 8 ^ s + 4 * a) ≤ 2 ^ (20 * a * 8 ^ s' / 3) := by
    intro s _ s' _ hss
    apply Nat.pow_le_pow_right (by norm_num)
    have h1 : 8 ^ (s + 1) ≤ 8 ^ s' := Nat.pow_le_pow_right (by norm_num) hss
    have h2 : 1 ≤ 8 ^ s := Nat.one_le_pow _ _ (by norm_num)
    have h3 : 20 * a * (8 * 8 ^ s) ≤ 20 * a * 8 ^ s' := by
      rw [pow_succ, mul_comm (8 ^ s) 8] at h1
      exact Nat.mul_le_mul_left _ h1
    have h4 : 20 * a * 1 ≤ 20 * a * 8 ^ s := Nat.mul_le_mul_left _ h2
    have h5 : 20 * a * (8 * 8 ^ s) = 8 * (20 * a * 8 ^ s) := by ring
    rw [h5] at h3
    generalize 20 * a * 8 ^ s = x at h3 h4 ⊢
    generalize 20 * a * 8 ^ s' = y at h3 ⊢
    omega
  obtain ⟨s, hsT, hmed⟩ := Wires5.exists_med_le C (range Jn)
    (fun s => 2 ^ (20 * a * 8 ^ s / 3)) (fun s => 2 ^ (20 * a * 8 ^ s + 4 * a)) hdis hT
  rw [card_range] at hmed
  have hadd := Wires5.outWires_add C
  have hW0 : C.outWires 0 ≤ C.wires := by omega
  have hmed' : (medWires C (2 ^ (20 * a * 8 ^ s / 3)) (2 ^ (20 * a * 8 ^ s + 4 * a)) +
      medOut C (2 ^ (20 * a * 8 ^ s / 3)) (2 ^ (20 * a * 8 ^ s + 4 * a))) * Jn ≤ C.wires := by
    omega
  obtain ⟨hΓ, hD, hθ, hbud, hsum⟩ :=
    hs s hsT C.wires (C.outWires 0) _ _ hW hW0 hmed' _ _ _ rfl rfl rfl
  have hcore := core5F u v w C hC q hCq hb1 hBpos (20 * a * 8 ^ s) _ _
    (2 ^ (20 * a * 8 ^ s / 3)) (2 ^ (20 * a * 8 ^ s + 4 * a)) _ _ hu huv (by positivity)
    hδ hδ1 hγ hβ hβ1 hlam hm0 hm1 hD0 hdef hΓ hD hθ hL hbud
  refine term_le_min u v C w ((hcore.trans hsum).trans (Real.exp_le_exp.2 ?_))
  have hb4 : (4 : ℝ) ≤ b := by exact_mod_cast le_of_max_le_right hb
  have hl : 1 ≤ Real.log b := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    linarith [Real.exp_one_lt_d9]
  rw [neg_mul, neg_div, neg_div, neg_le_neg_iff]
  exact div_le_div_of_nonneg_left (by positivity) (by positivity)
    (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hl))

end SelectiveLookup
