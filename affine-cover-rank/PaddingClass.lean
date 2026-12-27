import PaddingEntropy

/-!
# Proposition 2 (padding): the consequence for classes of instances

A *sign instance with floor `δ`* (`Instance δ`) consists of a dimension `n`, a sign label `f`,
row and column sets `X, Y` with the representation floor `δ`, and a presentation of `X` as a
union of `s` affine pieces. `Instance.pad` is the padded instance of Proposition 2.

`padding_consequence`: for a class of instances cut out by a condition `P s L` on the number of
pieces and `L = log₂(2 sp f)` that is preserved when `L` grows, a bound `k ≤ D₀ (2 + r)^c` for
the members with density of `-1` at most `1/L` and spectral entropy at most `4` implies
`k ≤ D₁ (2 + r)^{2c}` for all members, with `D₁ = D₁ c D₀` explicit.
`padding_fixed_pieces` (at most `s` pieces) and `padding_polynomial_pieces` (`s ≤ C L^B`) are
the two cases stated in the paper.
-/

namespace AffineCoverRank.Padding

open Finset Real Flats

noncomputable section

/-- A sign instance with representation floor `δ` whose rows are a union of `s` affine pieces. -/
structure Instance (δ : ℝ) where
  n : ℕ
  f : Cube n → ℝ
  sign : ∀ x, f x = 1 ∨ f x = -1
  X : Finset (Cube n)
  Y : Finset (Cube n)
  s : ℕ
  D : Fin s → Space n
  a : Fin s → Cube n
  pieces : ∀ x, x ∈ X ↔ ∃ i, x + a i ∈ D i
  floor : ∀ z, δ * 2 ^ n ≤ ((X.filter fun x => x + z ∈ Y).card : ℝ)

namespace Instance

variable {δ : ℝ} (I : Instance δ)

/-- The Walsh sparsity `k`. -/
def k : ℕ := sp I.f
/-- The rank `r` of the restricted table. -/
def r : ℕ := (tbl I.f I.X I.Y).rank
/-- `L = log₂(2k)`. -/
def L : ℝ := logb 2 (2 * (I.k : ℝ))
/-- The fraction of points where the label is `-1`. -/
def density : ℝ := ((minus I.f).card : ℝ) / 2 ^ I.n

/-- The padded instance of Proposition 2: same floor, same number of pieces. -/
def pad (b : ℕ) : Instance δ where
  n := I.n + b
  f := padLabel b I.f
  sign := padLabel_sign b I.f
  X := padSet b I.X
  Y := padSet b I.Y
  s := I.s
  D := fun i => padSpace b (I.D i)
  a := fun i => padShift b (I.a i)
  pieces := pad_pieces b I.X I.D I.a I.pieces
  floor := pad_floor b I.X I.Y I.floor

end Instance

/-- The constant `A_c` with `(32 L)^{c-1} ≤ A_c √k`. -/
def Ac (c : ℝ) : ℝ := 2 * (64 * c) ^ (c - 1)

/-- The constant of the conclusion, depending only on `c` and `D₀`. -/
def D₁ (c D₀ : ℝ) : ℝ := (2 + 2 * D₀ * Ac c) ^ 2

lemma Ac_pos {c : ℝ} (hc : 1 ≤ c) : 0 < Ac c := by
  unfold Ac
  have : 0 < (64 * c) ^ (c - 1) := rpow_pos_of_pos (by linarith) _
  positivity

lemma log_power_bound {c k : ℝ} (hc : 1 ≤ c) (hk : 1 ≤ k) :
    (32 * logb 2 (2 * k)) ^ (c - 1) ≤ Ac c * Real.sqrt k := by
  set y := 2 * k with hy
  have y1 : 1 ≤ y := by linarith
  have y0 : 0 < y := by linarith
  set a : ℝ := 1 / (2 * c) with ha
  have c0 : 0 < c := by linarith
  have hL : logb 2 y ≤ 2 * c * y ^ a := by
    have h := logb_le_three_quarters (rpow_pos_of_pos y0 a)
    rw [logb_rpow_eq_mul_logb_of_pos y0] at h
    have e : logb 2 y = 2 * c * (a * logb 2 y) := by rw [ha]; field_simp
    have nn := rpow_nonneg y0.le a
    rw [e]
    nlinarith
  have L0 : 0 ≤ logb 2 y := logb_nonneg one_lt_two y1
  have expo : a * (c - 1) ≤ 1 / 2 := by
    rw [ha, div_mul_eq_mul_div, one_mul, div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have root : y ^ ((1 : ℝ) / 2) ≤ 2 * Real.sqrt k := by
    rw [← Real.sqrt_eq_rpow, hy, Real.sqrt_mul (by norm_num)]
    exact mul_le_mul_of_nonneg_right (Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩)
      (Real.sqrt_nonneg k)
  have cpos : 0 ≤ (64 * c) ^ (c - 1) := rpow_nonneg (by linarith) _
  calc (32 * logb 2 y) ^ (c - 1) ≤ (64 * c * y ^ a) ^ (c - 1) :=
        rpow_le_rpow (by positivity) (by linarith) (by linarith)
    _ = (64 * c) ^ (c - 1) * (y ^ a) ^ (c - 1) :=
        mul_rpow (by positivity) (rpow_nonneg y0.le a)
    _ = (64 * c) ^ (c - 1) * y ^ (a * (c - 1)) := by rw [← rpow_mul y0.le]
    _ ≤ (64 * c) ^ (c - 1) * y ^ ((1 : ℝ) / 2) :=
        mul_le_mul_of_nonneg_left (rpow_le_rpow_of_exponent_le y1 expo) cpos
    _ ≤ (64 * c) ^ (c - 1) * (2 * Real.sqrt k) := mul_le_mul_of_nonneg_left root cpos
    _ = Ac c * Real.sqrt k := by unfold Ac; ring

/-- The last step of the proof: `k ≤ 2 + 2 D₀ E T`, `E ≤ A √k` give `k ≤ (2 + 2 D₀ A)² T²`. -/
lemma square_step {k D₀ A E T : ℝ} (hk : 1 ≤ k) (hD : 0 < D₀) (hA : 0 < A) (hT : 1 ≤ T)
    (hE : E ≤ A * Real.sqrt k) (h : k ≤ 2 + 2 * D₀ * E * T) :
    k ≤ (2 + 2 * D₀ * A) ^ 2 * T ^ 2 := by
  set K := Real.sqrt k with hK
  have K1 : 1 ≤ K := by rw [hK]; exact Real.one_le_sqrt.mpr hk
  have kk : k = K * K := (Real.mul_self_sqrt (by linarith)).symm
  have step : K * K ≤ (2 + 2 * D₀ * A) * T * K := by
    have h1 : 2 * D₀ * E * T ≤ 2 * D₀ * (A * K) * T :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hE (by positivity)) (by linarith)
    have h2 : 1 ≤ T * K := by nlinarith
    nlinarith
  have le : K ≤ (2 + 2 * D₀ * A) * T := le_of_mul_le_mul_right step (by linarith)
  have sq := mul_le_mul le le (by linarith) (by positivity)
  rw [kk]
  nlinarith

/-- **Proposition 2, consequence (general class).** Let `P s L` be a condition on the number
of pieces and on `L = log₂(2k)` which persists when `L` increases. If every instance of the
class with floor `δ` whose label equals `-1` on a fraction at most `1/L` of the points and has
spectral entropy at most `4` satisfies `k ≤ D₀ (2 + r)^c`, then every instance of the class
satisfies `k ≤ D₁ (2 + r)^{2c}`, `D₁ = D₁ c D₀`. -/
theorem padding_consequence {δ : ℝ} (P : ℕ → ℝ → Prop)
    (mono : ∀ s L L', 1 ≤ L → L ≤ L' → P s L → P s L') {c D₀ : ℝ} (hc : 1 ≤ c) (hD : 0 < D₀)
    (hyp : ∀ I : Instance δ, P I.s I.L → I.density ≤ 1 / I.L → spectralEntropy I.f ≤ 4 →
      (I.k : ℝ) ≤ D₀ * (2 + (I.r : ℝ)) ^ c) :
    ∀ I : Instance δ, P I.s I.L → (I.k : ℝ) ≤ D₁ c D₀ * (2 + (I.r : ℝ)) ^ (2 * c) := by
  intro I hP
  have A0 := Ac_pos hc
  have r0 : (0 : ℝ) ≤ I.r := Nat.cast_nonneg _
  set T : ℝ := (2 + (I.r : ℝ)) ^ c with hT
  have T1 : 1 ≤ T := one_le_rpow (by linarith) (by linarith)
  have TT : (2 + (I.r : ℝ)) ^ (2 * c) = T ^ 2 := by
    rw [hT, mul_comm, rpow_mul (by linarith), rpow_two]
  rw [TT]
  have big : 4 ≤ D₁ c D₀ := by
    unfold D₁
    have : 0 ≤ 2 * D₀ * Ac c := by positivity
    nlinarith
  by_cases small : I.k ≤ 1
  · have : (I.k : ℝ) ≤ 1 := by exact_mod_cast small
    nlinarith
  have k2 : (2 : ℝ) ≤ I.k := by
    have : 2 ≤ I.k := by omega
    exact_mod_cast this
  set k : ℝ := (I.k : ℝ) with hk
  -- the padding parameter
  have L2 : 2 ≤ I.L := by
    have h := logb_le_logb_of_le (b := 2) one_lt_two (by norm_num : (0 : ℝ) < 4)
      (show (4 : ℝ) ≤ 2 * k by linarith)
    have e : logb 2 (4 : ℝ) = 2 := by
      rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, logb_pow, logb_self_eq_one one_lt_two]
      norm_num
    rw [e] at h; exact h
  set L := I.L with hL
  have Ldef : L = logb 2 (2 * k) := rfl
  have lL1 : 1 ≤ logb 2 L := by
    have h := logb_le_logb_of_le (b := 2) one_lt_two (by norm_num : (0 : ℝ) < 2) L2
    rwa [logb_self_eq_one one_lt_two] at h
  set b : ℕ := ⌈logb 2 L⌉₊ + 4 with hb
  have Lpow : (2 : ℝ) ^ (logb 2 L) = L := rpow_logb (by norm_num) (by norm_num) (by linarith)
  have blo : 16 * L ≤ (2 : ℝ) ^ b := by
    rw [hb, pow_add, ← rpow_natCast 2 ⌈logb 2 L⌉₊]
    have : L ≤ (2 : ℝ) ^ ((⌈logb 2 L⌉₊ : ℕ) : ℝ) := by
      rw [← Lpow]
      exact (rpow_le_rpow_of_exponent_le one_le_two (Nat.le_ceil _)).trans_eq (by rw [Lpow])
    linarith
  have bhi : (2 : ℝ) ^ b ≤ 32 * L := by
    rw [hb, pow_add, ← rpow_natCast 2 ⌈logb 2 L⌉₊]
    have : (2 : ℝ) ^ ((⌈logb 2 L⌉₊ : ℕ) : ℝ) ≤ 2 * L := by
      have lt := (Nat.ceil_lt_add_one (by linarith : 0 ≤ logb 2 L)).le
      refine (rpow_le_rpow_of_exponent_le one_le_two lt).trans_eq ?_
      rw [rpow_add (by norm_num), Lpow, rpow_one, mul_comm]
    linarith
  have b3 : 3 ≤ b := by omega
  -- the padded instance
  let I' := I.pad b
  obtain ⟨klo, khi⟩ := sp_padLabel b I.f I.sign
  set k' : ℝ := (I'.k : ℝ) with hk'
  change (k - 1) * 2 ^ b - 1 ≤ k' at klo
  change k' ≤ (k + 1) * 2 ^ b + 1 at khi
  have kk' : k ≤ k' := by
    have t := mul_le_mul_of_nonneg_left (show (32 : ℝ) ≤ 2 ^ b by linarith)
      (by linarith : 0 ≤ k - 1)
    linarith
  have L'def : I'.L = logb 2 (2 * k') := rfl
  have LL' : L ≤ I'.L := by
    rw [L'def, Ldef]
    exact logb_le_logb_of_le one_lt_two (by linarith) (by linarith)
  have L'9 : I'.L ≤ 9 * L := by
    have Lk : L ≤ 2 * k := by
      have := logb_le_three_quarters (show (0 : ℝ) < 2 * k by linarith)
      rw [Ldef]; linarith
    have up : 2 * k' ≤ (2 * k) ^ (9 : ℕ) := by
      have t1 : (k + 1) * 2 ^ b ≤ (k + 1) * (32 * L) :=
        mul_le_mul_of_nonneg_left bhi (by linarith)
      have t2 : (k + 1) * (32 * L) ≤ (2 * k) * (32 * (2 * k)) :=
        mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)
      have h1 : 2 * k' ≤ 256 * k ^ 2 + 2 := by
        linarith [(by ring : (2 * k) * (32 * (2 * k)) = 128 * k ^ 2)]
      have h2 : k ^ 2 ≤ k ^ 9 := pow_le_pow_right₀ (by linarith) (by norm_num)
      have h3 : (1 : ℝ) ≤ k ^ 2 := one_le_pow₀ (by linarith)
      rw [mul_pow]; norm_num; nlinarith
    have h := logb_le_logb_of_le (b := 2) one_lt_two (by linarith : (0 : ℝ) < 2 * k') up
    rw [logb_pow] at h
    rw [L'def]; exact h.trans_eq (by rw [Ldef]; norm_num)
  have L'0 : 0 < I'.L := by linarith
  obtain ⟨dens, dle⟩ := pad_density b I.f
  have μle : ((minus I.f).card : ℝ) / (2 ^ b * 2 ^ I.n) ≤ 1 / (16 * L) := by
    rw [← dens]
    refine dle.trans ?_
    rw [div_le_div_iff₀ (by positivity) (by linarith)]
    linarith
  have hdens : I'.density ≤ 1 / I'.L := by
    change ((minus (padLabel b I.f)).card : ℝ) / 2 ^ (I.n + b) ≤ 1 / I'.L
    rw [dens]
    refine μle.trans ?_
    rw [div_le_div_iff₀ (by linarith) L'0]
    linarith
  have hent : spectralEntropy I'.f ≤ 4 := by
    have h := pad_entropy b b3 I.f
    set μ := ((minus I.f).card : ℝ) / (2 ^ b * 2 ^ I.n) with hμ
    have μ0 : 0 ≤ μ := by positivity
    have lk' : logb 2 k' ≤ I'.L := by
      rw [L'def, logb_mul (by norm_num) (by linarith), logb_self_eq_one one_lt_two]
      linarith
    have lk0 : 0 ≤ logb 2 k' := logb_nonneg one_lt_two (by linarith)
    have prod : 4 * μ * logb 2 k' ≤ 9 / 4 := by
      have h1 : 4 * μ * logb 2 k' ≤ 4 * (1 / (16 * L)) * (9 * L) :=
        mul_le_mul (by linarith) (lk'.trans L'9) lk0 (by positivity)
      refine h1.trans_eq ?_
      field_simp; norm_num
    change spectralEntropy (padLabel b I.f) ≤ 4
    change spectralEntropy (padLabel b I.f) ≤ h2 (4 * μ) + 4 * μ * logb 2 k' at h
    linarith [h2_le_one (x := 4 * μ)]
  have hP' : P I'.s I'.L := mono I.s L I'.L (by linarith) LL' hP
  have bound := hyp I' hP' hdens hent
  change k' ≤ D₀ * (2 + (I'.r : ℝ)) ^ c at bound
  -- the rank of the padded table
  have rk : (I'.r : ℝ) ≤ ((I.r : ℝ) + 1) * 2 ^ b := by
    exact_mod_cast pad_rank b I.f I.sign I.X I.Y
  have base : 2 + (I'.r : ℝ) ≤ 32 * L * (2 + (I.r : ℝ)) := by
    have : ((I.r : ℝ) + 1) * 2 ^ b ≤ ((I.r : ℝ) + 1) * (32 * L) :=
      mul_le_mul_of_nonneg_left bhi (by linarith)
    have e : 32 * L * (2 + (I.r : ℝ)) = ((I.r : ℝ) + 1) * (32 * L) + 32 * L := by ring
    rw [e]; linarith
  have r'0 : (0 : ℝ) ≤ I'.r := Nat.cast_nonneg _
  have L0 : 0 < 32 * L := by linarith
  set E : ℝ := (32 * L) ^ (c - 1) with hE
  have pw : (2 + (I'.r : ℝ)) ^ c ≤ E * (32 * L) * T := by
    calc (2 + (I'.r : ℝ)) ^ c ≤ (32 * L * (2 + (I.r : ℝ))) ^ c :=
          rpow_le_rpow (by linarith) base (by linarith)
      _ = (32 * L) ^ c * T := mul_rpow L0.le (by linarith)
      _ = E * (32 * L) * T := by
          rw [hE, rpow_sub_one L0.ne']; field_simp
  have E0 : 0 ≤ E := rpow_nonneg L0.le _
  have main : k ≤ 2 + 2 * D₀ * E * T := by
    have h1 : k' ≤ D₀ * (E * (32 * L) * T) := bound.trans (mul_le_mul_of_nonneg_left pw hD.le)
    have h2 : 16 * L * (k - 1) - 1 ≤ k' := by
      linarith [mul_le_mul_of_nonneg_right blo (by linarith : 0 ≤ k - 1)]
    by_contra hn
    push Not at hn
    have h3 : 16 * L * (k - 2 - 2 * D₀ * E * T) ≤ 1 - 16 * L := by
      have e : 16 * L * (k - 2 - 2 * D₀ * E * T) =
          16 * L * (k - 1) - 16 * L - D₀ * (E * (32 * L) * T) := by ring
      rw [e]; linarith
    have h4 : 0 < 16 * L * (k - 2 - 2 * D₀ * E * T) := mul_pos (by linarith) (by linarith)
    linarith
  have EA : E ≤ Ac c * Real.sqrt k := by
    rw [hE, Ldef]; exact log_power_bound hc (by linarith)
  exact square_step (by linarith) hD A0 T1 EA main

/-- **Proposition 2, consequence, for at most `s` pieces.** -/
theorem padding_fixed_pieces {δ : ℝ} (s : ℕ) {c D₀ : ℝ} (hc : 1 ≤ c) (hD : 0 < D₀)
    (hyp : ∀ I : Instance δ, I.s ≤ s → I.density ≤ 1 / I.L → spectralEntropy I.f ≤ 4 →
      (I.k : ℝ) ≤ D₀ * (2 + (I.r : ℝ)) ^ c) :
    ∀ I : Instance δ, I.s ≤ s → (I.k : ℝ) ≤ D₁ c D₀ * (2 + (I.r : ℝ)) ^ (2 * c) :=
  padding_consequence (fun s' _ => s' ≤ s) (fun _ _ _ _ _ h => h) hc hD hyp

/-- **Proposition 2, consequence, for `s ≤ C L^B` pieces.** -/
theorem padding_polynomial_pieces {δ : ℝ} {C B : ℝ} (hC : 0 ≤ C) (hB : 0 ≤ B) {c D₀ : ℝ}
    (hc : 1 ≤ c) (hD : 0 < D₀)
    (hyp : ∀ I : Instance δ, (I.s : ℝ) ≤ C * I.L ^ B → I.density ≤ 1 / I.L →
      spectralEntropy I.f ≤ 4 → (I.k : ℝ) ≤ D₀ * (2 + (I.r : ℝ)) ^ c) :
    ∀ I : Instance δ, (I.s : ℝ) ≤ C * I.L ^ B →
      (I.k : ℝ) ≤ D₁ c D₀ * (2 + (I.r : ℝ)) ^ (2 * c) :=
  padding_consequence (fun s' L => (s' : ℝ) ≤ C * L ^ B)
    (fun _ L L' h1 hL h => h.trans (mul_le_mul_of_nonneg_left
      (rpow_le_rpow (by linarith) hL hB) hC)) hc hD hyp

#print axioms pad_pieces
#print axioms pad_codim
#print axioms pad_floor
#print axioms pad_rank
#print axioms sp_padInd
#print axioms sp_padLabel
#print axioms pad_density
#print axioms small_density_entropy
#print axioms pad_entropy
#print axioms padding_consequence
#print axioms padding_fixed_pieces
#print axioms padding_polynomial_pieces

end

end AffineCoverRank.Padding
