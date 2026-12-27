module

public import ClockList
public import RationalTurn

@[expose] public section

/-! Instrumented phase evaluation: Machin's formula for `π`, reduction of the turn, the
exponential series and the final rational shrinking; the twin of `rationalTurn`. -/
namespace ThresholdCounting
open Counted Finset

lemma List.sum_map_range {M : Type} [AddCommMonoid M] (f : ℕ → M) (n : ℕ) :
    ((List.range n).map f).sum = ∑ k ∈ Finset.range n, f k := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.range_succ, List.map_append, List.sum_append, ih,
      Finset.sum_range_succ]; simp

/-- Power by repeated multiplication, one charged product per unit of the exponent. -/
def cpow (x : ℚ) : ℕ → Counted ℚ
  | 0 => pure 1
  | k+1 => do
    let r ← cpow x k
    cmul r x

lemma cpow_val (x : ℚ) (k : ℕ) : (cpow x k).val = x ^ k := by
  induction k with
  | zero => simp [cpow]
  | succ k ih => simp [cpow, ih, pow_succ]

abbrev powB (b K : ℕ) : ℕ := K * (4 * (b * K + b) + 5)^2

lemma cpow_cost {x : ℚ} {b : ℕ} (hx : Fits x b) {k K : ℕ} (hk : k ≤ K) :
    (cpow x k).cost ≤ powB b K := by
  have main : (cpow x k).cost ≤ k * (4 * (b * K + b) + 5)^2 := by
    induction k with
    | zero => simp [cpow]
    | succ k ih =>
      have h1 := ih (by omega)
      have h2 := opCost_le' (hx.pow k) hx (G := b * K + b)
        ((Nat.mul_le_mul_left b (by omega : k ≤ K)).trans (Nat.le_add_right _ _))
        (Nat.le_add_left _ _)
      simp only [cpow, bind_cost, cmul_cost, cpow_val]
      rw [Nat.succ_mul]; omega
  exact main.trans (Nat.mul_le_mul_right _ hk)

/-- One term of the arctangent series. -/
def carctanTerm (x : ℚ) (k : ℕ) : Counted ℚ := do
  let s ← cpow (-1) k
  let y ← cpow x (2*k+1)
  let a ← cmul s y
  cdiv a ((2*k+1 : ℕ) : ℚ)

def carctanSum (x : ℚ) (n : ℕ) : Counted ℚ := csum (carctanTerm x) (List.range n)

lemma carctanSum_val (x : ℚ) (n : ℕ) : (carctanSum x n).val = arctanSum x n := by
  simp only [carctanSum, csum_val, arctanSum, ← List.sum_map_range]
  simp [carctanTerm, cpow_val]

abbrev atS (b n : ℕ) : ℕ := b * (2*n) + 2*n
abbrev atB (b n : ℕ) : ℕ := powB 0 n + powB b (2*n) + 2 * (4 * atS b n + 5)^2

lemma carctanTerm_fits {x : ℚ} {b : ℕ} (hx : Fits x b) {k n : ℕ} (hk : k < n) :
    Fits (carctanTerm x k).val (atS b n) := by
  have h := (((Fits.one.neg).pow k).mul (hx.pow (2*k+1))).div (Fits.natSelf (2*k+1))
  simp only [carctanTerm, bind_val, cdiv_val, cmul_val, cpow_val]
  refine h.mono ?_
  have : b * (2*k+1) ≤ b * (2*n) := Nat.mul_le_mul_left _ (by omega)
  unfold atS; omega

lemma carctanTerm_cost {x : ℚ} {b : ℕ} (hx : Fits x b) {k n : ℕ} (hk : k < n) :
    (carctanTerm x k).cost ≤ atB b n := by
  have e : b * (2*k+1) ≤ b * (2*n) := Nat.mul_le_mul_left _ (by omega)
  have h1 := cpow_cost (Fits.one.neg) (k := k) (K := n) hk.le
  have h2 := cpow_cost hx (k := 2*k+1) (K := 2*n) (by omega)
  have h3 := opCost_le' ((Fits.one.neg).pow k) (hx.pow (2*k+1)) (G := atS b n)
    (by unfold atS; omega) (by unfold atS; omega)
  have h4 := opCost_le' (((Fits.one.neg).pow k).mul (hx.pow (2*k+1))) (Fits.natSelf (2*k+1))
    (G := atS b n) (by unfold atS; omega) (by unfold atS; omega)
  simp only [carctanTerm, bind_cost, cdiv_cost, cmul_cost, cpow_val, cmul_val, atB]
  omega

lemma carctanSum_fits {x : ℚ} {b : ℕ} (hx : Fits x b) (n : ℕ) :
    Fits (carctanSum x n).val ((atS b n + 1) * n) := by
  have := csum_fits (carctanTerm x) (List.range n) (s := atS b n)
    (fun k hk => carctanTerm_fits hx (List.mem_range.mp hk))
  rwa [List.length_range] at this

lemma carctanSum_cost {x : ℚ} {b : ℕ} (hx : Fits x b) (n : ℕ) :
    (carctanSum x n).cost ≤ sumB n (atB b n) (atS b n) := by
  have := csum_cost (carctanTerm x) (List.range n) (c := atB b n) (s := atS b n)
    (fun k hk => carctanTerm_cost hx (List.mem_range.mp hk))
    (fun k hk => carctanTerm_fits hx (List.mem_range.mp hk))
  rwa [List.length_range] at this

def cmachin (p : ℕ) : Counted ℚ := do
  let a ← carctanSum 5⁻¹ (p+16)
  let b ← carctanSum 239⁻¹ (p+16)
  let u ← cmul 16 a
  let v ← cmul 4 b
  csub u v

lemma cmachin_val (p : ℕ) : (cmachin p).val = machin p := by
  simp [cmachin, machin, carctanSum_val]

lemma fits_inv5 : Fits (5⁻¹ : ℚ) 8 :=
  (by simpa using Fits.nat (k := 5) (n := 8) (by decide) : Fits (5:ℚ) 8).inv
lemma fits_inv239 : Fits (239⁻¹ : ℚ) 8 :=
  (by simpa using Fits.nat (k := 239) (n := 8) (by decide) : Fits (239:ℚ) 8).inv
lemma fits_lit4 : Fits (4:ℚ) 4 := by simpa using Fits.nat (k := 4) (n := 4) (by decide)
lemma fits_lit16 : Fits (16:ℚ) 4 := by simpa using Fits.nat (k := 16) (n := 4) (by decide)

/-- Size of each arctangent sum in `machin p`. -/
abbrev mcA (p : ℕ) : ℕ := (atS 8 (p+16) + 1) * (p+16)
abbrev mcS (p : ℕ) : ℕ := 2 * mcA p + 9
abbrev mcB (p : ℕ) : ℕ :=
  2 * sumB (p+16) (atB 8 (p+16)) (atS 8 (p+16)) + 3 * (4 * mcS p + 5)^2

lemma cmachin_fits (p : ℕ) : Fits (cmachin p).val (mcS p) := by
  have h := (fits_lit16.mul (carctanSum_fits fits_inv5 (p+16))).sub
    (fits_lit4.mul (carctanSum_fits fits_inv239 (p+16)))
  simp only [cmachin, bind_val, csub_val, cmul_val]
  exact h.mono (by unfold mcS mcA; omega)

lemma cmachin_cost (p : ℕ) : (cmachin p).cost ≤ mcB p := by
  have a := carctanSum_fits fits_inv5 (p+16)
  have b := carctanSum_fits fits_inv239 (p+16)
  have c1 := carctanSum_cost fits_inv5 (p+16)
  have c2 := carctanSum_cost fits_inv239 (p+16)
  have h1 := opCost_le' fits_lit16 a (G := mcS p) (by unfold mcS; omega)
    (by unfold mcS mcA; omega)
  have h2 := opCost_le' fits_lit4 b (G := mcS p) (by unfold mcS; omega)
    (by unfold mcS mcA; omega)
  have h3 := opCost_le' (fits_lit16.mul a) (fits_lit4.mul b) (G := mcS p)
    (by unfold mcS mcA; omega) (by unfold mcS mcA; omega)
  simp only [cmachin, bind_cost, csub_cost, cmul_cost, cmul_val, mcB]
  omega

/-- Floor of a rational: one integer division of the numerator by the denominator, charged on
these two operands. -/
def cfloorQ (x : ℚ) : Counted ℤ := ⟨x.num / (x.den : ℤ), opCost (x.num : ℚ) (x.den : ℚ)⟩

lemma cfloorQ_val (x : ℚ) : (cfloorQ x).val = ⌊x⌋ := Rat.floor_def'.symm

/-- Fractional part: the floor (one integer division) and one subtraction. -/
def cfract (x : ℚ) : Counted ℚ := do
  let z ← cfloorQ x
  csub x z

lemma cfract_val (x : ℚ) : (cfract x).val = Int.fract x := by
  simp only [cfract, bind_val, csub_val, cfloorQ_val]; rfl

lemma fits_floor {x : ℚ} {b : ℕ} (hx : Fits x b) : Fits (⌊x⌋ : ℚ) (b + 1) := by
  have h1 := hx.abs_le
  have hz : |(⌊x⌋ : ℚ)| ≤ 2 ^ (b + 1) := by
    rw [abs_le] at h1 ⊢
    have e : (2 : ℚ) ^ (b + 1) = 2 * 2 ^ b := by rw [pow_succ]; ring
    have h2 : (1 : ℚ) ≤ 2 ^ b := one_le_pow₀ (by norm_num)
    have h3 := Int.lt_floor_add_one x
    have h4 := Int.floor_le x
    constructor <;> linarith
  have hn : ((⌊x⌋.natAbs : ℕ) : ℚ) ≤ ((2 ^ (b + 1) : ℕ) : ℚ) := by
    rw [Nat.cast_natAbs, Int.cast_abs]; push_cast; exact hz
  exact ⟨⌊x⌋, 1, one_ne_zero, by simp, by exact_mod_cast hn, by simp [Nat.one_le_two_pow]⟩

lemma cfract_cost {x : ℚ} {b G : ℕ} (hx : Fits x b) (hG : b + 1 ≤ G) :
    (cfract x).cost ≤ 2 * (4 * G + 5) ^ 2 := by
  have hr := hx.reduced
  have fn : Fits (x.num : ℚ) b :=
    ⟨x.num, 1, one_ne_zero, by simp, hr.1, by simp [Nat.one_le_two_pow]⟩
  have fd : Fits (x.den : ℚ) b := Fits.nat hr.2
  have c1 := opCost_le' fn fd (G := G) (by omega) (by omega)
  have c2 := opCost_le' hx (fits_floor hx) (G := G) (by omega) hG
  have e : (cfract x).cost = opCost (x.num : ℚ) (x.den : ℚ) + opCost x (⌊x⌋ : ℚ) := by
    simp only [cfract, bind_cost, csub_cost, cfloorQ_val]; rfl
  rw [e]; omega

lemma fits_fract {x : ℚ} {b : ℕ} (hx : Fits x b) : Fits (Int.fract x) b := by
  have hd : (Int.fract x).den ∣ x.den := by
    have := Rat.sub_den_dvd_lcm x (⌊x⌋ : ℚ)
    rw [Rat.den_intCast, Nat.lcm_one_right] at this
    exact this
  have ha : |Int.fract x| ≤ 2 ^ 0 := by
    rw [abs_of_nonneg (Int.fract_nonneg x), pow_zero]; exact (Int.fract_lt_one x).le
  exact fits_of_over hd x.den_pos hx.reduced.2 ha

def crationalAngle (p : ℕ) (x : ℚ) : Counted ℚ := do
  let mc ← cmachin p
  let a ← cmul 2 mc
  let fr ← cfract x
  cmul a fr

lemma crationalAngle_val (p : ℕ) (x : ℚ) : (crationalAngle p x).val = rationalAngle p x := by
  simp [crationalAngle, rationalAngle, cmachin_val, cfract_val]

abbrev angS (p b : ℕ) : ℕ := 1 + mcS p + b
abbrev angB (p b : ℕ) : ℕ := mcB p + 4 * (4 * angS p b + 5)^2

lemma crationalAngle_fits (p : ℕ) {x : ℚ} {b : ℕ} (hx : Fits x b) :
    Fits (crationalAngle p x).val (angS p b) := by
  simpa [crationalAngle, cfract_val] using (Fits.two.mul (cmachin_fits p)).mul (fits_fract hx)

lemma crationalAngle_cost (p : ℕ) {x : ℚ} {b : ℕ} (hx : Fits x b) :
    (crationalAngle p x).cost ≤ angB p b := by
  have c := cmachin_cost p
  have h1 := opCost_le' Fits.two (cmachin_fits p) (G := angS p b) (by unfold angS; omega)
    (by unfold angS; omega)
  have h2 := cfract_cost hx (G := angS p b) (by unfold angS; omega)
  have h3 := opCost_le' (Fits.two.mul (cmachin_fits p)) (fits_fract hx) (G := angS p b)
    (by unfold angS; omega) (by unfold angS; omega)
  simp only [crationalAngle, bind_cost, cmul_cost, cmul_val, cfract_val, angB]
  omega

/-- Instrumented `imagSeries`: six charged operations per term. -/
def cimagSeries (x : ℚ) : ℕ → Counted ((ℚ × ℚ) × (ℚ × ℚ))
  | 0 => pure ((0, 0), (1, 0))
  | n+1 => do
    let st ← cimagSeries x n
    let a ← cdiv x ((n : ℚ) + 1)
    let s1 ← cadd st.1.1 st.2.1
    let s2 ← cadd st.1.2 st.2.2
    let ng ← cneg st.2.2
    let t1 ← cmul ng a
    let t2 ← cmul st.2.1 a
    pure ((s1, s2), (t1, t2))

lemma cimagSeries_val (x : ℚ) (n : ℕ) : (cimagSeries x n).val = imagSeries x n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [cimagSeries, imagSeries, ih]

/-- Per-term size increment and the bound on all operands of the first `M` steps. -/
abbrev serC (X M : ℕ) : ℕ := X + M + 1
abbrev serS (X M : ℕ) : ℕ := M * (M * serC X M + 1)
abbrev serG (X M : ℕ) : ℕ := serS X M + M * serC X M + serC X M
abbrev serB (X M : ℕ) : ℕ := M * (6 * (4 * serG X M + 5)^2)

lemma cimagSeries_fits {x : ℚ} {X : ℕ} (hx : Fits x X) {M : ℕ} (n : ℕ) (hn : n ≤ M) :
    (Fits (cimagSeries x n).val.1.1 (n * (M * serC X M + 1)) ∧
      Fits (cimagSeries x n).val.1.2 (n * (M * serC X M + 1))) ∧
    (Fits (cimagSeries x n).val.2.1 (n * serC X M) ∧
      Fits (cimagSeries x n).val.2.2 (n * serC X M)) := by
  induction n with
  | zero => simp only [cimagSeries, pure_val, Nat.zero_mul]
            exact ⟨⟨Fits.zero, Fits.zero⟩, Fits.one, Fits.zero⟩
  | succ n ih =>
    obtain ⟨⟨s1, s2⟩, t1, t2⟩ := ih (by omega)
    have fa : Fits (x / ((n : ℚ) + 1)) (serC X M) := by
      have : ((n : ℚ) + 1) = ((n + 1 : ℕ) : ℚ) := by push_cast; rfl
      rw [this]; exact (hx.div (Fits.natLe hn)).mono (by unfold serC; omega)
    have ht : n * serC X M ≤ M * serC X M := Nat.mul_le_mul_right _ (by omega)
    simp only [cimagSeries, bind_val, pure_val, cadd_val, cmul_val, cneg_val, cdiv_val]
    refine ⟨⟨(s1.add t1).mono ?_, (s2.add t2).mono ?_⟩, (t2.neg.mul fa).mono ?_,
      (t1.mul fa).mono ?_⟩ <;> rw [Nat.succ_mul] <;> omega

lemma cimagSeries_cost {x : ℚ} {X : ℕ} (hx : Fits x X) {M : ℕ} (n : ℕ) (hn : n ≤ M) :
    (cimagSeries x n).cost ≤ n * (6 * (4 * serG X M + 5)^2) := by
  induction n with
  | zero => simp [cimagSeries]
  | succ n ih =>
    have h0 := ih (by omega)
    obtain ⟨⟨s1, s2⟩, t1, t2⟩ := cimagSeries_fits hx (M := M) n (by omega)
    have fa : Fits (x / ((n : ℚ) + 1)) (serC X M) := by
      have : ((n : ℚ) + 1) = ((n + 1 : ℕ) : ℚ) := by push_cast; rfl
      rw [this]; exact (hx.div (Fits.natLe hn)).mono (by unfold serC; omega)
    have fn : Fits ((n : ℚ) + 1) M := by
      have : ((n : ℚ) + 1) = ((n + 1 : ℕ) : ℚ) := by push_cast; rfl
      rw [this]; exact Fits.natLe hn
    have ht : n * serC X M ≤ M * serC X M := Nat.mul_le_mul_right _ (by omega)
    have hs : n * (M * serC X M + 1) ≤ serS X M := Nat.mul_le_mul_right _ (by omega)
    have g1 : X ≤ serG X M := by unfold serG serC; omega
    have g2 : M ≤ serG X M := by unfold serG serC; omega
    have g3 : n * (M * serC X M + 1) ≤ serG X M := by unfold serG; omega
    have g4 : n * serC X M ≤ serG X M := by unfold serG; omega
    have g5 : serC X M ≤ serG X M := by unfold serG; omega
    have e1 := opCost_le' hx fn g1 g2
    have e2 := opCost_le' s1 t1 g3 g4
    have e3 := opCost_le' s2 t2 g3 g4
    have e4 := (opCost_zero_le t2).trans (Nat.pow_le_pow_left
      (show 2 * (n * serC X M + 1) + 3 ≤ 4 * serG X M + 5 by omega) 2)
    have e5 := opCost_le' t2.neg fa g4 g5
    have e6 := opCost_le' t1 fa g4 g5
    simp only [cimagSeries, bind_cost, pure_cost, cadd_cost, cmul_cost, cneg_cost, cdiv_cost,
      cneg_val, cdiv_val]
    rw [Nat.succ_mul]; omega

/-- Instrumented `rationalTurn`. -/
def crationalTurn (p : ℕ) (x : ℚ) : Counted (ℚ × ℚ) := do
  let h ← cpow (1/2) p
  let δ ← cdiv h 4
  let ang ← crationalAngle p x
  let st ← cimagSeries ang (p+64)
  let dn ← cadd 1 δ
  let a ← cdiv st.1.1 dn
  let b ← cdiv st.1.2 dn
  pure (a, b)

lemma crationalTurn_val (p : ℕ) (x : ℚ) : (crationalTurn p x).val = rationalTurn p x := by
  simp [crationalTurn, rationalTurn, shrinkPhase, rawTurn, imagTaylor, cpow_val,
    crationalAngle_val, cimagSeries_val]

lemma fits_half : Fits (1/2 : ℚ) 1 := by simpa using Fits.one.div Fits.two

abbrev turnS (p b : ℕ) : ℕ := serS (angS p b) (p+64) + (p + 6)
abbrev turnB (p b : ℕ) : ℕ :=
  powB 1 p + angB p b + serB (angS p b) (p+64) + 4 * (4 * turnS p b + 5)^2

lemma crationalTurn_fits (p : ℕ) {x : ℚ} {b : ℕ} (hx : Fits x b) :
    Fits (crationalTurn p x).val.1 (turnS p b) ∧ Fits (crationalTurn p x).val.2 (turnS p b) := by
  obtain ⟨⟨s1, s2⟩, -⟩ := cimagSeries_fits (crationalAngle_fits p hx) (M := p+64) (p+64) le_rfl
  have fd : Fits (1 + (1/2 : ℚ)^p / 4) (p + 6) :=
    (Fits.one.add ((fits_half.pow p).div fits_lit4)).mono (by omega)
  simp only [crationalTurn, bind_val, pure_val, cdiv_val, cadd_val, cpow_val]
  exact ⟨(s1.div fd).mono (by unfold turnS serS; omega),
    (s2.div fd).mono (by unfold turnS serS; omega)⟩

lemma crationalTurn_cost (p : ℕ) {x : ℚ} {b : ℕ} (hx : Fits x b) :
    (crationalTurn p x).cost ≤ turnB p b := by
  obtain ⟨⟨s1, s2⟩, -⟩ := cimagSeries_fits (crationalAngle_fits p hx) (M := p+64) (p+64) le_rfl
  have fd : Fits (1 + (1/2 : ℚ)^p / 4) (p + 6) :=
    (Fits.one.add ((fits_half.pow p).div fits_lit4)).mono (by omega)
  have c1 := cpow_cost fits_half (k := p) (K := p) le_rfl
  have c2 := crationalAngle_cost p hx
  have c3 := cimagSeries_cost (crationalAngle_fits p hx) (M := p+64) (p+64) le_rfl
  have e1 := opCost_le' (fits_half.pow p) fits_lit4 (G := turnS p b)
    (by unfold turnS; omega) (by unfold turnS; omega)
  have e2 := opCost_le' Fits.one ((fits_half.pow p).div fits_lit4) (G := turnS p b)
    (by omega) (by unfold turnS; omega)
  have e3 := opCost_le' s1 fd (G := turnS p b) (by unfold turnS serS; omega)
    (by unfold turnS; omega)
  have e4 := opCost_le' s2 fd (G := turnS p b) (by unfold turnS serS; omega)
    (by unfold turnS; omega)
  simp only [crationalTurn, bind_cost, pure_cost, cdiv_cost, cadd_cost, cpow_val,
    cdiv_val, cadd_val, turnB, serB]
  omega

/-- Binary payload of the instrumented phase. -/
lemma crationalTurn_bits (p : ℕ) {x : ℚ} {b : ℕ} (hx : Fits x b) :
    scalarBits (crationalTurn p x).val.1 + scalarBits (crationalTurn p x).val.2 ≤
      4 * (turnS p b + 1) := by
  obtain ⟨h1, h2⟩ := crationalTurn_fits p hx
  have := h1.bits; have := h2.bits; omega

end ThresholdCounting
