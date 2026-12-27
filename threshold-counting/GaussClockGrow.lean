module

public import GaussClock

@[expose] public section

/-! "Growing Gaussian combinations" (the paragraph after the proof of Theorem 2): clearing the
grid scores by `m ^ d` keeps every width `O_d(log L + log 1/ε)`, so for integer scores with
coefficient sums polynomial in `L`, `k = O(log L / log log L)` comparisons and fixed `d` the
algorithm runs in time polynomial in `L + 1/ε`. -/
namespace ThresholdCounting
open Counted Finset ProductPanel

namespace Normal
variable {I K : Type} {J : K → Type} {d : ℕ} {ε : ℚ}
  [DecidableEq I] [Fintype I] [Fintype K] [DecidableEq K] [∀ k, Fintype (J k)]

/-- The exponent of the general form. -/
abbrev gaussE2 (β d : ℕ) : ℕ := (d + 1) * (3 * d + 37) * 64 * (β + 2) * (18620 * 2 ^ d + 1102)

lemma sum_three_le' {Y β : ℕ} (hY : 3 ≤ Y) {a b c : ℕ} (ha : a ≤ Y) (hb : b ≤ Y) (hc : c ≤ Y ^ β) :
    a + b + c ≤ Y ^ (β + 2) := by
  have h1 : 1 ≤ Y ^ β := Nat.one_le_pow _ _ (by omega)
  have h2 : Y ^ (β + 2) = Y ^ β * (Y * Y) := by rw [pow_add]; ring
  rw [h2]
  have h3 : 3 * Y ≤ Y * Y := Nat.mul_le_mul_right _ hY
  nlinarith

set_option exponentiation.threshold 4000 in
set_option maxHeartbeats 8000000 in
/-- **Theorem 2, bit time, general form.** For any `Ω` bounding `L + ⌈1/ε⌉` and any bound
`Ω ^ β` on the product `B` of the widths of the grid tables, the twin `cestimate` is charged at
most `Ω ^ gaussE2 β d`. -/
theorem gauss_bit_cost_gen [∀ k, DecidableEq (J k)] (io : Order I) (ko : Order K) (js : ∀ k, Order (J k)) (he : 0 < ε)
    (f : ∀ k, J k → Monomial I) (hd : ∀ k j, (f k j).degree ≤ d) (a : K → ℚ)
    (event : (K → Bool) → Bool) (Ω β : ℕ)
    (hΩ : gaussInputSize io ko js f a ε + ⌈1/ε⌉₊ ≤ Ω)
    (hB : PanelCost.size (widths ((theGrid (Fintype.card I) (Fintype.card K) d he).localTables
      f hd) a) ≤ Ω ^ β) :
    (cestimate io ko js he f hd a event).cost ≤ Ω ^ gaussE2 β d := by
  simp only [cestimate, bind_cost, cgrid_val]
  rw [ctabs_val]
  refine le_trans (Nat.add_le_add_left (Nat.add_le_add_left
    (Nat.add_le_add_left (freq_cost (Fintype.card K) _ event) _) _) _) ?_
  rw [cgrid_cost, Nat.add_assoc, Nat.add_assoc]
  obtain ⟨L, hL⟩ : ∃ L, L = gaussInputSize io ko js f a ε := ⟨_, rfl⟩
  obtain ⟨E, hE⟩ : ∃ E, E = ⌈1/ε⌉₊ := ⟨_, rfl⟩
  rw [← hL, ← hE] at hΩ
  have hL2 : 2 ≤ L := hL ▸ gis_two io ko js f a ε
  have hE1 : 1 ≤ E := by rw [hE]; exact Nat.ceil_pos.mpr (by positivity)
  obtain ⟨Λ, hΛ⟩ : ∃ Λ, Λ = Ω := ⟨_, rfl⟩
  rw [← hΛ] at hB hΩ ⊢
  have hΛ3 : 3 ≤ Λ := by omega
  have hΛ2 : 2 ≤ Λ := by omega
  have hv : Fintype.card I ≤ L := by rw [hL, ← io.length]; exact gis_io io ko js f a ε
  have hk : Fintype.card K ≤ L := by rw [hL, ← ko.length]; exact gis_ko io ko js f a ε
  have hkk : ko.items.length ≤ L := hL ▸ gis_ko io ko js f a ε
  have hsε : scalarBits ε ≤ L := hL ▸ gis_eps io ko js f a ε
  set v := Fintype.card I
  set k := Fintype.card K
  -- the radius
  have hA0 := radius_pos (tolerance_pos v k d he)
  set A := radius (Grid.tolerance v k d ε) with hAdef
  have hAb : A ≤ 256 * max 1 (v * k * d) * E := by
    have := radius_le_bound (v := v) (k := k) (d := d) he
    rw [hE, one_div]; exact this
  have hd1 : d + 1 ≤ Λ ^ d := succ_le_pow_self hΛ2 d
  have h256 : 256 ≤ Λ ^ 8 := (by decide : 256 ≤ 2 ^ 8).trans (Nat.pow_le_pow_left hΛ2 8)
  have hM : max 1 (v * k * d) ≤ Λ * Λ * Λ ^ d := by
    have h1 : v * k * d ≤ Λ * Λ * Λ ^ d := Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega))
      (by omega)
    have h2 : 1 ≤ Λ * Λ * Λ ^ d := Nat.one_le_iff_ne_zero.mpr (by positivity)
    omega
  have hAΛ : A ≤ Λ ^ (d + 11) := by
    calc A ≤ 256 * max 1 (v * k * d) * E := hAb
      _ ≤ Λ ^ 8 * (Λ * Λ * Λ ^ d) * Λ := Nat.mul_le_mul (Nat.mul_le_mul h256 hM) (by omega)
      _ = Λ ^ (d + 11) := by ring
  have hmΛ : mS A ≤ Λ ^ (3 * d + 37) := by
    calc mS A = 16 * A ^ 3 := rfl
      _ ≤ Λ ^ 4 * (Λ ^ (d + 11)) ^ 3 :=
          Nat.mul_le_mul ((by decide : 16 ≤ 2 ^ 4).trans (Nat.pow_le_pow_left hΛ2 4))
            (Nat.pow_le_pow_left hAΛ 3)
      _ = Λ ^ (3 * d + 37) := by rw [← pow_mul, ← pow_add]; congr 1; ring
  set Q := (d + 1) * (3 * d + 37) with hQ
  set X := Λ ^ Q with hX
  have hΛX : ∀ e, e ≤ Q → Λ ^ e ≤ X := fun e he => Nat.pow_le_pow_right (by omega) he
  have hX1 : Λ ≤ X := (pow_one Λ).symm.le.trans (hΛX 1 (by rw [hQ]; nlinarith))
  have hX2 : 2 ≤ X := by omega
  have hX3 : 3 ≤ X := by omega
  have hAX : A ≤ X := hAΛ.trans (hΛX _ (by rw [hQ]; nlinarith))
  have hdX : d ≤ X := (show d ≤ Λ ^ d by omega).trans (hΛX _ (by rw [hQ]; nlinarith))
  have hWX : mS A ^ d ≤ X := (Nat.pow_le_pow_left hmΛ d).trans
    ((pow_mul Λ (3 * d + 37) d).symm.le.trans (hΛX _ (by rw [hQ]; nlinarith)))
  obtain ⟨q1, q2, q3, q4⟩ := gauss_poly X L A d (mS A ^ d) v k (scalarBits ε) ko.items.length hX2
    (by omega) hAX hdX hWX (by omega) (by omega) (by omega) (by omega)
  -- the individual charges
  set g := theGrid v k d he with hg
  have c1 := ctol_cost v k d ε
  have c2 := cradius_cost (fits_tol v k d ε)
  have c3 := cweights_cost A hA0
  have c4 := ctabs_cost g io ko js f hd (S := midS A) (L := L) (fits_point hA0)
    (fun k j => by rw [hL]; have := gis_mono io ko js f a ε k j; omega)
    (fun k j => by rw [hL]; have := gis_mono io ko js f a ε k j; omega)
    (fun k => hL ▸ gis_js io ko js f a ε k)
  have hT := tables_bit_cost g.weights (fun _ => Roster.indices g.size_pos) io ko js
    (ε := ε/2) (by positivity) (g.localTables f hd) a
  have hO := outCount_le g.weights (fun _ => Roster.indices g.size_pos) io ko js
    (ε := ε/2) (by positivity) (g.localTables f hd) a
  have hL' := tis_grid_le hA0 io ko js f hd a ε
  rw [← hL] at hL'
  set L' := tableInputSize g.weights (fun _ => Roster.indices g.size_pos) io ko js
    (g.localTables f hd) a (ε / 2)
  set B := PanelCost.size (widths (g.localTables f hd) a)
  set E' := ⌈1 / (ε / 2)⌉₊
  have hE' : E' ≤ 2 * E := by
    rw [hE, Nat.ceil_le]
    have := Nat.le_ceil (1 / ε)
    push_cast
    calc 1 / (ε / 2) = 2 * (1 / ε) := by field_simp
      _ ≤ _ := by linarith
  set Y := X ^ 64 with hY
  have hXY : X ≤ Y := (pow_one X).symm.le.trans (Nat.pow_le_pow_right (by omega) (by omega))
  have hY3 : 3 ≤ Y := by omega
  have hL'Y : L' ≤ Y := hL'.trans q4
  have hE'Y : E' ≤ Y := by
    have : 2 * E ≤ X * X := Nat.mul_le_mul (by omega) (by omega)
    have h2 : X * X ≤ Y := by
      rw [hY, ← pow_two]; exact Nat.pow_le_pow_right (by omega) (by omega)
    omega
  have hBY : B ≤ Y ^ β := hB.trans (Nat.pow_le_pow_left (hX1.trans hXY) β)
  set R := Y ^ (β + 2) with hR
  have hbase : L' + E' + B ≤ R := sum_three_le' hY3 hL'Y hE'Y hBY
  have hYR : Y ≤ R := (pow_one Y).symm.le.trans (Nat.pow_le_pow_right (by omega) (by omega))
  have hR2 : 2 ≤ R := by omega
  have hct : (ctables g.weights (fun _ => Roster.indices g.size_pos) io ko js (ε := ε/2)
      (by positivity) (g.localTables f hd) a).cost ≤ R ^ (18620 * 2 ^ d) :=
    hT.2.trans (Nat.pow_le_pow_left hbase _)
  have hOR : outCount io ko (ε := ε/2) (by positivity) (g.localTables f hd) a ≤ R ^ 266 :=
    hO.trans (Nat.pow_le_pow_left hbase _)
  set O := outCount io ko (ε := ε/2) (by positivity) (g.localTables f hd) a
  have hkR : k ≤ R := by omega
  have hfreq := freq_poly R O k hR2 hOR hkR
  have h6 : O * ((k + 1) + opB O) + opB O ≤ R ^ 1100 := hfreq
  -- assemble
  have hXR : X ≤ R := hXY.trans hYR
  have f1 : X ^ 128 ≤ R ^ 128 := Nat.pow_le_pow_left hXR _
  have f2 : X ^ 64 ≤ X ^ 128 := Nat.pow_le_pow_right (by omega) (by omega)
  have hTt : 18620 * 2 ^ d + 1102 = 18620 * 2 ^ d + 1100 + 2 := by ring
  have g1 : R ^ 128 ≤ R ^ (18620 * 2 ^ d + 1100) := Nat.pow_le_pow_right (by omega) (by omega)
  have g2 : R ^ 1100 ≤ R ^ (18620 * 2 ^ d + 1100) := Nat.pow_le_pow_right (by omega) (by omega)
  have g3 : R ^ (18620 * 2 ^ d) ≤ R ^ (18620 * 2 ^ d + 1100) :=
    Nat.pow_le_pow_right (by omega) (by omega)
  have g4 : 5 * R ^ (18620 * 2 ^ d + 1100) ≤ R ^ (18620 * 2 ^ d + 1102) := by
    have h5 : 5 ≤ R ^ 2 := (by decide : 5 ≤ 3 ^ 2).trans (Nat.pow_le_pow_left (by omega) 2)
    rw [hTt, pow_add R (18620 * 2 ^ d + 1100) 2, mul_comm (R ^ (18620 * 2 ^ d + 1100))]
    exact Nat.mul_le_mul_right _ h5
  have hfin : R ^ (18620 * 2 ^ d + 1102) = Λ ^ gaussE2 β d := by
    rw [hR, hY, hX, ← pow_mul, ← pow_mul, ← pow_mul]
    congr 1
    simp only [gaussE2, hQ]; ring
  rw [← hfin]
  have hc5 : (cweights (cradius (ctol v k d ε).val).val).cost ≤ weightsB A := by
    rw [ctol_val, cradius_val]; exact c3
  have hc2 : (cradius (ctol v k d ε).val).cost ≤ opB (2 * tolG v k d ε + 2) +
      (8 * (2 * tolG v k d ε + 2) + 13) ^ 2 := by rw [ctol_val]; exact c2
  have hc4 : (ctabs g io ko js f hd).cost ≤
      ko.items.length * (2 * ko.items.length + L * (L + tableB' v (mS A ^ d) (mS A) (midS A) d L L + 2) + 2) := by
    rw [io.length] at c4; exact c4
  have q1' : 5 * opB (2 * tolG v k d ε) + (opB (2 * tolG v k d ε + 2) +
      (8 * (2 * tolG v k d ε + 2) + 13) ^ 2) ≤ X ^ 64 := q1
  have hR128 : X ^ 128 ≤ R ^ (18620 * 2 ^ d + 1100) := f1.trans g1
  have hfront : (ctol v k d ε).cost + (cradius (ctol v k d ε).val).cost ≤
      R ^ (18620 * 2 ^ d + 1100) := by omega
  have hw' : (cweights (cradius (ctol v k d ε).val).val).cost ≤ R ^ (18620 * 2 ^ d + 1100) := by
    omega
  have ht' : (ctabs g io ko js f hd).cost ≤ R ^ (18620 * 2 ^ d + 1100) := by omega
  have hct' : (ctables g.weights (fun _ => Roster.indices g.size_pos) io ko js (ε := ε/2)
      (by positivity) (g.localTables f hd) a).cost ≤ R ^ (18620 * 2 ^ d + 1100) := hct.trans g3
  have h6' : O * ((k + 1) + opB O) + opB O ≤ R ^ (18620 * 2 ^ d + 1100) := h6.trans g2
  rw [← Nat.add_assoc]
  refine le_trans (Nat.add_le_add hfront (Nat.add_le_add hw' (Nat.add_le_add ht'
    (Nat.add_le_add hct' h6')))) ?_
  omega

/-! ### Clearing the grid scores by `m ^ d` -/

/-- A monomial with its coefficient multiplied by `σ`. -/
def scaleMono (σ : ℚ) (mo : Monomial I) : Monomial I := ⟨σ * mo.coeff, mo.powers⟩

/-- All monomials and thresholds multiplied by `σ`. -/
def scaledF (σ : ℚ) (f : ∀ k, J k → Monomial I) : ∀ k, J k → Monomial I :=
  fun k j => scaleMono σ (f k j)

def scaledA (σ : ℚ) (a : K → ℚ) : K → ℚ := fun k => σ * a k

omit [DecidableEq I] [Fintype I] [Fintype K] [DecidableEq K] [(k : K) → Fintype (J k)] in
lemma scaledF_degree (σ : ℚ) {f : ∀ k, J k → Monomial I} (hd : ∀ k j, (f k j).degree ≤ d) :
    ∀ k j, (scaledF σ f k j).degree ≤ d := hd

omit [DecidableEq I] [Fintype I] [Fintype K] [DecidableEq K] in
lemma query_scaled {σ : ℚ} (hσ : 0 < σ) (f : ∀ k, J k → Monomial I) (a : K → ℚ)
    (event : (K → Bool) → Bool) (x : I → ℝ) :
    Independent.query (scaledF σ f) (scaledA σ a) event x = Independent.query f a event x := by
  unfold Independent.query
  congr 2
  congr 1
  funext k
  apply decide_eq_decide.mpr
  have hs : (0 : ℝ) < σ := by exact_mod_cast hσ
  have e : ∑ j, (scaledF σ f k j).realValue x = (σ : ℝ) * ∑ j, (f k j).realValue x := by
    rw [mul_sum]
    refine sum_congr rfl fun j _ => ?_
    simp only [scaledF, scaleMono, Monomial.realValue, Rat.cast_mul]; ring
  rw [e, scaledA, Rat.cast_mul]
  exact mul_le_mul_iff_of_pos_left hs

/-- The clearing factor `m ^ d`, `m` the number of cells. -/
def growScale (v k d : ℕ) (ε : ℚ) : ℕ := cells (radius (Grid.tolerance v k d ε)) ^ d

/-- The algorithm of the paragraph "Growing Gaussian combinations": the Gaussian algorithm run on
the scores cleared by `m ^ d`. -/
def estimateGrow (io : Order I) (ko : Order K) (js : ∀ k, Order (J k)) (he : 0 < ε)
    (f : ∀ k, J k → Monomial I) (hd : ∀ k j, (f k j).degree ≤ d) (a : K → ℚ)
    (event : (K → Bool) → Bool) : ℚ :=
  estimate io ko js he (scaledF (growScale (Fintype.card I) (Fintype.card K) d ε) f)
    (scaledF_degree _ hd) (scaledA (growScale (Fintype.card I) (Fintype.card K) d ε) a) event

lemma growScale_pos (v k d : ℕ) {ε : ℚ} (he : 0 < ε) : 0 < growScale v k d ε := by
  unfold growScale cells
  have := radius_pos (tolerance_pos v k d he)
  positivity

theorem estimateGrow_spec (io : Order I) (ko : Order K) (js : ∀ k, Order (J k)) (he : 0 < ε)
    (hr : ε ≤ 1) (f : ∀ k, J k → Monomial I) (hd : ∀ k j, (f k j).degree ≤ d) (a : K → ℚ)
    (event : (K → Bool) → Bool) :
    |(∫ x : I → ℝ, Independent.query f a event x ∂MeasureTheory.Measure.pi (fun _ => standard)) -
      (estimateGrow io ko js he f hd a event : ℝ)| ≤ 13 * (ε : ℝ) / 32 := by
  have h := estimate_spec io ko js he hr _ (scaledF_degree
    (growScale (Fintype.card I) (Fintype.card K) d ε : ℚ) hd)
    (scaledA (growScale (Fintype.card I) (Fintype.card K) d ε) a) event
  have hσ : (0 : ℚ) < growScale (Fintype.card I) (Fintype.card K) d ε := by
    exact_mod_cast growScale_pos _ _ d he
  simp only [query_scaled hσ] at h
  exact h


/-! ### Integrality of the cleared grid tables -/

/-- The numerator of a midpoint over the denominator `m = cells A`. -/
def midNum (A : ℕ) (j : Fin (cells A)) : ℤ := A * (2 * j.val + 1) - A * cells A

lemma midpoint_eq_num {A : ℕ} (hA : 0 < A) (j : Fin (cells A)) :
    midpoint A j = (midNum A j : ℚ) / cells A := by
  have hm : (cells A : ℚ) ≠ 0 := by unfold cells; positivity
  unfold midpoint midNum
  field_simp
  push_cast
  ring

lemma midNum_abs (A : ℕ) (j : Fin (cells A)) : |midNum A j| ≤ A * cells A := by
  have hj := j.isLt
  unfold midNum
  rw [abs_le]
  have hA : (0 : ℤ) ≤ A := by positivity
  have h1 : (2 * (j.val : ℤ) + 1) ≤ 2 * cells A - 1 := by omega
  constructor <;> nlinarith

omit [DecidableEq I] [Fintype I] in
lemma list_prod_div (l : List (I × ℕ)) (w : I → ℤ) {m : ℚ} (hm : m ≠ 0) :
    (l.map fun p => ((w p.1 : ℚ) / m) ^ p.2).prod * m ^ ((l.map Prod.snd).sum) =
      (((l.map fun p => w p.1 ^ p.2).prod : ℤ) : ℚ) := by
  induction l with
  | nil => simp
  | cons p l ih =>
    simp only [List.map_cons, List.prod_cons, List.sum_cons, pow_add, Int.cast_mul, Int.cast_pow,
      ← ih, div_pow]
    field_simp

omit [DecidableEq I] [Fintype I] in
lemma list_prod_abs (l : List (I × ℕ)) (w : I → ℤ) {M : ℕ} (hw : ∀ i, |w i| ≤ M) :
    |(l.map fun p => w p.1 ^ p.2).prod| ≤ (M : ℤ) ^ ((l.map Prod.snd).sum) := by
  induction l with
  | nil => simp
  | cons p l ih =>
    simp only [List.map_cons, List.prod_cons, List.sum_cons, pow_add, abs_mul, abs_pow]
    exact mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) (hw _) _) ih (abs_nonneg _) (by positivity)

omit [Fintype I] in
/-- Every entry of a grid table cleared by `m ^ d` is an integer bounded by the absolute
coefficient times `(A m) ^ d`. -/
lemma grid_entry_int {A : ℕ} (hA : 0 < A) (mo : Monomial I)
    (hd : (scaleMono ((cells A ^ d : ℕ) : ℚ) mo).degree ≤ d) (hc : mo.coeff.den = 1)
    (r : ((grid hA).monomial (scaleMono ((cells A ^ d : ℕ) : ℚ) mo) hd).scope → Fin (cells A)) :
    ∃ z : ℤ, ((grid hA).monomial (scaleMono ((cells A ^ d : ℕ) : ℚ) mo) hd).entry r = z ∧
      z.natAbs ≤ mo.coeff.num.natAbs * (A * cells A) ^ d := by
  have hm0 : 0 < cells A := by unfold cells; positivity
  have hm : (cells A : ℚ) ≠ 0 := by positivity
  let w : I → ℤ := fun i => if hi : i ∈ Grid.used mo.powers then midNum A (r ⟨i, hi⟩) else 0
  have hz : ∀ i, (if hi : i ∈ Grid.used mo.powers then (grid hA).point (r ⟨i, hi⟩) else 0) =
      (w i : ℚ) / cells A := by
    intro i
    by_cases hi : i ∈ Grid.used mo.powers
    · simp only [hi, dite_true, w]; exact midpoint_eq_num hA _
    · simp [hi, w]
  have hD : mo.degree ≤ d := hd
  set D := mo.degree with hDdef
  set N0 := (mo.powers.map fun p => w p.1 ^ p.2).prod with hN0
  have hp := list_prod_div mo.powers w hm
  refine ⟨mo.coeff.num * (cells A : ℤ) ^ (d - D) * N0, ?_, ?_⟩
  · change ((cells A ^ d : ℕ) : ℚ) * mo.coeff * (mo.powers.map fun p =>
      (if hi : p.1 ∈ Grid.used mo.powers then (grid hA).point (r ⟨p.1, hi⟩) else 0) ^ p.2).prod = _
    simp only [hz]
    have hc' : mo.coeff = (mo.coeff.num : ℚ) := by
      rw [← Rat.num_div_den mo.coeff, hc]; simp
    have hsplit : (cells A : ℚ) ^ d = (cells A : ℚ) ^ (d - D) * (cells A : ℚ) ^ D := by
      rw [← pow_add, Nat.sub_add_cancel hD]
    rw [show (mo.powers.map Prod.snd).sum = D from rfl] at hp
    push_cast
    rw [hsplit, ← hp]
    conv_lhs => rw [hc']
    ring
  · have hb := list_prod_abs mo.powers w (M := A * cells A) (fun i => by
      by_cases hi : i ∈ Grid.used mo.powers
      · simp only [hi, dite_true, w]; exact_mod_cast midNum_abs A _
      · simp only [hi, dite_false, w, abs_zero]; positivity)
    rw [show (mo.powers.map Prod.snd).sum = D from rfl, ← hN0] at hb
    have hb' : N0.natAbs ≤ (A * cells A) ^ D := by
      have := hb; rw [← Int.natCast_natAbs] at this; exact_mod_cast this
    rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast]
    have hmA : cells A ≤ A * cells A := Nat.le_mul_of_pos_left _ hA
    calc mo.coeff.num.natAbs * cells A ^ (d - D) * N0.natAbs
        ≤ mo.coeff.num.natAbs * (A * cells A) ^ (d - D) * (A * cells A) ^ D :=
          Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hmA _)) hb'
      _ = _ := by rw [mul_assoc, ← pow_add, Nat.sub_add_cancel hD]

omit [Fintype I] in
lemma fraction_int {A : I → Type} [∀ i, Fintype (A i)] (t : RationalTable A d) {M : ℕ}
    (h : ∀ r, ∃ z : ℤ, t.entry r = z ∧ z.natAbs ≤ M) : t.fraction.den = 1 ∧ t.fraction.cap ≤ M := by
  have hden : ∀ r, (t.entry r).den = 1 := fun r => by
    obtain ⟨z, hz, -⟩ := h r; rw [hz]; exact Rat.den_intCast z
  have ht : t.den = 1 := prod_eq_one fun r _ => hden r
  refine ⟨ht, Finset.sup_le fun r _ => ?_⟩
  obtain ⟨z, hz, hb⟩ := h r
  change (t.scaled r).natAbs ≤ M
  rw [RationalTable.scaled, ht, hden r, hz, Rat.num_intCast]
  simpa using hb

omit [Fintype I] [Fintype K] [DecidableEq K] in
/-- With integer coefficients and thresholds, the score bound of the cleared grid tables is at
most `(A m) ^ d` times the absolute coefficient sum, constant included. -/
lemma grow_scoreBound {A : ℕ} (hA : 0 < A) (f : ∀ k, J k → Monomial I)
    (hd : ∀ k j, (scaledF ((cells A ^ d : ℕ) : ℚ) f k j).degree ≤ d) (a : K → ℚ)
    (hint : ∀ k j, (f k j).coeff.den = 1) (hai : ∀ k, (a k).den = 1) (i : K) :
    scoreBound (frac ((grid hA).localTables (scaledF ((cells A ^ d : ℕ) : ℚ) f) hd)
      (scaledA ((cells A ^ d : ℕ) : ℚ) a)) i ≤
      (A * cells A) ^ d * ((a i).num.natAbs + ∑ j, (f i j).coeff.num.natAbs) := by
  have hT : ∀ j, ((grid hA).monomial (scaledF ((cells A ^ d : ℕ) : ℚ) f i j) (hd i j)).fraction.den = 1 ∧
      ((grid hA).monomial (scaledF ((cells A ^ d : ℕ) : ℚ) f i j) (hd i j)).fraction.cap ≤
        (f i j).coeff.num.natAbs * (A * cells A) ^ d := fun j =>
    fraction_int _ (grid_entry_int hA (f i j) (hd i j) (hint i j))
  have ha : scaledA ((cells A ^ d : ℕ) : ℚ) a i = (((cells A ^ d : ℕ) : ℤ) * (a i).num : ℤ) := by
    unfold scaledA
    have : a i = ((a i).num : ℚ) := by rw [← Rat.num_div_den (a i), hai]; simp
    conv_lhs => rw [this]
    push_cast; ring
  have hcd : commonDen (frac ((grid hA).localTables (scaledF ((cells A ^ d : ℕ) : ℚ) f) hd)
      (scaledA ((cells A ^ d : ℕ) : ℚ) a)) i = 1 := by
    unfold commonDen
    rw [Fintype.prod_option]
    simp only [frac, withThreshold, ha, Rat.den_intCast, one_mul]
    exact prod_eq_one fun j _ => (hT j).1
  unfold scoreBound
  rw [hcd, Fintype.sum_option]
  simp only [frac, withThreshold, ha, Rat.den_intCast, Rat.num_intCast, Nat.div_one]
  rw [mul_add, mul_sum]
  have hm : cells A ^ d ≤ (A * cells A) ^ d := Nat.pow_le_pow_left (Nat.le_mul_of_pos_left _ hA) d
  refine Nat.add_le_add ?_ (sum_le_sum fun j _ => ?_)
  · rw [Int.natAbs_mul, Int.natAbs_natCast, mul_one]
    exact Nat.mul_le_mul_right _ hm
  · change ((grid hA).monomial (scaledF ((cells A ^ d : ℕ) : ℚ) f i j) (hd i j)).fraction.cap *
      (1 / ((grid hA).monomial (scaledF ((cells A ^ d : ℕ) : ℚ) f i j) (hd i j)).fraction.den) ≤ _
    rw [(hT j).1, Nat.div_one, mul_one, mul_comm]
    exact (hT j).2


/-! ### The growth inequality -/

/-- The integer form of `y ^ k ≤ (k / e) ^ k e ^ y`: `y ^ k ≤ k ^ k 2 ^ y`. -/
lemma pow_le_kpow_two_pow (y k : ℕ) : y ^ k ≤ k ^ k * 2 ^ y := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp [Nat.one_le_two_pow]
  set q := y / k
  have h1 : y < k * (q + 1) := by
    have := Nat.lt_mul_div_succ y hk; simpa [q] using this
  have h2 : q + 1 ≤ 2 ^ q := Nat.lt_two_pow_self
  have h3 : q * k ≤ y := Nat.div_mul_le_self y k
  calc y ^ k ≤ (k * 2 ^ q) ^ k := Nat.pow_le_pow_left (h1.le.trans (Nat.mul_le_mul_left _ h2)) k
    _ = k ^ k * 2 ^ (q * k) := by rw [mul_pow, ← pow_mul]
    _ ≤ k ^ k * 2 ^ y := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) h3)

lemma add_pow_le_two (x y k : ℕ) : (x + y) ^ k ≤ 2 ^ k * (x ^ k + y ^ k) := by
  calc (x + y) ^ k ≤ (2 * max x y) ^ k := Nat.pow_le_pow_left (by omega) k
    _ = 2 ^ k * (max x y) ^ k := mul_pow _ _ _
    _ ≤ 2 ^ k * (x ^ k + y ^ k) := by
        refine Nat.mul_le_mul_left _ ?_
        rcases le_total x y with h | h
        · rw [max_eq_right h]; omega
        · rw [max_eq_left h]; omega

lemma pow_le_two_pow_log (x k : ℕ) : x ^ k ≤ 2 ^ ((Nat.log 2 x + 1) * k) := by
  rw [pow_mul]
  exact Nat.pow_le_pow_left (Nat.lt_pow_succ_log_self (by decide) x).le k

lemma add_le_mul' {x y : ℕ} (hx : 2 ≤ x) (hy : 2 ≤ y) : x + y ≤ x * y := by nlinarith

/-- The exponent of the growth bound. -/
abbrev growG (N c' : ℕ) : ℕ := (c' + 3) * (Nat.log 2 (N + 2) + Nat.log 2 (c' + 3) + 4) + c' + 3

/-- **The growth inequality.** For `k * log log L ≤ c' log L` (`k = O(log L / log log L)`),
`((N + 2) (log (L + E) + 1)) ^ k` is polynomial in `L + E`; this is the paper's
`(a + x) ^ k ≤ 2 ^ k (a ^ k + (k / e) ^ k e ^ x)` with `a = log L`, `x = ln E`. -/
lemma growth (L E k N c' : ℕ) (hL : 2 ≤ L) (hE : 1 ≤ E) (hkL : k ≤ L)
    (hk : k * Nat.log 2 (Nat.log 2 L) ≤ c' * Nat.log 2 L) :
    ((N + 2) * (Nat.log 2 (L + E) + 1)) ^ k ≤ (L + E) ^ growG N c' := by
  set l := Nat.log 2 L with hl
  set μ := Nat.log 2 l with hμ
  set lE := Nat.log 2 E with hlE
  have hl1 : 1 ≤ l := Nat.le_log_of_pow_le (by decide) (by simpa using hL)
  have h2l : 2 ^ l ≤ L := Nat.pow_log_le_self 2 (by omega)
  have h2lE : 2 ^ lE ≤ E := Nat.pow_log_le_self 2 (by omega)
  have hLe : ∀ e, 2 ^ (l * e) ≤ L ^ e := fun e => by
    rw [pow_mul]; exact Nat.pow_le_pow_left h2l e
  -- `k ≤ (c' + 3) l`
  have hk3 : k ≤ (c' + 3) * l := by
    rcases Nat.eq_zero_or_pos μ with h0 | hpos
    · have : l < 2 := by
        have := Nat.lt_pow_succ_log_self (b := 2) (by decide) l
        rw [← hμ, h0] at this; simpa using this
      have hl' : l = 1 := by omega
      have : L < 4 := by
        have := Nat.lt_pow_succ_log_self (b := 2) (by decide) L
        rw [← hl, hl'] at this; simpa using this
      rw [hl']; omega
    · have : k ≤ k * μ := Nat.le_mul_of_pos_right _ hpos
      nlinarith
  have hkμ : 2 ^ (μ * k) ≤ L ^ c' := by
    calc 2 ^ (μ * k) ≤ 2 ^ (l * c') := Nat.pow_le_pow_right (by decide) (by nlinarith)
      _ ≤ L ^ c' := hLe c'
  have hk2 : ∀ e, 2 ^ (e * k) ≤ L ^ ((c' + 3) * e) := fun e => by
    calc 2 ^ (e * k) ≤ 2 ^ (l * ((c' + 3) * e)) := Nat.pow_le_pow_right (by decide) (by nlinarith)
      _ ≤ _ := hLe _
  -- the logarithm of `L + E`
  have hℓ : Nat.log 2 (L + E) + 1 ≤ (l + 1) + (lE + 1) := by
    have a1 := Nat.lt_pow_succ_log_self (b := 2) (by decide) L
    have a2 := Nat.lt_pow_succ_log_self (b := 2) (by decide) E
    rw [← hl] at a1; rw [← hlE] at a2
    have : L + E < 2 ^ (l + 1 + (lE + 1)) := by
      have c1 : 2 ≤ 2 ^ (l + 1) := Nat.le_self_pow (by omega) 2 |>.trans' (by norm_num)
      have c2 : 2 ≤ 2 ^ (lE + 1) := Nat.le_self_pow (by omega) 2 |>.trans' (by norm_num)
      have : 2 ^ (l + 1) + 2 ^ (lE + 1) ≤ 2 ^ (l + 1) * 2 ^ (lE + 1) := add_le_mul' c1 c2
      rw [pow_add]; omega
    have := Nat.log_lt_of_lt_pow (b := 2) (by omega) this
    omega
  -- the pieces
  have p1 : (N + 2) ^ k ≤ L ^ ((c' + 3) * (Nat.log 2 (N + 2) + 1)) :=
    (pow_le_two_pow_log _ k).trans (hk2 _)
  have p2 : (l + 1) ^ k ≤ L ^ c' * L ^ (c' + 3) := by
    calc (l + 1) ^ k ≤ 2 ^ ((μ + 1) * k) := by
          rw [pow_mul]; exact Nat.pow_le_pow_left (Nat.lt_pow_succ_log_self (by decide) l) k
      _ = 2 ^ (μ * k) * 2 ^ (1 * k) := by rw [← pow_add]; ring_nf
      _ ≤ L ^ c' * L ^ ((c' + 3) * 1) := Nat.mul_le_mul hkμ (hk2 1)
      _ = _ := by ring_nf
  have hklog : Nat.log 2 k + 1 ≤ μ + Nat.log 2 (c' + 3) + 2 := by
    rcases Nat.eq_zero_or_pos k with h0 | hpos
    · simp [h0]
    have : k < 2 ^ (μ + Nat.log 2 (c' + 3) + 2) := by
      have a1 := Nat.lt_pow_succ_log_self (b := 2) (by decide) l
      have a2 := Nat.lt_pow_succ_log_self (b := 2) (by decide) (c' + 3)
      rw [← hμ] at a1
      calc k ≤ (c' + 3) * l := hk3
        _ < 2 ^ (Nat.log 2 (c' + 3) + 1) * 2 ^ (μ + 1) := Nat.mul_lt_mul'' a2 a1
        _ = _ := by rw [← pow_add]; ring_nf
    have := Nat.log_lt_of_lt_pow (b := 2) (by omega) this
    omega
  have p3 : k ^ k ≤ L ^ c' * L ^ ((c' + 3) * (Nat.log 2 (c' + 3) + 2)) := by
    calc k ^ k ≤ 2 ^ ((Nat.log 2 k + 1) * k) := pow_le_two_pow_log k k
      _ ≤ 2 ^ ((μ + (Nat.log 2 (c' + 3) + 2)) * k) :=
          Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ (by omega))
      _ = 2 ^ (μ * k) * 2 ^ ((Nat.log 2 (c' + 3) + 2) * k) := by rw [← pow_add]; ring_nf
      _ ≤ _ := Nat.mul_le_mul hkμ (hk2 _)
  have p4 : (lE + 1) ^ k ≤ k ^ k * (2 * E) := by
    refine (pow_le_kpow_two_pow _ k).trans (Nat.mul_le_mul_left _ ?_)
    rw [pow_succ]; omega
  -- assemble
  set a := Nat.log 2 (N + 2)
  set c := Nat.log 2 (c' + 3)
  set Λ := L + E
  have hLΛ : L ≤ Λ := by omega
  have hΛ : ∀ e, L ^ e ≤ Λ ^ e := fun e => Nat.pow_le_pow_left hLΛ e
  have hΛ1 : 1 ≤ Λ := by omega
  have q0 : ((N + 2) * (Nat.log 2 (L + E) + 1)) ^ k ≤ (N + 2) ^ k * (2 ^ k *
      ((l + 1) ^ k + (lE + 1) ^ k)) := by
    rw [mul_pow]
    exact Nat.mul_le_mul_left _ ((Nat.pow_le_pow_left hℓ k).trans (add_pow_le_two _ _ _))
  have q2k : 2 ^ k ≤ L ^ (c' + 3) := by simpa using hk2 1
  have hmono : ∀ e e', e ≤ e' → Λ ^ e ≤ Λ ^ e' := fun e e' h => Nat.pow_le_pow_right hΛ1 h
  have r1 : (l + 1) ^ k ≤ Λ ^ (c' + (c' + 3) * (c + 2)) * Λ ^ 2 := by
    calc (l + 1) ^ k ≤ L ^ c' * L ^ (c' + 3) := p2
      _ ≤ Λ ^ c' * Λ ^ (c' + 3) := Nat.mul_le_mul (hΛ _) (hΛ _)
      _ = Λ ^ (c' + (c' + 3)) := by rw [← pow_add]
      _ ≤ Λ ^ (c' + (c' + 3) * (c + 2)) := hmono _ _ (by nlinarith)
      _ ≤ _ := Nat.le_mul_of_pos_right _ (by positivity)
  have r2 : (lE + 1) ^ k ≤ Λ ^ (c' + (c' + 3) * (c + 2)) * (2 * E) := by
    calc (lE + 1) ^ k ≤ k ^ k * (2 * E) := p4
      _ ≤ (L ^ c' * L ^ ((c' + 3) * (c + 2))) * (2 * E) := Nat.mul_le_mul_right _ p3
      _ ≤ (Λ ^ c' * Λ ^ ((c' + 3) * (c + 2))) * (2 * E) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul (hΛ _) (hΛ _))
      _ = _ := by rw [← pow_add]
  have hE2 : Λ ^ 2 + 2 * E ≤ Λ ^ 3 := by
    have h3 : 3 ≤ Λ := by omega
    have h4 : Λ ^ 3 = Λ * Λ ^ 2 := by ring
    have h7 : E ≤ Λ := by omega
    have h5 : E ≤ Λ ^ 2 := h7.trans (Nat.le_self_pow (by norm_num) Λ)
    have h6 : 3 * Λ ^ 2 ≤ Λ * Λ ^ 2 := Nat.mul_le_mul_right _ h3
    omega
  calc ((N + 2) * (Nat.log 2 (L + E) + 1)) ^ k
      ≤ (N + 2) ^ k * (2 ^ k * ((l + 1) ^ k + (lE + 1) ^ k)) := q0
    _ ≤ Λ ^ ((c' + 3) * (a + 1)) * (Λ ^ (c' + 3) *
          (Λ ^ (c' + (c' + 3) * (c + 2)) * (Λ ^ 2 + 2 * E))) := by
        refine Nat.mul_le_mul (p1.trans (hΛ _)) (Nat.mul_le_mul (q2k.trans (hΛ _)) ?_)
        rw [mul_add]; exact Nat.add_le_add r1 r2
    _ ≤ Λ ^ ((c' + 3) * (a + 1)) * (Λ ^ (c' + 3) * (Λ ^ (c' + (c' + 3) * (c + 2)) * Λ ^ 3)) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hE2))
    _ = Λ ^ ((c' + 3) * (a + 1) + ((c' + 3) + ((c' + (c' + 3) * (c + 2)) + 3))) := by
        simp only [pow_add]
    _ = Λ ^ growG N c' := by congr 1; simp only [growG]; ring

/-! ### The instrumented algorithm with clearing by `m ^ d` -/

/-- Computes the clearing factor `m ^ d`, `m = 16 A ^ 3`. -/
def cgrowScale (v k d : ℕ) (ε : ℚ) : Counted ℚ := do
  let t ← ctol v k d ε
  let A ← cradius t
  let A3 ← cpowQ (A : ℚ) 3
  let m ← cmul 16 A3
  cpowQ m d

lemma cgrowScale_val (v k d : ℕ) (ε : ℚ) :
    (cgrowScale v k d ε).val = ((growScale v k d ε : ℕ) : ℚ) := by
  simp only [cgrowScale, bind_val, cmul_val, cpowQ_val, ctol_val, cradius_val, growScale, cells]
  push_cast; ring

/-- Pass the stored coefficients and thresholds into the estimator. The proof of
agreement with the cleared scores is used only to transport the degree bound. -/
def estimateStored [∀ k, DecidableEq (J k)] (io : Order I) (ko : Order K)
    (js : ∀ k, Order (J k)) (he : 0 < ε) (f : ∀ k, J k → Monomial I)
    (hd : ∀ k j, (f k j).degree ≤ d) (a : K → ℚ) (event : (K → Bool) → Bool)
    (out : (∀ k, J k → Monomial I) × (K → ℚ)) (eq : out = (f, a)) : Counted ℚ :=
  cestimate (d := d) io ko js he out.1 (by rw [eq]; exact hd) out.2 event

lemma estimateStored_eq [∀ k, DecidableEq (J k)] (io : Order I) (ko : Order K)
    (js : ∀ k, Order (J k)) (he : 0 < ε) (f : ∀ k, J k → Monomial I)
    (hd : ∀ k j, (f k j).degree ≤ d) (a : K → ℚ) (event : (K → Bool) → Bool)
    (out : (∀ k, J k → Monomial I) × (K → ℚ)) (eq : out = (f, a)) :
    estimateStored io ko js he f hd a event out eq = cestimate io ko js he f hd a event := by
  subst out
  rfl

/-- The instrumented twin of `estimateGrow`: compute `σ = m ^ d`, multiply every coefficient
and every threshold by `σ` (each product charged on its operands; the products are exactly the
coefficients of `scaledF σ f` and `scaledA σ a`), then run `cestimate` on the cleared scores. -/
def cestimateGrow [∀ k, DecidableEq (J k)] (io : Order I) (ko : Order K) (js : ∀ k, Order (J k)) (he : 0 < ε)
    (f : ∀ k, J k → Monomial I) (hd : ∀ k j, (f k j).degree ≤ d) (a : K → ℚ)
    (event : (K → Bool) → Bool) : Counted ℚ := do
  let σ ← cgrowScale (Fintype.card I) (Fintype.card K) d ε
  let out := Clear.supplied ko js f a (fun _ => σ)
  tick out.cost
  estimateStored io ko js he (scaledF σ f) (scaledF_degree σ hd) (scaledA σ a) event
    out.val (Clear.supplied_val ko js f a (fun _ => σ))

lemma cestimateGrow_val [∀ k, DecidableEq (J k)] (io : Order I) (ko : Order K) (js : ∀ k, Order (J k)) (he : 0 < ε)
    (f : ∀ k, J k → Monomial I) (hd : ∀ k j, (f k j).degree ≤ d) (a : K → ℚ)
    (event : (K → Bool) → Bool) :
    (cestimateGrow io ko js he f hd a event).val = estimateGrow io ko js he f hd a event := by
  simp only [cestimateGrow, bind_val, cgrowScale_val, estimateStored_eq]
  exact cestimate_val io ko js he _ _ _ event

/-! ### Cost bounds -/

lemma cgrowScale_cost (v k d : ℕ) (ε : ℚ) :
    (cgrowScale v k d ε).cost ≤ 5 * opB (2 * tolG v k d ε) +
      (opB (2 * tolG v k d ε + 2) + (8 * (2 * tolG v k d ε + 2) + 13) ^ 2) +
      (3 * opB (radius (Grid.tolerance v k d ε) * 3) +
        (opB (radius (Grid.tolerance v k d ε) * 3 + 4) +
          d * opB (mS (radius (Grid.tolerance v k d ε)) * d))) := by
  set A := radius (Grid.tolerance v k d ε) with hA
  have c1 := ctol_cost v k d ε
  have c2 := cradius_cost (fits_tol v k d ε)
  have fA : Fits (A : ℚ) A := Fits.nat (le_two_pow_self A)
  have c3 := cpowQ_cost fA 3 (N := 3) le_rfl
  have c4 : opCost 16 ((A : ℚ) ^ 3) ≤ opB (A * 3 + 4) :=
    opCost_le' fits_lit16 (fA.pow 3) (by omega) (by omega)
  have fm : Fits (16 * (A : ℚ) ^ 3) (mS A) := by
    have := Fits.nat (k := mS A) (n := mS A) (le_two_pow_self _)
    simpa [mS] using this
  have c5 := cpowQ_cost fm d (N := d) le_rfl
  simp only [cgrowScale, bind_cost, cmul_cost, cmul_val, cpowQ_val, ctol_val, cradius_val, ← hA]
  omega

omit [Fintype K] [Fintype I] [DecidableEq I] [∀ k, Fintype (J k)] in
lemma cscale_cost [∀ k, DecidableEq (J k)] (io : Order I) (ko : Order K)
    (js : ∀ k, Order (J k)) (f : ∀ k, J k → Monomial I) (a : K → ℚ) (ε : ℚ)
    {σ : ℚ} {s : ℕ} (hσ : Fits σ s) :
    (Clear.supplied ko js f a (fun _ => σ)).cost ≤
      ((2 * s + 3) * gaussInputSize io ko js f a ε) ^ 20 := by
  refine (Clear.supplied_cost io ko js f a ε (fun _ => σ)).trans (Nat.pow_le_pow_left ?_ 20)
  have hsum (l : List K) : (l.map fun _ => scalarBits σ).sum = scalarBits σ * l.length := by
    induction l with
    | nil => simp
    | cons _ _ ih => simp only [List.map_cons, List.sum_cons, ih, List.length_cons, Nat.mul_succ, Nat.add_comm]
  unfold Clear.inputSize
  rw [hsum]
  change gaussInputSize io ko js f a ε + _ ≤ _
  have h := Nat.mul_le_mul hσ.bits (gis_ko io ko js f a ε)
  rw [show 2 * s + 3 = 1 + 2 * (s + 1) by omega, Nat.add_mul, one_mul]
  exact Nat.add_le_add_left h _

lemma bits_scaled {σ : ℚ} {s : ℕ} (hσ : Fits σ s) (x : ℚ) :
    1 + scalarBits (σ * x) ≤ (2 * s + 3) * (1 + scalarBits x) := by
  have := (hσ.mul (Fits.of_bits x)).bits
  nlinarith

omit [DecidableEq I] [Fintype I] [Fintype K] [DecidableEq K] [(k : K) → Fintype (J k)] in
lemma gis_scaled (io : Order I) (ko : Order K) (js : ∀ k, Order (J k)) (f : ∀ k, J k → Monomial I)
    (a : K → ℚ) (ε : ℚ) {σ : ℚ} {s : ℕ} (hσ : Fits σ s) :
    gaussInputSize io ko js (scaledF σ f) (scaledA σ a) ε ≤
      (2 * s + 3) * gaussInputSize io ko js f a ε := by
  set M := 2 * s + 3
  have inner : ∀ k, ((js k).items.map fun j => 1 + scalarBits (scaledF σ f k j).coeff +
      (scaledF σ f k j).powers.length).sum ≤
      M * ((js k).items.map fun j => 1 + scalarBits (f k j).coeff + (f k j).powers.length).sum := by
    intro k
    rw [← List.sum_map_mul_left]
    refine List.sum_le_sum fun j _ => ?_
    have hb : 1 + scalarBits (σ * (f k j).coeff) ≤ M * (1 + scalarBits (f k j).coeff) :=
      bits_scaled hσ _
    have hM : (f k j).powers.length ≤ M * (f k j).powers.length := Nat.le_mul_of_pos_left _ (by omega)
    change 1 + scalarBits (σ * (f k j).coeff) + (f k j).powers.length ≤ _
    rw [Nat.mul_add, Nat.mul_add] at *
    omega
  have outer : (ko.items.map fun k => 1 + scalarBits (scaledA σ a k) +
      ((js k).items.map fun j => 1 + scalarBits (scaledF σ f k j).coeff +
        (scaledF σ f k j).powers.length).sum).sum ≤
      M * (ko.items.map fun k => 1 + scalarBits (a k) +
        ((js k).items.map fun j => 1 + scalarBits (f k j).coeff + (f k j).powers.length).sum).sum := by
    rw [← List.sum_map_mul_left]
    refine List.sum_le_sum fun k _ => ?_
    have hb : 1 + scalarBits (σ * a k) ≤ M * (1 + scalarBits (a k)) := bits_scaled hσ _
    have := inner k
    change 1 + scalarBits (σ * a k) + _ ≤ _
    rw [Nat.mul_add, Nat.mul_add] at *
    omega
  unfold gaussInputSize
  have h1 : 0 < M := by omega
  have a1 := Nat.le_mul_of_pos_left io.items.length h1
  have a2 := Nat.le_mul_of_pos_left ko.items.length h1
  have a3 := Nat.le_mul_of_pos_left (scalarBits ε) h1
  simp only [Nat.mul_add]
  omega

/-! ### Assembling the polynomial bound -/

lemma grid_param_bounds {v k : ℕ} (he : 0 < ε) {L E : ℕ} (hv : v ≤ L) (hk : k ≤ L)
    (hE : ⌈1/ε⌉₊ ≤ E) (h3 : 3 ≤ L + E) :
    radius (Grid.tolerance v k d ε) ≤ (L + E) ^ (d + 11) ∧
      mS (radius (Grid.tolerance v k d ε)) ≤ (L + E) ^ (3 * d + 37) := by
  obtain ⟨Λ, hΛ⟩ : ∃ Λ, Λ = L + E := ⟨_, rfl⟩
  rw [← hΛ]
  have hΛ2 : 2 ≤ Λ := by omega
  set A := radius (Grid.tolerance v k d ε) with hAdef
  have hAb : A ≤ 256 * max 1 (v * k * d) * E := by
    have := radius_le_bound (v := v) (k := k) (d := d) he
    rw [← one_div] at this
    exact this.trans (Nat.mul_le_mul_left _ hE)
  have hd1 : d + 1 ≤ Λ ^ d := succ_le_pow_self hΛ2 d
  have h256 : 256 ≤ Λ ^ 8 := (by decide : 256 ≤ 2 ^ 8).trans (Nat.pow_le_pow_left hΛ2 8)
  have hM : max 1 (v * k * d) ≤ Λ * Λ * Λ ^ d := by
    have h1 : v * k * d ≤ Λ * Λ * Λ ^ d := Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega))
      (by omega)
    have h2 : 1 ≤ Λ * Λ * Λ ^ d := Nat.one_le_iff_ne_zero.mpr (by positivity)
    omega
  have hAΛ : A ≤ Λ ^ (d + 11) := by
    calc A ≤ 256 * max 1 (v * k * d) * E := hAb
      _ ≤ Λ ^ 8 * (Λ * Λ * Λ ^ d) * Λ := Nat.mul_le_mul (Nat.mul_le_mul h256 hM) (by omega)
      _ = Λ ^ (d + 11) := by ring
  refine ⟨hAΛ, ?_⟩
  calc mS A = 16 * A ^ 3 := rfl
    _ ≤ Λ ^ 4 * (Λ ^ (d + 11)) ^ 3 :=
        Nat.mul_le_mul ((by decide : 16 ≤ 2 ^ 4).trans (Nat.pow_le_pow_left hΛ2 4))
          (Nat.pow_le_pow_left hAΛ 3)
    _ = Λ ^ (3 * d + 37) := by rw [← pow_mul, ← pow_add]; congr 1; ring

set_option synthInstance.maxSize 100000 in
set_option synthInstance.maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
lemma grow_poly (X L A m d sε v k E : ℕ) (hX : 2 ≤ X) (hL : L ≤ X) (hA : A ≤ X) (hm : m ≤ X)
    (hd : d ≤ X) (hsε : sε ≤ X) (hv : v ≤ X) (hk : k ≤ X) (hE : E ≤ X) :
    5 * opB (2 * (sε + v * k * d + v * k + v + k + d + 8)) +
      (opB (2 * (sε + v * k * d + v * k + v + k + d + 8) + 2) +
        (8 * (2 * (sε + v * k * d + v * k + v + k + d + 8) + 2) + 13) ^ 2) +
      (3 * opB (A * 3) + (opB (A * 3 + 4) + d * opB (m * d))) ≤ X ^ 64 ∧
    (2 * (m * d) + 3) * L + E ≤ X ^ 6 := by
  have : Fact (2 ≤ X) := ⟨hX⟩
  have : Fact (1 ≤ 1) := ⟨le_rfl⟩
  have : Pw X 1 L 1 0 := ⟨by simpa using hL⟩
  have : Pw X 1 A 1 0 := ⟨by simpa using hA⟩
  have : Pw X 1 m 1 0 := ⟨by simpa using hm⟩
  have : Pw X 1 d 1 0 := ⟨by simpa using hd⟩
  have : Pw X 1 sε 1 0 := ⟨by simpa using hsε⟩
  have : Pw X 1 v 1 0 := ⟨by simpa using hv⟩
  have : Pw X 1 k 1 0 := ⟨by simpa using hk⟩
  have : Pw X 1 E 1 0 := ⟨by simpa using hE⟩
  exact ⟨Pw.bound1 X _ hX (by decide), Pw.bound1 X _ hX (by decide)⟩

/-- The exponent of the growing-combinations bound. -/
abbrev growE (c c' d : ℕ) : ℕ :=
  (d + 1) * (3 * d + 37) * (6 * gaussE2 (growG ((4 * d + 48) * d + c) c') d + 1)

set_option exponentiation.threshold 4000 in
set_option maxHeartbeats 8000000 in
/-- **Growing Gaussian combinations.** Suppose every coefficient and threshold is an integer
(the scores after clearing), the absolute coefficient sum of every score, constant included, is
at most `L ^ c`, and `k * log log L ≤ c' * log L` (`k = O(log L / log log L)`), `L` the input
length. Then the twin `cestimateGrow`, which clears the grid scores by `m ^ d`, returns
`estimateGrow` (error `estimateGrow_spec`) and is charged at most `(L + ⌈1/ε⌉) ^ growE c c' d`,
polynomial for fixed `c, c', d`. -/
theorem grow_bit_cost [∀ k, DecidableEq (J k)] (io : Order I) (ko : Order K) (js : ∀ k, Order (J k)) (he : 0 < ε)
    (f : ∀ k, J k → Monomial I) (hd : ∀ k j, (f k j).degree ≤ d) (a : K → ℚ)
    (event : (K → Bool) → Bool) (c c' : ℕ)
    (hint : ∀ k j, (f k j).coeff.den = 1) (hai : ∀ k, (a k).den = 1)
    (hS : ∀ k, (a k).num.natAbs + ∑ j, (f k j).coeff.num.natAbs ≤
      gaussInputSize io ko js f a ε ^ c)
    (hk : Fintype.card K * Nat.log 2 (Nat.log 2 (gaussInputSize io ko js f a ε)) ≤
      c' * Nat.log 2 (gaussInputSize io ko js f a ε)) :
    (cestimateGrow io ko js he f hd a event).val = estimateGrow io ko js he f hd a event ∧
    (cestimateGrow io ko js he f hd a event).cost ≤
      (gaussInputSize io ko js f a ε + ⌈1/ε⌉₊) ^ growE c c' d := by
  refine ⟨cestimateGrow_val io ko js he f hd a event, ?_⟩
  have p2 := cscale_cost io ko js f a ε (σ := ((mS (radius (Grid.tolerance (Fintype.card I)
    (Fintype.card K) d ε)) ^ d : ℕ) : ℚ)) (s := mS (radius (Grid.tolerance (Fintype.card I)
    (Fintype.card K) d ε)) * d) (by
      rw [Nat.cast_pow]; exact (Fits.nat (le_two_pow_self _)).pow d)
  have hgis := gis_scaled io ko js f a ε (σ := ((mS (radius (Grid.tolerance (Fintype.card I)
    (Fintype.card K) d ε)) ^ d : ℕ) : ℚ)) (s := mS (radius (Grid.tolerance (Fintype.card I)
    (Fintype.card K) d ε)) * d) (by
      rw [Nat.cast_pow]; exact (Fits.nat (le_two_pow_self _)).pow d)
  have hσv : (cgrowScale (Fintype.card I) (Fintype.card K) d ε).val =
      ((mS (radius (Grid.tolerance (Fintype.card I) (Fintype.card K) d ε)) ^ d : ℕ) : ℚ) := by
    rw [cgrowScale_val]; rfl
  have hv : Fintype.card I ≤ gaussInputSize io ko js f a ε := by
    rw [← io.length]; exact gis_io io ko js f a ε
  have hkL : Fintype.card K ≤ gaussInputSize io ko js f a ε := by
    rw [← ko.length]; exact gis_ko io ko js f a ε
  have hsε := gis_eps io ko js f a ε
  have hL2 := gis_two io ko js f a ε
  have hE1 : 1 ≤ ⌈1/ε⌉₊ := Nat.ceil_pos.mpr (by positivity)
  -- the widths of the cleared tables
  have hBΛ : PanelCost.size (widths ((theGrid (Fintype.card I) (Fintype.card K) d he).localTables
      (scaledF ((mS (radius (Grid.tolerance (Fintype.card I) (Fintype.card K) d ε)) ^ d : ℕ) : ℚ)
        f) (scaledF_degree _ hd))
      (scaledA ((mS (radius (Grid.tolerance (Fintype.card I) (Fintype.card K) d ε)) ^ d : ℕ) : ℚ)
        a)) ≤ (gaussInputSize io ko js f a ε + ⌈1/ε⌉₊) ^ growG ((4 * d + 48) * d + c) c' := by
    refine le_trans ?_ (growth _ _ _ ((4 * d + 48) * d + c) c' hL2 hE1 hkL hk)
    obtain ⟨hA1, hA2⟩ := grid_param_bounds (d := d) he hv hkL le_rfl (by omega)
    unfold PanelCost.size
    rw [← card_univ (α := K), ← prod_const]
    refine prod_le_prod fun i _ => ?_
    set Λ := gaussInputSize io ko js f a ε + ⌈1 / ε⌉₊
    set A := radius (Grid.tolerance (Fintype.card I) (Fintype.card K) d ε)
    have hsb := grow_scoreBound (d := d) (radius_pos (tolerance_pos (Fintype.card I)
      (Fintype.card K) d he)) f (scaledF_degree _ hd) a hint hai i
    have hAm : A * cells A ≤ Λ ^ (4 * d + 48) := by
      calc A * cells A ≤ Λ ^ (d + 11) * Λ ^ (3 * d + 37) := Nat.mul_le_mul hA1 hA2
        _ = Λ ^ (4 * d + 48) := by rw [← pow_add]; congr 1; ring
    have hU : scoreBound (frac ((theGrid (Fintype.card I) (Fintype.card K) d he).localTables
        (scaledF ((mS A ^ d : ℕ) : ℚ) f) (scaledF_degree _ hd)) (scaledA ((mS A ^ d : ℕ) : ℚ) a)) i
        ≤ Λ ^ ((4 * d + 48) * d + c) := by
      refine hsb.trans ?_
      rw [pow_add, pow_mul]
      exact Nat.mul_le_mul (Nat.pow_le_pow_left hAm d) ((hS i).trans
        (Nat.pow_le_pow_left (by omega) c))
    have hw := log_le_of_le_pow hU
    refine (Nat.add_le_add_right hw 2).trans ?_
    rw [Nat.add_mul ((4 * d + 48) * d + c) 2 (Nat.log 2 Λ + 1)]
    exact Nat.add_le_add_left (Nat.le_mul_of_pos_right 2 (Nat.succ_pos (Nat.log 2 Λ))) _
  -- the bounds in terms of `X = (L + E) ^ ((d + 1) (3 d + 37))`
  obtain ⟨L, hL⟩ : ∃ L, L = gaussInputSize io ko js f a ε := ⟨_, rfl⟩
  obtain ⟨E, hE⟩ : ∃ E, E = ⌈1/ε⌉₊ := ⟨_, rfl⟩
  rw [← hL, ← hE] at hBΛ ⊢
  rw [← hL] at p2 hgis hv hkL hsε hL2
  rw [← hE] at hE1
  obtain ⟨hA1, hA2⟩ := grid_param_bounds (d := d) he hv hkL hE.symm.le (by omega)
  obtain ⟨Λ, hΛ⟩ : ∃ Λ, Λ = L + E := ⟨_, rfl⟩
  rw [← hΛ] at hBΛ hA1 hA2 ⊢
  set A := radius (Grid.tolerance (Fintype.card I) (Fintype.card K) d ε) with hAdef
  have hΛ2 : 2 ≤ Λ := by omega
  set Q := (d + 1) * (3 * d + 37) with hQ
  set X := Λ ^ Q with hX
  have hΛX : ∀ e, e ≤ Q → Λ ^ e ≤ X := fun e he => Nat.pow_le_pow_right (by omega) he
  have hX1 : Λ ≤ X := (pow_one Λ).symm.le.trans (hΛX 1 (by rw [hQ]; nlinarith only [Nat.zero_le d]))
  have hX2 : 2 ≤ X := by omega
  have hAX : A ≤ X := hA1.trans (hΛX _ (by rw [hQ]; nlinarith only [Nat.zero_le d]))
  have hmX : mS A ≤ X := hA2.trans (hΛX _ (by rw [hQ]; nlinarith only [Nat.zero_le d]))
  have hdX : d ≤ X := (show d ≤ Λ ^ d from (succ_le_pow_self hΛ2 d).trans' (by omega)).trans
    (hΛX _ (by rw [hQ]; nlinarith only [Nat.zero_le d]))
  obtain ⟨r1, r2⟩ := grow_poly X L A (mS A) d (scalarBits ε) (Fintype.card I) (Fintype.card K) E
    hX2 (by omega) hAX hmX hdX (by omega) (by omega) (by omega) (by omega)
  have p1 : (cgrowScale (Fintype.card I) (Fintype.card K) d ε).cost ≤
      5 * opB (2 * (scalarBits ε + Fintype.card I * Fintype.card K * d + Fintype.card I *
        Fintype.card K + Fintype.card I + Fintype.card K + d + 8)) +
      (opB (2 * (scalarBits ε + Fintype.card I * Fintype.card K * d + Fintype.card I *
        Fintype.card K + Fintype.card I + Fintype.card K + d + 8) + 2) +
        (8 * (2 * (scalarBits ε + Fintype.card I * Fintype.card K * d + Fintype.card I *
          Fintype.card K + Fintype.card I + Fintype.card K + d + 8) + 2) + 13) ^ 2) +
      (3 * opB (A * 3) + (opB (A * 3 + 4) + d * opB (mS A * d))) :=
    cgrowScale_cost _ _ d ε
  set g := growG ((4 * d + 48) * d + c) c'
  have hX6 : X ≤ X ^ 6 := (pow_one X).symm.le.trans (Nat.pow_le_pow_right (by omega) (by omega))
  have hΩ : gaussInputSize io ko js (scaledF ((mS A ^ d : ℕ) : ℚ) f) (scaledA ((mS A ^ d : ℕ) : ℚ) a)
      ε + ⌈1/ε⌉₊ ≤ X ^ 6 := by
    rw [← hE]
    exact (Nat.add_le_add_right hgis E).trans r2
  have hBΩ := hBΛ.trans (Nat.pow_le_pow_left (hX1.trans hX6) g)
  have p3 := gauss_bit_cost_gen io ko js he (scaledF ((mS A ^ d : ℕ) : ℚ) f)
    (scaledF_degree _ hd) (scaledA ((mS A ^ d : ℕ) : ℚ) a) event (X ^ 6) g hΩ hBΩ
  rw [← pow_mul] at p3
  have hp2 := p2.trans (Nat.pow_le_pow_left ((Nat.le_add_right _ E).trans r2) 20)
  rw [← pow_mul] at hp2
  simp only [cestimateGrow, bind_cost, tick_cost, estimateStored_eq, hσv]
  have hfin : Λ ^ growE c c' d = X ^ (6 * gaussE2 g d + 1) := by
    rw [hX, ← pow_mul]
  rw [hfin]
  have hE2 : gaussE2 g d = 64 * ((d + 1) * (3 * d + 37) * (g + 2) * (18620 * 2 ^ d + 1102)) := by
    unfold gaussE2; ring
  have hP : 0 < (d + 1) * (3 * d + 37) * (g + 2) * (18620 * 2 ^ d + 1102) := by positivity
  have h64 : X ^ 64 ≤ X ^ (6 * 20) := Nat.pow_le_pow_right (by omega) (by decide)
  have h120 : X ^ (6 * 20) + X ^ (6 * 20) ≤ X ^ (6 * gaussE2 g d) := by
    rw [← two_mul, mul_comm 2]
    refine (Nat.mul_le_mul_left _ hX2).trans ?_
    rw [← pow_succ]
    exact Nat.pow_le_pow_right (by omega) (by rw [hE2]; omega)
  have h2 : 2 * X ^ (6 * gaussE2 g d) ≤ X ^ (6 * gaussE2 g d + 1) := by
    rw [pow_succ, mul_comm 2]; exact Nat.mul_le_mul_left _ hX2
  omega


#print axioms gauss_bit_cost_gen
#print axioms estimateGrow_spec
#print axioms cestimateGrow_val
#print axioms cscale_cost
#print axioms grow_bit_cost

end Normal
end ThresholdCounting
