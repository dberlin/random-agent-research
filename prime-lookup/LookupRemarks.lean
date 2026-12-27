module

public import LookupGibbs
public import LookupStatements

/-!
# The parity and transition inequalities

Quantitative remarks following Lemma 5 in the paper:

* `parity_rowEntropy`, `parity_lower`, `parity_lower_D0`, `parity_lower_delta`: for the
  original XOR of lookups (any upper prime `p`, odd `B`), uniform error `ε ≤ 1/2` forces
  `H_i ≥ M (1 - h₂(ε))` and hence `W₁₂ ≥ (B/K_r) ([M(1-h₂(ε)) - A]_+ / C)^{1/r}`, with `C`
  replaceable by `1 + κ₂` when `D = 0`, and the `Ω(B (δ² M)^{1/r})` form at `ε = 1/2 - δ`.
* `transition_rowEntropy`: for a general sign predicate `f` with transition probability
  `g > 0`, `H_i ≥ g M (1 - h₂(min(ε/g, 1/2))) - log₂ p`.

Entropies are in bits; `h₂ = Real.binEntropy / log 2`.
-/

@[expose] public section

namespace PrimeLookup

open Finset
open scoped BigOperators Classical

noncomputable section

section Entropy

theorem binEntropy_mono {a c : ℝ} (ha : 0 ≤ a) (hac : a ≤ c) (hc : c ≤ 1 / 2) :
    Real.binEntropy a ≤ Real.binEntropy c := by
  have hc' : c ≤ 2⁻¹ := by rw [← one_div]; exact hc
  exact Real.binEntropy_strictMonoOn.monotoneOn ⟨ha, hac.trans hc'⟩ ⟨ha.trans hac, hc'⟩ hac

theorem binEntropy_le_min {θ t : ℝ} (h0 : 0 ≤ θ) (ht : θ ≤ t) :
    Real.binEntropy θ ≤ Real.binEntropy (min t (1 / 2)) := by
  by_cases hθ : θ ≤ 1 / 2
  · exact binEntropy_mono h0 (le_min ht hθ) (min_le_right _ _)
  · rw [min_eq_right (by linarith), one_div, Real.binEntropy_two_inv]
    exact Real.binEntropy_le_log_two

/-- Concave Jensen for binary entropy with nonnegative weights (perspective form). -/
theorem binEntropy_perspective {X : Type*} (s : Finset X) (gx θ : X → ℝ)
    (hg : ∀ x ∈ s, 0 ≤ gx x) (hG : 0 < ∑ x ∈ s, gx x) (h0 : ∀ x ∈ s, 0 ≤ θ x)
    (h1 : ∀ x ∈ s, θ x ≤ 1) :
    ∑ x ∈ s, gx x * Real.binEntropy (θ x) ≤
      (∑ x ∈ s, gx x) * Real.binEntropy ((∑ x ∈ s, gx x * θ x) / ∑ x ∈ s, gx x) := by
  set G := ∑ x ∈ s, gx x
  have hj := Real.strictConcave_binEntropy.concaveOn.le_map_sum (t := s)
    (w := fun x => gx x / G) (p := θ) (fun x hx => div_nonneg (hg x hx) hG.le)
    (by rw [← sum_div, div_self hG.ne']) (fun x hx => ⟨h0 x hx, h1 x hx⟩)
  simp only [smul_eq_mul] at hj
  have e1 : ∑ x ∈ s, gx x / G * Real.binEntropy (θ x) =
      (∑ x ∈ s, gx x * Real.binEntropy (θ x)) / G := by
    rw [sum_div]; exact sum_congr rfl fun x _ => by ring
  have e2 : ∑ x ∈ s, gx x / G * θ x = (∑ x ∈ s, gx x * θ x) / G := by
    rw [sum_div]; exact sum_congr rfl fun x _ => by ring
  rw [e1, e2, div_le_iff₀ hG] at hj
  linarith [mul_comm (Real.binEntropy ((∑ x ∈ s, gx x * θ x) / G)) G]

/-- Concave Jensen for binary entropy under uniform averaging. -/
theorem binEntropy_expect {X : Type*} [Fintype X] [Nonempty X] (θ : X → ℝ)
    (h0 : ∀ x, 0 ≤ θ x) (h1 : ∀ x, θ x ≤ 1) :
    (𝔼 x, Real.binEntropy (θ x)) ≤ Real.binEntropy (𝔼 x, θ x) := by
  have hN : (0 : ℝ) < Fintype.card X := by exact_mod_cast Fintype.card_pos
  have h := binEntropy_perspective univ (fun _ => (1 : ℝ)) θ (fun _ _ => zero_le_one)
    (by simpa using hN) (fun x _ => h0 x) (fun x _ => h1 x)
  simp only [one_mul, sum_const, card_univ, nsmul_eq_mul, mul_one] at h
  rw [Fintype.expect_eq_sum_div_card, Fintype.expect_eq_sum_div_card, div_le_iff₀ hN]
  linarith [mul_comm (Real.binEntropy ((∑ x, θ x) / Fintype.card X)) (Fintype.card X : ℝ)]

/-- `h(1/2 - δ) ≤ log 2 - δ²` (nats), from `log z ≤ z - 1` at `z = (2a)^{-1/2}`. -/
theorem binEntropy_half_sub_le {δ : ℝ} (h0 : 0 ≤ δ) (h1 : δ ≤ 1 / 2) :
    Real.binEntropy (1 / 2 - δ) ≤ Real.log 2 - δ ^ 2 := by
  rcases h1.eq_or_lt with rfl | h1
  · have := Real.log_two_gt_d9
    norm_num
    linarith
  set a := 1 / 2 - δ with ha
  set c := 1 / 2 + δ with hc
  have ha0 : 0 < a := by rw [ha]; linarith
  have hc0 : 0 < c := by rw [hc]; linarith
  have hac : 1 - a = c := by rw [ha, hc]; ring
  -- `x log (2x) ≥ s² - s` with `s = √(2x)`
  have key : ∀ x : ℝ, 0 < x → Real.sqrt (2 * x) ^ 2 - Real.sqrt (2 * x) ≤
      x * Real.log (2 * x) := by
    intro x hx
    set s := Real.sqrt (2 * x)
    have hs : 0 < s := Real.sqrt_pos.mpr (by linarith)
    have hs2 : s ^ 2 = 2 * x := Real.sq_sqrt (by linarith)
    have hl : Real.log (2 * x) = 2 * Real.log s := by
      rw [← hs2, Real.log_pow]; norm_num
    have hlb : 1 - s⁻¹ ≤ Real.log s := by
      have := Real.log_le_sub_one_of_pos (inv_pos.mpr hs)
      rw [Real.log_inv] at this
      linarith
    have e : x * Real.log (2 * x) = s ^ 2 * Real.log s := by rw [hl, hs2]; ring
    rw [e]
    have := mul_le_mul_of_nonneg_left hlb (sq_nonneg s)
    have e2 : s ^ 2 * (1 - s⁻¹) = s ^ 2 - s := by field_simp
    linarith
  have k1 := key a ha0
  have k2 := key c hc0
  set s1 := Real.sqrt (2 * a)
  set s2 := Real.sqrt (2 * c)
  have hs1 : 0 ≤ s1 := Real.sqrt_nonneg _
  have hs2 : 0 ≤ s2 := Real.sqrt_nonneg _
  have hs1sq : s1 ^ 2 = 2 * a := Real.sq_sqrt (by linarith)
  have hs2sq : s2 ^ 2 = 2 * c := Real.sq_sqrt (by linarith)
  have hδ2 : δ ^ 2 ≤ 1 / 4 := by nlinarith
  have hprod : s1 * s2 ≤ 1 - 2 * δ ^ 2 := by
    have hsq : (s1 * s2) ^ 2 ≤ (1 - 2 * δ ^ 2) ^ 2 := by
      rw [mul_pow, hs1sq, hs2sq, ha, hc]; nlinarith
    have hK : 0 ≤ 1 - 2 * δ ^ 2 := by linarith
    nlinarith [mul_nonneg hs1 hs2]
  have hsum : s1 + s2 ≤ 2 - δ ^ 2 := by
    have hsq : (s1 + s2) ^ 2 ≤ (2 - δ ^ 2) ^ 2 := by
      have : (s1 + s2) ^ 2 = s1 ^ 2 + s2 ^ 2 + 2 * (s1 * s2) := by ring
      rw [this, hs1sq, hs2sq, ha, hc]; nlinarith
    nlinarith
  have hH : Real.binEntropy a = Real.log 2 - (a * Real.log (2 * a) + c * Real.log (2 * c)) := by
    rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, hac, Real.negMulLog,
      Real.negMulLog, Real.log_mul two_ne_zero ha0.ne', Real.log_mul two_ne_zero hc0.ne']
    have : a + c = 1 := by rw [ha, hc]; ring
    linear_combination (-Real.log 2) * this
  rw [hH]
  have : s1 ^ 2 + s2 ^ 2 = 2 := by rw [hs1sq, hs2sq, ha, hc]; ring
  linarith

end Entropy

section Rows

variable {I U : Type} [Fintype I] [DecidableEq I] [Fintype U] [DecidableEq U] [Nonempty U]

/-- Resampling address `i` inside an average over tables and inputs. -/
theorem expect_resample_rows (i : I) (F : (U → Bool) → (I → U) → ℝ) :
    (𝔼 x, 𝔼 y, 𝔼 u, F y (Function.update x i u)) = 𝔼 w : (U → Bool) × (I → U), F w.1 w.2 := by
  rw [expect_resampleAddress i (fun w : (U → Bool) × (I → U) => F w.1 w.2),
    ← univ_product_univ, expect_product, expect_comm]

/-- Two signs disagreeing with a third sign in the same way are equal. -/
theorem sign_eq_of_err {a c v : ℝ} (ha : |a| = 1) (hc : |c| = 1) (hv : |v| = 1)
    (h : a ≠ v ↔ c ≠ v) : a = c := by
  rcases abs_eq (zero_le_one) |>.mp ha with rfl | rfl <;>
  rcases abs_eq (zero_le_one) |>.mp hc with rfl | rfl <;>
  rcases abs_eq (zero_le_one) |>.mp hv with rfl | rfl <;> first | rfl | (exfalso; norm_num at h)

/-- The error indicator of a row. -/
def rowErr (tgt V : (U → Bool) → (I → U) → ℝ) (i : I) (x : I → U) (y : U → Bool) (u : U) :
    Bool :=
  decide (tgt y (Function.update x i u) ≠ V y (Function.update x i u))

omit [Fintype I] [DecidableEq U] [Nonempty U] in
theorem errCount_rowErr (tgt V : (U → Bool) → (I → U) → ℝ) (i : I) (x : I → U)
    (y : U → Bool) :
    errCount (rowErr tgt V i x) y = ∑ u, (if tgt y (Function.update x i u) =
      V y (Function.update x i u) then (0 : ℝ) else 1) := by
  unfold errCount rowErr
  refine sum_congr rfl fun u _ => ?_
  by_cases h : tgt y (Function.update x i u) = V y (Function.update x i u) <;> simp [h]

omit [Fintype I] [Fintype U] [DecidableEq U] [Nonempty U] in
/-- Rows recovered from the circuit row and its errors: if the correct rows of two tables
agree whenever the circuit rows and error vectors agree and the label is in `T`, then
the label, row and errors determine the table. -/
theorem rows_inj (tgt V : (U → Bool) → (I → U) → ℝ) (htgt : ∀ y x, |tgt y x| = 1)
    (hV : ∀ y x, |V y x| = 1) (i : I) (x : I → U) {y y' : U → Bool}
    (hrow : (fun u => V y (Function.update x i u)) = fun u => V y' (Function.update x i u))
    (herr : rowErr tgt V i x y = rowErr tgt V i x y') (u : U) :
    tgt y (Function.update x i u) = tgt y' (Function.update x i u) := by
  have h1 := congrFun hrow u
  have h2 := congrFun herr u
  simp only [rowErr, decide_eq_decide] at h2
  rw [← h1] at h2
  exact sign_eq_of_err (htgt _ _) (htgt _ _) (hV _ _) h2

end Rows

section Parity

variable {I U : Type} [Fintype I] [DecidableEq I] [Fintype U] [DecidableEq U] [Nonempty U]

/-- The sign `(-1)^{#\{j : y(x_j) = 1\}}` of the XOR of the lookups. -/
def paritySign (y : U → Bool) (x : I → U) : ℝ :=
  (-1) ^ (univ.filter fun j => y (x j) = true).card

/-- Sign of one bit. -/
def bitSign (z : Bool) : ℝ := if z then -1 else 1

theorem abs_bitSign (z : Bool) : |bitSign z| = 1 := by cases z <;> simp [bitSign]

omit [DecidableEq I] [Fintype U] [DecidableEq U] [Nonempty U] in
theorem paritySign_eq_prod (y : U → Bool) (x : I → U) :
    paritySign y x = ∏ j, bitSign (y (x j)) := by
  unfold paritySign bitSign
  rw [prod_ite, prod_const, prod_const_one, mul_one]

omit [Fintype U] [DecidableEq U] [Nonempty U] in
theorem paritySign_update (y : U → Bool) (x : I → U) (i : I) (u : U) :
    paritySign y (Function.update x i u) =
      bitSign (y u) * ∏ j ∈ univ.erase i, bitSign (y (x j)) := by
  rw [paritySign_eq_prod, ← mul_prod_erase univ _ (mem_univ i), Function.update_self]
  congr 1
  refine prod_congr rfl fun j hj => ?_
  rw [Function.update_of_ne (ne_of_mem_erase hj)]

omit [DecidableEq I] [Fintype U] [DecidableEq U] [Nonempty U] in
theorem abs_paritySign (y : U → Bool) (x : I → U) : |paritySign y x| = 1 := by
  rw [paritySign_eq_prod, abs_prod]
  exact prod_eq_one fun j _ => abs_bitSign _

omit [Fintype U] [DecidableEq U] [Nonempty U] in
/-- **The bijection.** For odd `B`, the circuit row and its error vector against the
signed XOR determine the table. -/
theorem parity_inj (hB : Odd (Fintype.card I)) (V : (U → Bool) → (I → U) → ℝ)
    (hV : ∀ y x, |V y x| = 1) (σ : ℝ) (hσ : |σ| = 1) (i : I) (x : I → U) {y y' : U → Bool}
    (hrow : (fun u => V y (Function.update x i u)) = fun u => V y' (Function.update x i u))
    (herr : rowErr (fun y x => σ * paritySign y x) V i x y =
      rowErr (fun y x => σ * paritySign y x) V i x y') : y = y' := by
  have hσ0 : σ ≠ 0 := by intro h; rw [h, abs_zero] at hσ; exact zero_ne_one hσ
  have hc := rows_inj (fun y x => σ * paritySign y x) V
    (fun y x => by rw [abs_mul, hσ, abs_paritySign, one_mul]) hV i x hrow herr
  set P := fun y : U → Bool => ∏ j ∈ univ.erase i, bitSign (y (x j))
  have hP : ∀ y, |P y| = 1 := fun y => by
    simp only [P, abs_prod]; exact prod_eq_one fun j _ => abs_bitSign _
  have hc' : ∀ u, bitSign (y u) * P y = bitSign (y' u) * P y' := by
    intro u
    have := hc u
    simp only [paritySign_update] at this
    exact mul_left_cancel₀ hσ0 this
  have hinj : ∀ z z' : Bool, bitSign z = bitSign z' → z = z' := by
    intro z z'; cases z <;> cases z' <;> norm_num [bitSign]
  by_cases hPP : P y = P y'
  · funext u
    have h := hc' u
    rw [hPP] at h
    have hne : P y' ≠ 0 := by intro h0; have := hP y'; rw [h0, abs_zero] at this; norm_num at this
    exact hinj _ _ (mul_right_cancel₀ hne h)
  · exfalso
    have hneg : P y' = -P y := by
      rcases abs_eq zero_le_one |>.mp (hP y) with h | h <;>
      rcases abs_eq zero_le_one |>.mp (hP y') with h' | h' <;>
      rw [h, h'] at hPP ⊢ <;> first | (exfalso; exact hPP rfl) | norm_num
    have hP0 : P y ≠ 0 := by intro h0; have := hP y; rw [h0, abs_zero] at this; norm_num at this
    have hflip : ∀ u, y' u = !y u := by
      intro u
      have h := hc' u
      rw [hneg] at h
      have h2 : bitSign (y' u) = -bitSign (y u) := by
        have := mul_right_cancel₀ (neg_ne_zero.mpr hP0) (by linarith [h] :
          bitSign (y' u) * -P y = -bitSign (y u) * -P y)
        exact this
      cases hy : y u <;> cases hy' : y' u <;> rw [hy, hy'] at h2 <;> first | rfl | (norm_num [bitSign] at h2)
    have hPy' : P y' = P y := by
      simp only [P, hflip]
      have hb : ∀ z : Bool, bitSign (!z) = -bitSign z := by intro z; cases z <;> simp [bitSign]
      simp only [hb]
      rw [prod_neg, card_erase_of_mem (mem_univ i), card_univ]
      obtain ⟨k, hk⟩ := hB
      rw [hk, Nat.add_sub_cancel, pow_mul]
      norm_num
    rw [hPy'] at hneg
    exact hP0 (by linarith)

/-- **Parity row entropy.** Uniform error at most `ε ≤ 1/2` against the signed XOR of
the lookups (`B` odd) forces `𝔼_x H(V_i ∣ X_{-i} = x) ≥ M (1 - h₂(ε))` in bits. -/
theorem parity_rowEntropy (hB : Odd (Fintype.card I)) (V : (U → Bool) → (I → U) → ℝ)
    (hV : ∀ y x, |V y x| = 1) (σ : ℝ) (hσ : |σ| = 1) (i : I) {ε : ℝ} (hε : ε ≤ 1 / 2)
    (herr : (𝔼 w : (U → Bool) × (I → U),
      if σ * paritySign w.1 w.2 = V w.1 w.2 then (0 : ℝ) else 1) ≤ ε) :
    (Fintype.card U : ℝ) * (1 - Real.binEntropy ε / Real.log 2) ≤
      𝔼 x, rowEntropy V i x := by
  set tgt : (U → Bool) → (I → U) → ℝ := fun y x => σ * paritySign y x
  set M : ℝ := (Fintype.card U : ℝ) with hM
  have hM0 : 0 < M := by rw [hM]; exact_mod_cast Fintype.card_pos
  have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  set err : (U → Bool) → (I → U) → ℝ := fun y x => if tgt y x = V y x then 0 else 1
  set θ : (I → U) → ℝ := fun x => (𝔼 y, errCount (rowErr tgt V i x) y) / M
  -- per outside assignment
  have hrow : ∀ x, M * Real.log 2 ≤ rowEntropy V i x * Real.log 2 +
      M * Real.binEntropy (θ x) := by
    intro x
    have h := gibbs_row (fun y u => V y (Function.update x i u)) (fun _ => ())
      (univ : Finset Unit) (rowErr tgt V i x) (fun y y' _ _ hr he =>
        parity_inj hB V hV σ hσ i x hr he)
    have hin : ∀ y : U → Bool, inEvent (fun _ => ()) (univ : Finset Unit) y = 1 := by
      intro y; simp [inEvent]
    simp only [hin, Fintype.expect_const, one_mul, mul_one, Fintype.card_unit, Nat.cast_one,
      Real.log_one, add_zero] at h
    have hc : Real.log (Fintype.card (U → Bool)) = M * Real.log 2 := by
      rw [Fintype.card_fun, Fintype.card_bool, Nat.cast_pow, Real.log_pow, hM]; norm_num
    rw [hc] at h
    exact h
  -- the row error rates
  have hθ0 : ∀ x, 0 ≤ θ x := fun x =>
    div_nonneg (expect_nonneg fun y _ => errCount_nonneg _ y) hM0.le
  have hθ1 : ∀ x, θ x ≤ 1 := by
    intro x
    rw [div_le_one hM0]
    refine (expect_le_expect fun y _ => (?_ : errCount (rowErr tgt V i x) y ≤ M)).trans
      (by rw [Fintype.expect_const])
    have := errCount_add_okCount (rowErr tgt V i x) y
    have := okCount_nonneg (rowErr tgt V i x) y
    rw [hM]; linarith
  have hmean : (𝔼 x, θ x) = 𝔼 w : (U → Bool) × (I → U), err w.1 w.2 := by
    rw [← expect_resample_rows i err]
    refine expect_congr rfl fun x _ => ?_
    simp only [θ, errCount_rowErr]
    rw [expect_div]
    refine expect_congr rfl fun y _ => ?_
    rw [Fintype.expect_eq_sum_div_card, hM]
  have herr0 : 0 ≤ 𝔼 w : (U → Bool) × (I → U), err w.1 w.2 :=
    expect_nonneg fun w _ => by simp only [err]; split <;> norm_num
  -- average
  have havg : M * Real.log 2 ≤ (𝔼 x, rowEntropy V i x) * Real.log 2 +
      M * Real.binEntropy ε := by
    have h1 : M * Real.log 2 ≤ (𝔼 x, rowEntropy V i x) * Real.log 2 +
        M * 𝔼 x, Real.binEntropy (θ x) := by
      have := expect_le_expect (s := (univ : Finset (I → U))) fun x _ => hrow x
      rw [Fintype.expect_const, expect_add_distrib, ← expect_mul, ← mul_expect] at this
      exact this
    have h2 := binEntropy_expect θ hθ0 hθ1
    have h3 : Real.binEntropy (𝔼 x, θ x) ≤ Real.binEntropy ε := by
      rw [hmean]; exact binEntropy_mono herr0 herr hε
    nlinarith
  have h5 : M - 𝔼 x, rowEntropy V i x ≤ M * Real.binEntropy ε / Real.log 2 := by
    rw [le_div_iff₀ hl2]; linarith
  have h6 : M * (1 - Real.binEntropy ε / Real.log 2) =
      M - M * Real.binEntropy ε / Real.log 2 := by ring
  linarith

end Parity

section ParityCost

variable {I G ι : Type} {J : G → Type} [Fintype I] [DecidableEq I] [Fintype G]
  [∀ g, Fintype (J g)] {b p e q r : ℕ} {es : List ℕ+}

theorem lookupA_nonneg (hp : p.Prime) : 0 ≤ lookupA p e := by
  unfold lookupA
  exact mul_nonneg (Nat.cast_nonneg _)
    (Real.logb_nonneg one_lt_two (by exact_mod_cast hp.one_lt.le))

theorem logb_two_nat_nonneg (q : ℕ) : 0 ≤ Real.logb 2 q := by
  rcases Nat.eq_zero_or_pos q with rfl | hq
  · simp
  · exact Real.logb_nonneg one_lt_two (by exact_mod_cast hq)

theorem lookupC_pos (hp : p.Prime) : 0 < lookupC p e q := by
  unfold lookupC
  have := lookupA_nonneg (e := e) hp
  have := logb_two_nat_nonneg q
  linarith

omit [DecidableEq I] in
/-- The cheapest-block step: a uniform per-address bound `X ≤ C ‖m_i‖_r^r` and
`∑_i ‖m_i‖_r ≤ K W` give `W ≥ (B/K) ([X]_+/C)^{1/r}`. -/
theorem cheapest_block (mom : I → ℝ) (hmom : ∀ i, 0 ≤ mom i) {K W X C : ℝ}
    (hK : 0 < K) (hC : 0 < C) (hI : 0 < Fintype.card I) {r : ℕ}
    (hsum : ∑ i, mom i ^ (1 / (r : ℝ)) ≤ K * W) (hX : ∀ i, X ≤ C * mom i) :
    (Fintype.card I : ℝ) / K * (max 0 X / C) ^ (1 / (r : ℝ)) ≤ W := by
  have hne : (univ : Finset I).Nonempty := univ_nonempty_iff.mpr (Fintype.card_pos_iff.mp hI)
  obtain ⟨i₀, -, hmin⟩ := exists_min_image univ (fun i => mom i ^ (1 / (r : ℝ))) hne
  have hB : (Fintype.card I : ℝ) * mom i₀ ^ (1 / (r : ℝ)) ≤ K * W := by
    refine le_trans ?_ hsum
    have := sum_le_sum fun i (hi : i ∈ univ) => hmin i hi
    simpa [sum_const, card_univ, nsmul_eq_mul] using this
  have hX0 : max 0 X / C ≤ mom i₀ := by
    rw [div_le_iff₀ hC, mul_comm]
    exact max_le (mul_nonneg hC.le (hmom i₀)) (hX i₀)
  have hr0 : (0 : ℝ) ≤ 1 / (r : ℝ) := by positivity
  have hpow := Real.rpow_le_rpow (div_nonneg (le_max_left 0 X) hC.le) hX0 hr0
  have hI' : (0 : ℝ) ≤ Fintype.card I := Nat.cast_nonneg _
  calc (Fintype.card I : ℝ) / K * (max 0 X / C) ^ (1 / (r : ℝ))
      ≤ (Fintype.card I : ℝ) / K * mom i₀ ^ (1 / (r : ℝ)) :=
        mul_le_mul_of_nonneg_left hpow (div_nonneg hI' hK.le)
    _ = (Fintype.card I * mom i₀ ^ (1 / (r : ℝ))) / K := by ring
    _ ≤ K * W / K := div_le_div_of_nonneg_right hB hK.le
    _ = W := by field_simp

theorem card_rows (b : ℕ) : (Fintype.card (Fin b → Bool) : ℝ) = (2 : ℝ) ^ b := by
  simp

/-- **Parity inequality.** For the signed XOR of the lookups with `B` odd and any upper
prime `p`, uniform error at most `ε ≤ 1/2` forces
`W₁₂ ≥ (B/K_r) ([M(1 - h₂(ε)) - A]_+ / C)^{1/r}`. -/
theorem parity_lower (hp : p.Prime) (hr : 1 ≤ r) (hd : lookupDegree p es (e - 1) ≤ r)
    (hB : Odd (Fintype.card I))
    (W : (Σ g, J g) → BottomWire I b) (F : ∀ g, (J g → Bool) → Bool)
    (hF : ∀ g, LowerGate q (F g)) (test : ZMod (p ^ e) → ℝ) (htest : ∀ z, |test z| = 1)
    (wt : ι → ℤ) (S : Finset ι) (c : ℤ) (f : ι → (G → Bool) → Bool)
    (hf : ∀ j ∈ S, UpperSignal p G es (f j)) (σ : ℝ) (hσ : |σ| = 1) {ε : ℝ}
    (hε : ε ≤ 1 / 2)
    (herr : (𝔼 w : ((Fin b → Bool) → Bool) × (I → Fin b → Bool),
      if σ * paritySign w.1 w.2 = physicalOutput W F test wt S c f w.1 w.2 then (0 : ℝ)
        else 1) ≤ ε) :
    (Fintype.card I : ℝ) / lookupK r *
        (max 0 ((2 : ℝ) ^ b * (1 - Real.binEntropy ε / Real.log 2) - lookupA p e) /
          lookupC p e q) ^ (1 / (r : ℝ)) ≤ Fintype.card (Σ g, J g) := by
  have h4 := lemma4 hp hr hd W F hF test wt S c f hf
  have hI : 0 < Fintype.card I := hB.pos
  set mom : I → ℝ := fun i => 𝔼 x, (liveCount (fun j => (W j).live) i x : ℝ) ^ r
  have hmom : ∀ i, 0 ≤ mom i := fun i => expect_nonneg fun x _ => by positivity
  have hX : ∀ i, (2 : ℝ) ^ b * (1 - Real.binEntropy ε / Real.log 2) - lookupA p e ≤
      lookupC p e q * mom i := by
    intro i
    have hrow := parity_rowEntropy hB (physicalOutput W F test wt S c f) (fun y x => htest _)
      σ hσ i hε herr
    rw [card_rows] at hrow
    obtain ⟨h1, h2⟩ := h4.2 i
    linarith
  exact cheapest_block mom hmom (lt_of_lt_of_le zero_lt_one (one_le_lookupK hr))
    (lookupC_pos hp) hI h4.1 hX

/-- **Parity inequality for `D = 0`**, with `C` replaced by `1 + κ₂`. -/
theorem parity_lower_D0 (hp : p.Prime) (hr : 1 ≤ r) (hd : lookupDegree p es (e - 1) = 0)
    (hB : Odd (Fintype.card I))
    (W : (Σ g, J g) → BottomWire I b) (F : ∀ g, (J g → Bool) → Bool)
    (hF : ∀ g, LowerGate q (F g)) (test : ZMod (p ^ e) → ℝ) (htest : ∀ z, |test z| = 1)
    (wt : ι → ℤ) (S : Finset ι) (c : ℤ) (f : ι → (G → Bool) → Bool)
    (hf : ∀ j ∈ S, UpperSignal p G es (f j)) (σ : ℝ) (hσ : |σ| = 1) {ε : ℝ}
    (hε : ε ≤ 1 / 2)
    (herr : (𝔼 w : ((Fin b → Bool) → Bool) × (I → Fin b → Bool),
      if σ * paritySign w.1 w.2 = physicalOutput W F test wt S c f w.1 w.2 then (0 : ℝ)
        else 1) ≤ ε) :
    (Fintype.card I : ℝ) / lookupK r *
        (max 0 ((2 : ℝ) ^ b * (1 - Real.binEntropy ε / Real.log 2) - lookupA p e) /
          (1 + Real.logb 2 q)) ^ (1 / (r : ℝ)) ≤ Fintype.card (Σ g, J g) := by
  have h4 := lemma4 hp hr (hd.trans_le (Nat.zero_le r)) W F hF test wt S c f hf
  have hI : 0 < Fintype.card I := hB.pos
  have hκ := logb_two_nat_nonneg q
  set mom : I → ℝ := fun i => 𝔼 x, (liveCount (fun j => (W j).live) i x : ℝ) ^ r
  have hmom : ∀ i, 0 ≤ mom i := fun i => expect_nonneg fun x _ => by positivity
  refine cheapest_block mom hmom (lt_of_lt_of_le zero_lt_one (one_le_lookupK hr))
    (by linarith) hI h4.1 fun i => ?_
  have hrow := parity_rowEntropy hB (physicalOutput W F test wt S c f) (fun y x => htest _)
    σ hσ i hε herr
  rw [card_rows] at hrow
  obtain ⟨h1, -⟩ := h4.2 i
  set live := fun j => (W j).live
  -- every `D_s = 0`, so `R(m, D_s) = 1`
  have hR : ∀ s : Fin e, ∀ x : I → Fin b → Bool,
      (lookupR (liveCount live i x) (lookupDegree p es s) : ℝ) = 1 := by
    intro s x
    have hs : lookupDegree p es s = 0 := by
      unfold lookupDegree at hd ⊢
      have : s.val * upperL p es ≤ (e - 1) * upperL p es :=
        Nat.mul_le_mul_right _ (by omega)
      omega
    simp [hs, lookupR]
  simp only [hR, Fintype.expect_const, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_one] at h1
  have hm : (𝔼 x, (liveCount live i x : ℝ)) ≤ 𝔼 x, (liveCount live i x : ℝ) ^ r :=
    expect_le_expect fun x _ => by
      exact_mod_cast Nat.le_self_pow (by omega : r ≠ 0) _
  have hA : lookupA p e = (e : ℝ) * Real.logb 2 p := rfl
  have := mul_le_mul_of_nonneg_left hm (by linarith : (0 : ℝ) ≤ 1 + Real.logb 2 q)
  linarith

/-- `1 - h₂(1/2 - δ) ≥ δ²` in bits. -/
theorem one_sub_h2_ge {δ : ℝ} (h0 : 0 ≤ δ) (h1 : δ ≤ 1 / 2) :
    δ ^ 2 ≤ 1 - Real.binEntropy (1 / 2 - δ) / Real.log 2 := by
  have hl := Real.log_two_lt_d9
  have hl0 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have h := binEntropy_half_sub_le h0 h1
  have : Real.binEntropy (1 / 2 - δ) / Real.log 2 ≤ 1 - δ ^ 2 := by
    rw [div_le_iff₀ hl0]; nlinarith [sq_nonneg δ]
  linarith

/-- **The `Ω(B (δ² M)^{1/r})` form of the parity inequality.** At error `1/2 - δ`, once
`δ² M ≥ 2A`, `W₁₂ ≥ c B (δ² M)^{1/r}` with `c = K_r⁻¹ (2C)^{-1/r}` depending only on the
gate parameters. -/
theorem parity_lower_delta (hp : p.Prime) (hr : 1 ≤ r) (hd : lookupDegree p es (e - 1) ≤ r)
    (hB : Odd (Fintype.card I))
    (W : (Σ g, J g) → BottomWire I b) (F : ∀ g, (J g → Bool) → Bool)
    (hF : ∀ g, LowerGate q (F g)) (test : ZMod (p ^ e) → ℝ) (htest : ∀ z, |test z| = 1)
    (wt : ι → ℤ) (S : Finset ι) (c : ℤ) (f : ι → (G → Bool) → Bool)
    (hf : ∀ j ∈ S, UpperSignal p G es (f j)) (σ : ℝ) (hσ : |σ| = 1) {δ : ℝ}
    (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1 / 2)
    (herr : (𝔼 w : ((Fin b → Bool) → Bool) × (I → Fin b → Bool),
      if σ * paritySign w.1 w.2 = physicalOutput W F test wt S c f w.1 w.2 then (0 : ℝ)
        else 1) ≤ 1 / 2 - δ)
    (hlarge : 2 * lookupA p e ≤ δ ^ 2 * 2 ^ b) :
    (lookupK r)⁻¹ * (1 / (2 * lookupC p e q)) ^ (1 / (r : ℝ)) *
        (Fintype.card I * (δ ^ 2 * 2 ^ b) ^ (1 / (r : ℝ))) ≤ Fintype.card (Σ g, J g) := by
  have h := parity_lower hp hr hd hB W F hF test htest wt S c f hf σ hσ (by linarith) herr
  have hC := lookupC_pos (e := e) (q := q) hp
  have hK : 0 < lookupK r := lt_of_lt_of_le zero_lt_one (one_le_lookupK hr)
  have hh := one_sub_h2_ge hδ0 hδ1
  have hM : (0 : ℝ) < 2 ^ b := by positivity
  have hX : δ ^ 2 * 2 ^ b / (2 * lookupC p e q) ≤
      max 0 ((2 : ℝ) ^ b * (1 - Real.binEntropy (1 / 2 - δ) / Real.log 2) - lookupA p e) /
        lookupC p e q := by
    rw [div_le_div_iff₀ (by positivity) hC]
    have : δ ^ 2 * 2 ^ b ≤ (2 : ℝ) ^ b * (1 - Real.binEntropy (1 / 2 - δ) / Real.log 2) := by
      nlinarith
    have := le_max_right 0 ((2 : ℝ) ^ b * (1 - Real.binEntropy (1 / 2 - δ) / Real.log 2) -
      lookupA p e)
    nlinarith
  have hpow := Real.rpow_le_rpow (by positivity) hX (by positivity : (0 : ℝ) ≤ 1 / (r : ℝ))
  rw [div_eq_mul_one_div (δ ^ 2 * 2 ^ b), Real.mul_rpow (by positivity) (by positivity)] at hpow
  calc (lookupK r)⁻¹ * (1 / (2 * lookupC p e q)) ^ (1 / (r : ℝ)) *
        (Fintype.card I * (δ ^ 2 * 2 ^ b) ^ (1 / (r : ℝ)))
      = (Fintype.card I : ℝ) / lookupK r * ((δ ^ 2 * 2 ^ b) ^ (1 / (r : ℝ)) *
          (1 / (2 * lookupC p e q)) ^ (1 / (r : ℝ))) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hpow (by positivity)
    _ ≤ _ := h

end ParityCost

section Transition

variable {I U : Type} [Fintype I] [DecidableEq I] [Fintype U] [DecidableEq U] [Nonempty U]
  {p : ℕ} [NeZero p]

/-- The residue sum of the lookups. -/
def resSum (y : U → Bool) (x : I → U) : ZMod p := ∑ j, if y (x j) then 1 else 0

/-- `U_i`: the residue sum of the other lookups. -/
def otherSum (i : I) (y : U → Bool) (x : I → U) : ZMod p :=
  ∑ j ∈ univ.erase i, if y (x j) then 1 else 0

omit [Fintype U] [DecidableEq U] [Nonempty U] [NeZero p] in
theorem resSum_update (i : I) (y : U → Bool) (x : I → U) (u : U) :
    (resSum y (Function.update x i u) : ZMod p) =
      (if y u then 1 else 0) + otherSum i y x := by
  rw [resSum, ← add_sum_erase univ _ (mem_univ i), Function.update_self]
  congr 1
  refine sum_congr rfl fun j hj => ?_
  rw [Function.update_of_ne (ne_of_mem_erase hj)]

omit [Fintype U] [DecidableEq U] [Nonempty U] [NeZero p] in
theorem otherSum_update (i : I) (y : U → Bool) (x : I → U) (u : U) :
    (otherSum i y (Function.update x i u) : ZMod p) = otherSum i y x := by
  refine sum_congr rfl fun j hj => ?_
  rw [Function.update_of_ne (ne_of_mem_erase hj)]

/-- **Transition inequality.** For a sign predicate `f` on `ℤ/p`, let
`g = Pr[f(U_i) ≠ f(U_i + 1)] > 0`. Any `±1`-valued row function with uniform error at most
`ε` has `𝔼_x H(V_i ∣ X_{-i} = x) ≥ g M (1 - h₂(min(ε/g, 1/2))) - log₂ p` in bits. -/
theorem transition_rowEntropy (target : ZMod p → ℝ) (htarget : ∀ z, |target z| = 1)
    (V : (U → Bool) → (I → U) → ℝ) (hV : ∀ y x, |V y x| = 1) (i : I) {ε : ℝ}
    (herr : (𝔼 w : (U → Bool) × (I → U),
      if target (resSum w.1 w.2) = V w.1 w.2 then (0 : ℝ) else 1) ≤ ε)
    (hg : 0 < 𝔼 w : (U → Bool) × (I → U),
      if target (otherSum i w.1 w.2) ≠ target (otherSum i w.1 w.2 + 1) then (1 : ℝ) else 0) :
    (𝔼 w : (U → Bool) × (I → U),
        if target (otherSum i w.1 w.2) ≠ target (otherSum i w.1 w.2 + 1) then (1 : ℝ) else 0) *
      (Fintype.card U : ℝ) * (1 - Real.binEntropy (min (ε / 𝔼 w : (U → Bool) × (I → U),
        if target (otherSum i w.1 w.2) ≠ target (otherSum i w.1 w.2 + 1) then (1 : ℝ)
          else 0) (1 / 2)) / Real.log 2) - Real.logb 2 p ≤
      𝔼 x, rowEntropy V i x := by
  set g := 𝔼 w : (U → Bool) × (I → U),
    if target (otherSum i w.1 w.2) ≠ target (otherSum i w.1 w.2 + 1) then (1 : ℝ) else 0
    with hgdef
  set tgt : (U → Bool) → (I → U) → ℝ := fun y x => target (resSum y x)
  set T : Finset (ZMod p) := univ.filter fun z => target z ≠ target (z + 1)
  set Lx : (I → U) → (U → Bool) → ZMod p := fun x y => otherSum i y x
  set M : ℝ := (Fintype.card U : ℝ) with hM
  have hM0 : 0 < M := by rw [hM]; exact_mod_cast Fintype.card_pos
  have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  set E := fun x => rowErr tgt V i x
  set gx : (I → U) → ℝ := fun x => 𝔼 y, inEvent (Lx x) T y
  set er : (I → U) → ℝ := fun x => 𝔼 y, inEvent (Lx x) T y * errCount (E x) y
  set θ : (I → U) → ℝ := fun x => er x / (M * gx x)
  have hind0 : ∀ x y, 0 ≤ inEvent (Lx x) T y := fun x y => by unfold inEvent; split <;> norm_num
  have hgx0 : ∀ x, 0 ≤ gx x := fun x => expect_nonneg fun y _ => hind0 x y
  have hkM : ∀ x y, errCount (E x) y ≤ M := fun x y => by
    have := errCount_add_okCount (E x) y
    have := okCount_nonneg (E x) y
    rw [hM]; linarith
  have her0 : ∀ x, 0 ≤ er x := fun x =>
    expect_nonneg fun y _ => mul_nonneg (hind0 x y) (errCount_nonneg _ y)
  have herM : ∀ x, er x ≤ M * gx x := by
    intro x
    simp only [er, gx]
    rw [mul_expect]
    refine expect_le_expect fun y _ => ?_
    rw [mul_comm M]
    exact mul_le_mul_of_nonneg_left (hkM x y) (hind0 x y)
  have hθ0 : ∀ x, 0 ≤ θ x := fun x => div_nonneg (her0 x) (mul_nonneg hM0.le (hgx0 x))
  have hθ1 : ∀ x, θ x ≤ 1 := by
    intro x
    rcases (mul_nonneg hM0.le (hgx0 x)).eq_or_lt with h | h
    · simp only [θ]; rw [← h, div_zero]; exact zero_le_one
    · exact (div_le_one h).mpr (herM x)
  -- per outside assignment: Gibbs
  have hrow : ∀ x, gx x * (M * Real.log 2) ≤ rowEntropy V i x * Real.log 2 + Real.log p +
      M * gx x * Real.binEntropy (θ x) := by
    intro x
    have hinj : ∀ y y', Lx x y = Lx x y' → Lx x y ∈ T →
        (fun u => V y (Function.update x i u)) = (fun u => V y' (Function.update x i u)) →
        E x y = E x y' → y = y' := by
      intro y y' hL hT hr he
      have hc := rows_inj tgt V (fun y x => htarget _) hV i x hr he
      funext u
      have h := hc u
      simp only [tgt, resSum_update] at h
      have hz : target (Lx x y) ≠ target (Lx x y + 1) := (mem_filter.mp hT).2
      simp only [Lx] at hL hz
      rw [← hL] at h
      cases hy : y u <;> cases hy' : y' u <;> rw [hy, hy'] at h <;> simp at h
      · exact absurd (by rw [add_comm]; exact h) hz
      · exact absurd (by rw [add_comm]; exact h.symm) hz
    have h := gibbs_row (fun y u => V y (Function.update x i u)) (Lx x) T (E x) hinj
    have hc : Real.log (Fintype.card (U → Bool)) = M * Real.log 2 := by
      rw [Fintype.card_fun, Fintype.card_bool, Nat.cast_pow, Real.log_pow, hM]; norm_num
    rw [hc, ZMod.card] at h
    exact h
  -- averages
  have hG : (𝔼 x, gx x) = g := by
    rw [hgdef, ← univ_product_univ, expect_product, expect_comm]
    refine expect_congr rfl fun x _ => expect_congr rfl fun y _ => ?_
    simp only [inEvent, Lx, T, mem_filter, mem_univ, true_and]
  have hErr : (𝔼 x, er x) ≤ M * ε := by
    have e1 : ∀ x, er x = M * 𝔼 y, 𝔼 u, (inEvent (Lx (Function.update x i u)) T y *
        (if tgt y (Function.update x i u) = V y (Function.update x i u) then (0 : ℝ)
          else 1)) := by
      intro x
      simp only [er, E, errCount_rowErr]
      rw [mul_expect]
      refine expect_congr rfl fun y _ => ?_
      have hL : ∀ u, inEvent (Lx (Function.update x i u)) T y = inEvent (Lx x) T y :=
        fun u => by unfold inEvent; simp only [Lx, otherSum_update]; congr
      simp only [hL]
      rw [← mul_expect, Fintype.expect_eq_sum_div_card, ← hM, mul_div_assoc', mul_div_assoc',
        mul_div_cancel_left₀ _ hM0.ne']
    simp only [e1, ← mul_expect]
    rw [expect_resample_rows i (fun y x => inEvent (Lx x) T y *
      (if tgt y x = V y x then (0 : ℝ) else 1))]
    refine mul_le_mul_of_nonneg_left ((expect_le_expect fun w _ => ?_).trans herr) hM0.le
    simp only [tgt]
    have h1 : inEvent (Lx w.2) T w.1 ≤ 1 := by unfold inEvent; split <;> norm_num
    split
    · simp
    · simpa using h1
  have hgθ : ∀ x, gx x * θ x = er x / M := by
    intro x
    rcases (hgx0 x).eq_or_lt with h | h
    · have : er x = 0 := le_antisymm (by have := herM x; rw [← h, mul_zero] at this; exact this)
        (her0 x)
      simp only [θ, ← h, this]; simp
    · simp only [θ]; field_simp
  have hN : (0 : ℝ) < Fintype.card (I → U) := by exact_mod_cast Fintype.card_pos
  have hsumg : 0 < ∑ x, gx x := by
    have h := hG.symm.trans (Fintype.expect_eq_sum_div_card _)
    have hg' := hg
    rw [h] at hg'
    exact (div_pos_iff_of_pos_right hN).mp hg'
  have hjen := binEntropy_perspective univ gx θ (fun x _ => hgx0 x) hsumg (fun x _ => hθ0 x)
    (fun x _ => hθ1 x)
  set θbar := (∑ x, gx x * θ x) / ∑ x, gx x
  have hθbar : θbar ≤ ε / g := by
    have e : θbar = (𝔼 x, er x) / (M * g) := by
      simp only [θbar, hgθ, ← hG, Fintype.expect_eq_sum_div_card, ← sum_div]
      field_simp
    rw [e, div_le_div_iff₀ (mul_pos hM0 hg) hg]
    have := mul_le_mul_of_nonneg_right hErr hg.le
    linarith
  have hθbar0 : 0 ≤ θbar := div_nonneg (sum_nonneg fun x _ => mul_nonneg (hgx0 x) (hθ0 x))
    hsumg.le
  have hmin := binEntropy_le_min hθbar0 hθbar
  -- combine
  have hsum := sum_le_sum fun x (_ : x ∈ univ) => hrow x
  rw [sum_add_distrib, sum_add_distrib, ← sum_mul, ← sum_mul, sum_const, card_univ,
    nsmul_eq_mul] at hsum
  have e2 : ∑ x, M * gx x * Real.binEntropy (θ x) = M * ∑ x, gx x * Real.binEntropy (θ x) := by
    rw [mul_sum]; exact sum_congr rfl fun x _ => by ring
  rw [e2] at hsum
  have hgsum : ∑ x, gx x = g * Fintype.card (I → U) := by
    rw [← hG, Fintype.expect_eq_sum_div_card, div_mul_cancel₀ _ hN.ne']
  have hrsum : ∑ x, rowEntropy V i x = (𝔼 x, rowEntropy V i x) * Fintype.card (I → U) := by
    rw [Fintype.expect_eq_sum_div_card, div_mul_cancel₀ _ hN.ne']
  rw [hgsum] at hjen hsum
  rw [hrsum] at hsum
  set N : ℝ := (Fintype.card (I → U) : ℝ)
  set H := 𝔼 x, rowEntropy V i x
  have hjen' : M * ∑ x, gx x * Real.binEntropy (θ x) ≤
      M * (g * N * Real.binEntropy (min (ε / g) (1 / 2))) := by
    refine mul_le_mul_of_nonneg_left (hjen.trans ?_) hM0.le
    exact mul_le_mul_of_nonneg_left hmin (mul_nonneg hg.le hN.le)
  have key : g * M * Real.log 2 ≤ H * Real.log 2 + Real.log p +
      M * g * Real.binEntropy (min (ε / g) (1 / 2)) := by
    have : g * N * (M * Real.log 2) ≤ (H * Real.log 2 + Real.log p +
        M * g * Real.binEntropy (min (ε / g) (1 / 2))) * N := by nlinarith
    have h' : (g * M * Real.log 2) * N ≤ (H * Real.log 2 + Real.log p +
        M * g * Real.binEntropy (min (ε / g) (1 / 2))) * N := by linarith
    exact le_of_mul_le_mul_right h' hN
  have hlogb : Real.logb 2 p = Real.log p / Real.log 2 := rfl
  rw [hlogb]
  rw [show g * M * (1 - Real.binEntropy (min (ε / g) (1 / 2)) / Real.log 2) -
      Real.log p / Real.log 2 = (g * M * Real.log 2 - M * g * Real.binEntropy
        (min (ε / g) (1 / 2)) - Real.log p) / Real.log 2 by field_simp]
  rw [div_le_iff₀ hl2]
  linarith

end Transition

section OddTransitions

variable {p : ℕ} [NeZero p]

omit [NeZero p] in
/-- Omitting address `i` from `n + 1` uniform addresses leaves the lookup mean on `n`. -/
theorem expect_otherSum (b n : ℕ) (i : Fin (n + 1)) (F : ZMod p → ℝ) :
    (𝔼 w : ((Fin b → Bool) → Bool) × (Fin (n + 1) → Fin b → Bool),
      F (otherSum i w.1 w.2)) = lookupMean F b n := by
  have hs : ∀ (y : (Fin b → Bool) → Bool) (x : Fin (n + 1) → Fin b → Bool),
      (otherSum i y x : ZMod p) = ∑ k, if y (Fin.removeNth i x k) then 1 else 0 := by
    intro y x
    have h1 := add_sum_erase univ (fun j => if y (x j) then (1 : ZMod p) else 0) (mem_univ i)
    have h2 := Fin.sum_univ_succAbove (fun j => if y (x j) then (1 : ZMod p) else 0) i
    unfold otherSum
    simp only [Fin.removeNth]
    exact add_left_cancel (h1.trans h2)
  rw [lookupMean, ← univ_product_univ, expect_product, ← univ_product_univ, expect_product]
  refine expect_congr rfl fun y _ => ?_
  simp only [hs]
  rw [Fintype.expect_equiv (Fin.insertNthEquiv (fun _ => Fin b → Bool) i).symm
    (fun x => F (∑ k, if y (Fin.removeNth i x k) then 1 else 0))
    (fun z => F (∑ k, if y (z.2 k) then 1 else 0)) (fun x => rfl),
    ← univ_product_univ, expect_product]
  dsimp only
  exact Finset.expect_const (univ_nonempty (α := Fin b → Bool))
    (𝔼 j : Fin n → Fin b → Bool, F (∑ k, if y (j k) = true then 1 else 0))

/-- The alternating representative predicate `s ↦ (-1)^{s mod p}`. -/
def altSign (z : ZMod p) : ℝ := (-1) ^ z.val

/-- For odd `p`, the only nontransition of `altSign` is at `p - 1`. -/
theorem altSign_transition_iff (hp : p.Prime) (hodd : p ≠ 2) (z : ZMod p) :
    altSign z ≠ altSign (z + 1) ↔ z ≠ -1 := by
  obtain ⟨n, rfl⟩ : ∃ n, p = n + 1 := ⟨p - 1, (Nat.succ_pred_eq_of_pos hp.pos).symm⟩
  have hn : Even n := by
    rcases hp.eq_two_or_odd' with h | h
    · exact absurd h hodd
    · obtain ⟨k, hk⟩ := h
      exact ⟨k, by omega⟩
  constructor
  · intro h hz
    apply h
    rw [hz, neg_add_cancel, altSign, altSign, ZMod.val_neg_one, ZMod.val_zero, pow_zero]
    exact hn.neg_one_pow
  · intro hz
    have hlt : z.val + (1 : ZMod (n + 1)).val < n + 1 := by
      have hzv : z.val < n + 1 := ZMod.val_lt z
      have hz' : z.val ≠ n := by
        intro h
        apply hz
        rw [← ZMod.natCast_zmod_val z, h]
        have := ZMod.val_neg_one n
        rw [← ZMod.natCast_zmod_val (-1 : ZMod (n + 1)), this]
      have h1 : (1 : ZMod (n + 1)).val ≤ 1 := by
        have h := ZMod.val_natCast (n + 1) 1
        rw [Nat.cast_one] at h
        rw [h]; exact Nat.mod_le _ _
      omega
    unfold altSign
    rw [ZMod.val_add_of_lt hlt]
    have h1 : (1 : ZMod (n + 1)).val = 1 := by
      have := hp.one_lt
      have h := ZMod.val_natCast (n + 1) 1
      rw [Nat.cast_one] at h
      rw [h, Nat.mod_eq_of_lt (by omega)]
    rw [h1, pow_succ]
    intro h
    have h0 : ((-1 : ℝ) ^ z.val) ≠ 0 := pow_ne_zero _ (by norm_num)
    have : (-1 : ℝ) ^ z.val * 2 = 0 := by linarith
    exact h0 (by linarith)

/-- `𝔼_z [f(z) ≠ f(z+1)] = 1 - 1/p` for the alternating predicate and odd `p`. -/
theorem altSign_transition_mean (hp : p.Prime) (hodd : p ≠ 2) :
    (𝔼 z : ZMod p, if altSign z ≠ altSign (z + 1) then (1 : ℝ) else 0) = 1 - 1 / p := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  simp only [altSign_transition_iff hp hodd]
  rw [Fintype.expect_eq_sum_div_card, ZMod.card]
  have : ∑ z : ZMod p, (if z ≠ -1 then (1 : ℝ) else 0) = p - 1 := by
    have h := sum_ite_eq univ (-1 : ZMod p) (fun _ => (1 : ℝ))
    have h2 : ∑ z : ZMod p, (if z ≠ -1 then (1 : ℝ) else 0) =
        ∑ z : ZMod p, (1 : ℝ) - ∑ z : ZMod p, (if -1 = z then (1 : ℝ) else 0) := by
      rw [← sum_sub_distrib]
      refine sum_congr rfl fun z _ => ?_
      by_cases hz : z = -1
      · simp [hz]
      · simp [hz, Ne.symm hz]
    rw [h2, h, sum_const, card_univ, ZMod.card]
    simp
  rw [this]
  field_simp

theorem sum_range_neg_one_pow_even (m : ℕ) : ∑ k ∈ range (2 * m), (-1 : ℝ) ^ k = 0 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show 2 * (m + 1) = 2 * m + 1 + 1 by ring, sum_range_succ, sum_range_succ, ih, pow_succ,
      pow_mul]
    norm_num

/-- For odd `p` the alternating predicate has mean `μ = 1/p`. -/
theorem altSign_mean (hp : p.Prime) (hodd : p ≠ 2) : (𝔼 z : ZMod p, altSign z) = 1 / p := by
  obtain ⟨n, rfl⟩ : ∃ n, p = n + 1 := ⟨p - 1, (Nat.succ_pred_eq_of_pos hp.pos).symm⟩
  obtain ⟨m, hm⟩ : Even n := by
    rcases hp.eq_two_or_odd' with h | h
    · exact absurd h hodd
    · obtain ⟨k, hk⟩ := h
      exact ⟨k, by omega⟩
  rw [Fintype.expect_eq_sum_div_card, ZMod.card]
  have : ∑ z : ZMod (n + 1), altSign z = 1 := by
    change ∑ z : Fin (n + 1), (-1 : ℝ) ^ (z : ℕ) = 1
    rw [Fin.sum_univ_eq_sum_range (fun k => (-1 : ℝ) ^ k), sum_range_succ, hm, ← two_mul,
      sum_range_neg_one_pow_even, pow_mul]
    norm_num
  rw [this]

/-- **Transition probability for the alternating predicate.** For odd `p` and any choice of
the omitted address, `g = Pr[f(U_i) ≠ f(U_i + 1)] → 1 - 1/p` on the block schedule. -/
theorem altSign_transition_tendsto (hp : p.Prime) (hodd : p ≠ 2)
    (i : ∀ b, Fin (lookupBlocks b - 1 + 1)) :
    Filter.Tendsto (fun b => 𝔼 w : ((Fin b → Bool) → Bool) × (Fin (lookupBlocks b - 1 + 1) →
        Fin b → Bool), if altSign (otherSum (i b) w.1 w.2 : ZMod p) ≠
          altSign (otherSum (i b) w.1 w.2 + 1 : ZMod p) then (1 : ℝ) else 0)
      Filter.atTop (nhds (1 - 1 / p)) := by
  have h := lookupMean_tendsto_of_blocks
    (fun z : ZMod p => if altSign z ≠ altSign (z + 1) then (1 : ℝ) else 0)
    ((Filter.tendsto_sub_atTop_nat 1).comp lookupBlocks_tendsto)
  rw [altSign_transition_mean hp hodd] at h
  refine h.congr fun b => ?_
  exact (expect_otherSum (p := p) b (lookupBlocks b - 1) (i b)
    (fun z : ZMod p => if altSign z ≠ altSign (z + 1) then (1 : ℝ) else 0)).symm

end OddTransitions

end

end PrimeLookup
