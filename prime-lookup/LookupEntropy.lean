module

public import LookupSharp

@[expose] public section

namespace PrimeLookup

open Finset
open scoped BigOperators Classical

noncomputable section

section Shannon

variable {Y R : Type*} [Fintype Y]

/-- Probability of the value `r` for `f` under the uniform law on `Y`. -/
def lawProb (f : Y → R) (r : R) : ℝ :=
  ((univ.filter fun y => f y = r).card : ℝ) / Fintype.card Y

/-- Binary Shannon entropy of the law of `f` under the uniform law on `Y`. -/
def shannon (f : Y → R) : ℝ :=
  (∑ r ∈ univ.image f, Real.negMulLog (lawProb f r)) / Real.log 2

private theorem negMulLog_le {x n : ℝ} (hx : 0 < x) (hn : 0 < n) :
    Real.negMulLog x ≤ x * Real.log n + (1 / n - x) := by
  have h := Real.log_le_sub_one_of_pos (show 0 < (n * x)⁻¹ by positivity)
  rw [Real.log_inv, Real.log_mul hn.ne' hx.ne'] at h
  have h2 := mul_le_mul_of_nonneg_left h hx.le
  have e : x * ((n * x)⁻¹ - 1) = 1 / n - x := by field_simp
  have e' : x * -(Real.log n + Real.log x) = -(x * Real.log n) - x * Real.log x := by ring
  rw [e, e'] at h2
  rw [Real.negMulLog]
  linarith

/-- Entropy is at most the binary logarithm of the support size. -/
theorem shannon_le_logb_card (f : Y → R) :
    shannon f ≤ Real.logb 2 (univ.image f).card := by
  rcases isEmpty_or_nonempty Y with hY | hY
  · simp [shannon, Finset.univ_eq_empty]
  have hS : 0 < ((univ.image f).card : ℝ) := by
    exact_mod_cast card_pos.mpr (univ_nonempty.image f)
  have hY' : 0 < (Fintype.card Y : ℝ) := by exact_mod_cast Fintype.card_pos
  have hpos : ∀ r ∈ univ.image f, 0 < lawProb f r := by
    intro r hr
    obtain ⟨y, -, rfl⟩ := mem_image.mp hr
    exact div_pos (by exact_mod_cast card_pos.mpr ⟨y, by simp⟩) hY'
  have hsum : ∑ r ∈ univ.image f, lawProb f r = 1 := by
    unfold lawProb
    rw [← sum_div, ← Nat.cast_sum, ← card_eq_sum_card_image f univ, card_univ, div_self hY'.ne']
  have h : ∑ r ∈ univ.image f, Real.negMulLog (lawProb f r) ≤
      Real.log (univ.image f).card := by
    calc _ ≤ ∑ r ∈ univ.image f, (lawProb f r * Real.log (univ.image f).card +
            (1 / ((univ.image f).card : ℝ) - lawProb f r)) :=
          sum_le_sum fun r hr => negMulLog_le (hpos r hr) hS
      _ = Real.log (univ.image f).card := by
          rw [sum_add_distrib, ← sum_mul, sum_sub_distrib, hsum, sum_const, nsmul_eq_mul]
          field_simp
          ring
  unfold shannon Real.logb
  exact div_le_div_of_nonneg_right h (Real.log_pos one_lt_two).le

end Shannon

section Constant

/-- The paper's `K_r = max_{a ≥ 1} a 2^{-(a-1)/r}`. -/
def lookupK (r : ℕ) : ℝ :=
  ⨆ a : ℕ+, ((a : ℕ) : ℝ) * (2 : ℝ) ^ (-(((a : ℕ) : ℝ) - 1) / (r : ℝ))

theorem lookupK_term_eq (r n : ℕ) (hn : 1 ≤ n) :
    (n : ℝ) * (2 : ℝ) ^ (-((n : ℝ) - 1) / (r : ℝ)) =
      (n : ℝ) * (1 / (2 : ℝ) ^ (n - 1)) ^ (1 / (r : ℝ)) := by
  congr 1
  rw [one_div, ← Real.rpow_natCast, ← Real.rpow_neg (by norm_num), ← Real.rpow_mul (by norm_num),
    Nat.cast_sub hn, Nat.cast_one]
  congr 1
  ring

theorem lookupK_bdd {r : ℕ} (hr : 1 ≤ r) : BddAbove (Set.range fun a : ℕ+ =>
    ((a : ℕ) : ℝ) * (2 : ℝ) ^ (-(((a : ℕ) : ℝ) - 1) / (r : ℝ))) := by
  refine ⟨r, ?_⟩
  rintro _ ⟨a, rfl⟩
  dsimp only
  rw [lookupK_term_eq r a a.pos]
  exact arity_root_le hr a

theorem one_le_lookupK {r : ℕ} (hr : 1 ≤ r) : 1 ≤ lookupK r := by
  have h := le_ciSup (lookupK_bdd hr) (1 : ℕ+)
  have e : (((1 : ℕ+) : ℕ) : ℝ) * (2 : ℝ) ^ (-((((1 : ℕ+) : ℕ) : ℝ) - 1) / (r : ℝ)) = 1 := by
    simp
  rw [e] at h
  exact h

theorem lookupK_le {r : ℕ} (hr : 1 ≤ r) : lookupK r ≤ r :=
  ciSup_le fun a => by
    rw [lookupK_term_eq r a a.pos]
    exact arity_root_le hr a

/-- Every arity term, in the form used by the moment estimate. -/
theorem lookupK_term_le {r : ℕ} (hr : 1 ≤ r) (n : ℕ) :
    (n : ℝ) * (1 / (2 : ℝ) ^ (n - 1)) ^ (1 / (r : ℝ)) ≤ lookupK r := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have := one_le_lookupK hr
    simp only [Nat.cast_zero, zero_mul]
    linarith
  · rw [← lookupK_term_eq r n hn]
    exact le_ciSup (lookupK_bdd hr) (⟨n, hn⟩ : ℕ+)

variable {Ω I E : Type*} [Fintype Ω] [Fintype E]

theorem liveMoment_eq_expect (r : ℕ) (live : E → I → Ω → Prop) (i : I) :
    liveMoment r live i = 𝔼 x, (liveCount live i x : ℝ) ^ r := by
  rw [liveMoment, Fintype.expect_eq_sum_div_card]

variable [Fintype I]

/-- First assertion of Lemma 4 with the sharp constant `K_r`. -/
theorem sum_liveMoment_le_K {r : ℕ} (hr : 1 ≤ r) (A : E → Finset I)
    (live : E → I → Ω → Prop)
    (hoff : ∀ e i, i ∉ A e → ∀ x, ¬ live e i x)
    (hprob : ∀ e i, i ∈ A e → enableProb (live e i) ≤ 1 / (2 : ℝ) ^ ((A e).card - 1)) :
    ∑ i, liveMoment r live i ^ (1 / (r : ℝ)) ≤ lookupK r * Fintype.card E := by
  refine (sum_le_sum fun i _ => liveMoment_root_le hr live i).trans ?_
  rw [sum_comm]
  have hwire (e : E) : ∑ i, enableProb (live e i) ^ (1 / (r : ℝ)) ≤ lookupK r := by
    rw [← sum_subset (subset_univ (A e)) (by
      intro i _ hi
      simp [enableProb, hoff e i hi, Real.zero_rpow (by positivity : (r : ℝ)⁻¹ ≠ 0)])]
    refine (sum_le_sum fun i hi => Real.rpow_le_rpow (by unfold enableProb; positivity)
      (hprob e i hi) (by positivity : 0 ≤ 1 / (r : ℝ))).trans ?_
    rw [sum_const, nsmul_eq_mul]
    exact lookupK_term_le hr _
  simpa only [sum_const, card_univ, nsmul_eq_mul, mul_comm] using
    sum_le_sum (s := univ) fun e _ => hwire e

end Constant

/-- The physical second layer with the paper's `κ₂ = log₂ q`: thresholds need
`q ≥ 3`, symmetric gates `q ≥ 4`, group gates `q` at least the group order. A
`skip` is a bottom wire used directly above layer two. -/
inductive LowerGate (q : ℕ) : {J : Type} → [Fintype J] → ((J → Bool) → Bool) → Prop where
  | threshold {J : Type} [Fintype J] (w : J → ℝ) (t : ℝ) (h : 3 ≤ q) :
      LowerGate q (thresholdGate w t)
  | symmetric {J : Type} [Fintype J] (test : ℕ → Bool) (h : 4 ≤ q) :
      LowerGate q (symmetricGate (J := J) test)
  | group {J A : Type} [Fintype J] [Fintype A] [AddCommGroup A]
      (w : J → A) (b : A) (S : Set A) (h : Fintype.card A ≤ q) :
      LowerGate q (groupGate w b S)
  | skip (h : 1 ≤ q) : LowerGate q (fun x : Unit → Bool => x ())

theorem LowerGate.one_le {J : Type} [Fintype J] {q : ℕ} {F : (J → Bool) → Bool}
    (h : LowerGate q F) : 1 ≤ q := by
  cases h with
  | threshold w t h => omega
  | symmetric test h => omega
  | @group J A _ _ _ w b S h => exact (Fintype.card_pos (α := A)).trans_le h
  | skip h => exact h

theorem LowerGate.budget {J : Type} [Fintype J] {q : ℕ} {F : (J → Bool) → Bool}
    (h : LowerGate q F) : GateBudget q F := by
  cases h with
  | threshold w t h => exact gateBudget_threshold w t h
  | symmetric test h => exact gateBudget_symmetric test h
  | group w b S h => exact gateBudget_group w b S h
  | skip h => exact gateBudget_skip h

theorem LowerSignal.lowerGate {J : Type} [Fintype J] {q : ℕ} {F : (J → Bool) → Bool}
    (h : LowerSignal q F) (hq : 4 ≤ q) : LowerGate q F := by
  cases h with
  | threshold w t => exact .threshold w t (by omega)
  | symmetric test => exact .symmetric test hq
  | group w b S h => exact .group w b S h
  | skip => exact .skip (by omega)

/-- `A = E log₂ p` in Lemma 4. -/
def lookupA (p e : ℕ) : ℝ := (e : ℝ) * Real.logb 2 p

/-- `C = 1 + κ₂ + A` in Lemma 4, with `κ₂ = log₂ q`. -/
def lookupC (p e q : ℕ) : ℝ := 1 + Real.logb 2 q + lookupA p e

theorem lookupR_mono {m m' : ℕ} (h : m ≤ m') (d : ℕ) : lookupR m d ≤ lookupR m' d :=
  sum_le_sum fun k _ => Nat.choose_le_choose k h

section Rows

variable {I U : Type*} [DecidableEq I] [Fintype U] [DecidableEq U]

/-- `H(V_i ∣ X_{-i} = x_{-i})` in bits: the entropy of the row of answers over
all values of address `i`, for a uniform table. The coordinate `x i` is not read. -/
def rowEntropy (V : (U → Bool) → (I → U) → ℝ) (i : I) (x : I → U) : ℝ :=
  shannon fun y u => V y (Function.update x i u)

theorem rowEntropy_le (V : (U → Bool) → (I → U) → ℝ) (i : I) (x : I → U) :
    rowEntropy V i x ≤ Real.logb 2 (lookupRowCount V i x) := by
  unfold rowEntropy lookupRowCount
  convert shannon_le_logb_card (fun y u => V y (Function.update x i u))

end Rows

section Physical

variable {I G ι : Type} {J : G → Type} [Fintype I] [DecidableEq I] [Fintype G]
  [∀ g, Fintype (J g)] {b p e q r : ℕ} {es : List ℕ+}

/-- `physicalRows` from the per-gate budgets alone. -/
theorem physicalRowsBudget (hq : 1 ≤ q) (W : (Σ g, J g) → BottomWire I b)
    (F : ∀ g, (J g → Bool) → Bool) (hF : ∀ g, GateBudget q (F g))
    (test : ZMod (p ^ e) → ℝ) (wt : ι → ℤ) (S : Finset ι) (c : ℤ)
    (f : ι → (G → Bool) → Bool) (hf : ∀ j ∈ S, UpperSignal p G es (f j))
    (i : I) (x : I → Fin b → Bool) :
    RowPresentation p e es (Real.log (↑(2 * q) : ℝ))
      (liveCount (fun j => (W j).live) i x) (physicalOutput W F test wt S c f) i x := by
  let L := BottomWire.liveSet W i x
  let bot := fun y u j => (W j).eval y (Function.update x i u)
  obtain ⟨α, β, K, iα, iβ, iK, proj, decode, hm, hK, rows⟩ :=
    lowerRows hq L bot (BottomWire.known W i x) (by
      intro y
      obtain ⟨k, v, hv⟩ := BottomWire.rows W i x y
      refine ⟨k, v, ?_⟩
      intro u j
      unfold bot L
      rw [hv u j]
      by_cases hj : j ∈ BottomWire.liveSet W i x <;> simp [hj])
      F hF
  refine RowPresentation.intro test wt S c (fun j z => f j (fun g => z (proj g)))
    (fun j hj => (hf j hj).relabel proj) decode ?_ hm ?_
  · intro y
    obtain ⟨k, w, hw⟩ := rows y
    refine ⟨k, w, ?_⟩
    funext u
    have he := funext (hw u)
    change (fun g => F g (fun a => (W ⟨g, a⟩).eval y (Function.update x i u))) = _ at he
    unfold physicalOutput upperRow
    rw [he]
  · obtain ⟨k, _, _⟩ := rows (fun _ => false)
    have hpos : 0 < Fintype.card K := Fintype.card_pos_iff.mpr ⟨k⟩
    rw [← mul_pow] at hK
    have hlog := Real.log_le_log (by exact_mod_cast hpos : (0 : ℝ) < Fintype.card K)
      (Nat.cast_le.mpr hK)
    rw [Nat.cast_pow, Real.log_pow, mul_comm] at hlog
    exact hlog

/-- The pointwise description cost of Lemma 4, in bits, before averaging. -/
theorem physicalRowCount_logb (hp : p.Prime) (hq : 1 ≤ q) (W : (Σ g, J g) → BottomWire I b)
    (F : ∀ g, (J g → Bool) → Bool) (hF : ∀ g, GateBudget q (F g))
    (test : ZMod (p ^ e) → ℝ) (wt : ι → ℤ) (S : Finset ι) (c : ℤ)
    (f : ι → (G → Bool) → Bool) (hf : ∀ j ∈ S, UpperSignal p G es (f j))
    (i : I) (x : I → Fin b → Bool) :
    Real.logb 2 (lookupRowCount (physicalOutput W F test wt S c f) i x) ≤
      (1 + Real.logb 2 q) * (liveCount (fun j => (W j).live) i x : ℝ) +
        Real.logb 2 p * ∑ s : Fin e,
          (lookupR (liveCount (fun j => (W j).live) i x) (lookupDegree p es s) : ℝ) := by
  have hpres := physicalRowsBudget (p := p) (e := e) hq W F hF test wt S c f hf i x
  generalize liveCount (fun j => (W j).live) i x = m at hpres ⊢
  generalize physicalOutput W F test wt S c f = V at hpres ⊢
  cases hpres with
  | @intro α β ι' K _ _ g w S' c' f' hf' known hrows hm hK =>
    let n := ∑ s : Fin e, lookupR (Fintype.card α) (lookupDegree p es s)
    have hpos : 0 < (lookupRowCount V i x : ℝ) := by
      exact_mod_cast card_pos.mpr (univ_nonempty.image (fun y a => V y (Function.update x i a)))
    have hbound : (lookupRowCount V i x : ℝ) ≤ Fintype.card K * (p : ℝ) ^ n := by
      exact_mod_cast lookupRowCount_upper hp g w S' c' f' hf' known V i x hrows
    have hmul := hpos.trans_le hbound
    have hk : (Fintype.card K : ℝ) ≠ 0 := left_ne_zero_of_mul hmul.ne'
    have hpow : (p : ℝ) ^ n ≠ 0 := right_ne_zero_of_mul hmul.ne'
    have hlog := Real.log_le_log hpos hbound
    rw [Real.log_mul hk hpow, Real.log_pow] at hlog
    have hn : (n : ℝ) ≤ ∑ s : Fin e, (lookupR m (lookupDegree p es s) : ℝ) := by
      have : n ≤ ∑ s : Fin e, lookupR m (lookupDegree p es s) :=
        sum_le_sum fun s _ => lookupR_mono hm _
      exact_mod_cast this
    have hlp : 0 ≤ Real.log p := Real.log_natCast_nonneg p
    have h2 : 0 < Real.log 2 := Real.log_pos one_lt_two
    have hq' : (0 : ℝ) < q := by exact_mod_cast hq
    have hl2q : Real.log (↑(2 * q) : ℝ) = Real.log 2 + Real.log q := by
      rw [Nat.cast_mul, Nat.cast_ofNat, Real.log_mul (by norm_num) hq'.ne']
    rw [hl2q] at hK
    have key : Real.log (lookupRowCount V i x) ≤ (Real.log 2 + Real.log q) * m +
        Real.log p * ∑ s : Fin e, (lookupR m (lookupDegree p es s) : ℝ) := by
      have := mul_le_mul_of_nonneg_right hn hlp
      linarith
    unfold Real.logb
    rw [div_le_iff₀ h2]
    refine key.trans (le_of_eq ?_)
    field_simp

/-- The second inequality of Lemma 4, pointwise in the live count. -/
theorem rowCost_le (hq : 1 ≤ q) (hr : 1 ≤ r) (hd : lookupDegree p es (e - 1) ≤ r) (m : ℕ) :
    (1 + Real.logb 2 q) * (m : ℝ) +
        Real.logb 2 p * ∑ s : Fin e, (lookupR m (lookupDegree p es s) : ℝ) ≤
      lookupA p e + lookupC p e q * (m : ℝ) ^ r := by
  have hκ : 0 ≤ Real.logb 2 q := Real.logb_nonneg one_lt_two (by exact_mod_cast hq)
  have hlp : 0 ≤ Real.logb 2 p := by
    rcases Nat.eq_zero_or_pos p with rfl | h
    · simp
    · exact Real.logb_nonneg one_lt_two (by exact_mod_cast h)
  have hm : (m : ℝ) ≤ (m : ℝ) ^ r := by exact_mod_cast Nat.le_self_pow (by omega : r ≠ 0) m
  have hs : ∑ s : Fin e, (lookupR m (lookupDegree p es s) : ℝ) ≤ e * (1 + (m : ℝ) ^ r) := by
    calc _ ≤ ∑ _s : Fin e, (1 + (m : ℝ) ^ r) := by
          apply sum_le_sum
          intro s _
          have hs : lookupDegree p es s ≤ r :=
            (Nat.sub_le_sub_right (Nat.add_le_add_left
              (Nat.mul_le_mul_right (upperL p es) (show s.val ≤ e - 1 by omega)) _) 1).trans hd
          exact_mod_cast lookupR_le (m := m) hs
      _ = _ := by simp; ring
  have h1 := mul_le_mul_of_nonneg_left hm (by linarith : 0 ≤ 1 + Real.logb 2 q)
  have h2 := mul_le_mul_of_nonneg_left hs hlp
  unfold lookupC lookupA
  linarith

private theorem lemma4_aux (hp : p.Prime) (hq : 1 ≤ q) (hr : 1 ≤ r)
    (hd : lookupDegree p es (e - 1) ≤ r)
    (W : (Σ g, J g) → BottomWire I b) (F : ∀ g, (J g → Bool) → Bool)
    (hF : ∀ g, GateBudget q (F g)) (test : ZMod (p ^ e) → ℝ)
    (wt : ι → ℤ) (S : Finset ι) (c : ℤ) (f : ι → (G → Bool) → Bool)
    (hf : ∀ j ∈ S, UpperSignal p G es (f j)) :
    (∑ i, (𝔼 x, (liveCount (fun j => (W j).live) i x : ℝ) ^ r) ^ (1 / (r : ℝ)) ≤
      lookupK r * Fintype.card (Σ g, J g)) ∧
    ∀ i, (𝔼 x, rowEntropy (physicalOutput W F test wt S c f) i x) ≤
        (1 + Real.logb 2 q) * (𝔼 x, (liveCount (fun j => (W j).live) i x : ℝ)) +
          Real.logb 2 p * ∑ s : Fin e, 𝔼 x,
            (lookupR (liveCount (fun j => (W j).live) i x) (lookupDegree p es s) : ℝ) ∧
      (1 + Real.logb 2 q) * (𝔼 x, (liveCount (fun j => (W j).live) i x : ℝ)) +
          Real.logb 2 p * ∑ s : Fin e, 𝔼 x,
            (lookupR (liveCount (fun j => (W j).live) i x) (lookupDegree p es s) : ℝ) ≤
        lookupA p e + lookupC p e q *
          𝔼 x, (liveCount (fun j => (W j).live) i x : ℝ) ^ r := by
  constructor
  · have h := sum_liveMoment_le_K hr (fun j => (W j).A) (fun j => (W j).live)
      (BottomWire.hoff W) (BottomWire.hprob W)
    simpa only [liveMoment_eq_expect] using h
  intro i
  have e1 : (1 + Real.logb 2 q) * (𝔼 x, (liveCount (fun j => (W j).live) i x : ℝ)) +
      Real.logb 2 p * ∑ s : Fin e, 𝔼 x,
        (lookupR (liveCount (fun j => (W j).live) i x) (lookupDegree p es s) : ℝ) =
      𝔼 x, ((1 + Real.logb 2 q) * (liveCount (fun j => (W j).live) i x : ℝ) +
        Real.logb 2 p * ∑ s : Fin e,
          (lookupR (liveCount (fun j => (W j).live) i x) (lookupDegree p es s) : ℝ)) := by
    rw [expect_add_distrib, ← mul_expect, ← mul_expect, expect_sum_comm]
  have e2 : lookupA p e + lookupC p e q *
      (𝔼 x, (liveCount (fun j => (W j).live) i x : ℝ) ^ r) =
      𝔼 x : I → Fin b → Bool, (lookupA p e + lookupC p e q *
        (liveCount (fun j => (W j).live) i x : ℝ) ^ r) := by
    rw [expect_add_distrib, Fintype.expect_const, ← mul_expect]
  rw [e1, e2]
  exact ⟨expect_le_expect fun x _ => (rowEntropy_le _ i x).trans
      (physicalRowCount_logb hp hq W F hF test wt S c f hf i x),
    expect_le_expect fun x _ => rowCost_le hq hr hd _⟩

/-- **Lemma 4.** With `m_i(x)` the number of bottom-output wires live for address `i`
at the outside assignment `x`, `κ₂ = log₂ q`, `A = E log₂ p` and `C = 1 + κ₂ + A`:
the `r`-norms of the `m_i` sum to at most `K_r W₁₂`, and the conditional entropy
(in bits) of the output row of address `i` is at most
`(1+κ₂) 𝔼 m_i + (log₂ p) ∑_{s<E} 𝔼 R(m_i, D_s) ≤ A + C ‖m_i‖_r^r`. -/
theorem lemma4 (hp : p.Prime) (hr : 1 ≤ r) (hd : lookupDegree p es (e - 1) ≤ r)
    (W : (Σ g, J g) → BottomWire I b) (F : ∀ g, (J g → Bool) → Bool)
    (hF : ∀ g, LowerGate q (F g)) (test : ZMod (p ^ e) → ℝ)
    (wt : ι → ℤ) (S : Finset ι) (c : ℤ) (f : ι → (G → Bool) → Bool)
    (hf : ∀ j ∈ S, UpperSignal p G es (f j)) :
    (∑ i, (𝔼 x, (liveCount (fun j => (W j).live) i x : ℝ) ^ r) ^ (1 / (r : ℝ)) ≤
      lookupK r * Fintype.card (Σ g, J g)) ∧
    ∀ i, (𝔼 x, rowEntropy (physicalOutput W F test wt S c f) i x) ≤
        (1 + Real.logb 2 q) * (𝔼 x, (liveCount (fun j => (W j).live) i x : ℝ)) +
          Real.logb 2 p * ∑ s : Fin e, 𝔼 x,
            (lookupR (liveCount (fun j => (W j).live) i x) (lookupDegree p es s) : ℝ) ∧
      (1 + Real.logb 2 q) * (𝔼 x, (liveCount (fun j => (W j).live) i x : ℝ)) +
          Real.logb 2 p * ∑ s : Fin e, 𝔼 x,
            (lookupR (liveCount (fun j => (W j).live) i x) (lookupDegree p es s) : ℝ) ≤
        lookupA p e + lookupC p e q *
          𝔼 x, (liveCount (fun j => (W j).live) i x : ℝ) ^ r := by
  rcases Nat.eq_zero_or_pos q with rfl | hq
  · have h := lemma4_aux (q := 1) hp le_rfl hr hd W F
      (fun g => absurd (hF g).one_le (by norm_num)) test wt S c f hf
    simpa only [lookupC, Nat.cast_zero, Nat.cast_one, Real.logb_zero, Real.logb_one] using h
  · exact lemma4_aux hp hq hr hd W F (fun g => (hF g).budget) test wt S c f hf

private theorem lemma5_aux [NeZero p] {t : ℕ} (hp : p.Prime) (hq : 1 ≤ q) (hr : 1 ≤ r)
    (hd : lookupDegree p es (e - 1) ≤ r) (ht : t ≤ Fintype.card I)
    (W : (Σ g, J g) → BottomWire I b) (F : ∀ g, (J g → Bool) → Bool)
    (hF : ∀ g, GateBudget q (F g)) (test : ZMod (p ^ e) → ℝ) (htest : ∀ z, |test z| = 1)
    (wt : ι → ℤ) (S : Finset ι) (c : ℤ) (f : ι → (G → Bool) → Bool)
    (hf : ∀ j ∈ S, UpperSignal p G es (f j))
    (target : ZMod p → ℝ) (htarget : ∀ z, |target z| = 1) {δ : ℝ}
    (herr : (𝔼 w : ((Fin b → Bool) → Bool) × (I → Fin b → Bool),
      if target (∑ i, if w.1 (w.2 i) then (1 : ZMod p) else 0) =
        physicalOutput W F test wt S c f w.1 w.2 then (0 : ℝ) else 1) ≤ 1/2 - δ) :
    2 * δ ≤ ‖lookupStep^[t] target‖ +
      (∑ j ∈ range t, ‖lookupGradient (lookupStep^[j] target)‖) *
        Real.sqrt (2 * Real.log 2 / (2 : ℝ) ^ b * (1 + lookupA p e + lookupC p e q *
          (lookupK r * Fintype.card (Σ g, J g) / (↑(Fintype.card I - t + 1) : ℝ)) ^ r)) := by
  let live := fun (j : Σ g, J g) => (W j).live
  let V := physicalOutput W F test wt S c f
  have hv : ∀ y x, |V y x| = 1 := fun _ _ => htest _
  let X := lookupK r * Fintype.card (Σ g, J g) / (↑(Fintype.card I - t + 1) : ℝ)
  obtain ⟨s, hs, hcheap⟩ := exists_cheap_subset
    (fun i => liveMoment r live i ^ (1 / (r : ℝ)))
    (fun i => Real.rpow_nonneg (liveMoment_nonneg r live i) _)
    (sum_liveMoment_le_K hr (fun j => (W j).A) live (BottomWire.hoff W) (BottomWire.hprob W)) ht
  have hmom : ∀ i ∈ s, liveMoment r live i ≤ X ^ r := by
    intro i hi
    have hpow := pow_le_pow_left₀ (Real.rpow_nonneg (liveMoment_nonneg r live i) _)
      (hcheap i hi) r
    rwa [one_div (r : ℝ), Real.rpow_inv_natCast_pow (liveMoment_nonneg r live i) (by omega)]
      at hpow
  have h2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hC : 0 ≤ lookupC p e q := by
    have hκ : 0 ≤ Real.logb 2 q := Real.logb_nonneg one_lt_two (by exact_mod_cast hq)
    have hlp : 0 ≤ Real.logb 2 p :=
      Real.logb_nonneg one_lt_two (by exact_mod_cast hp.one_lt.le)
    unfold lookupC lookupA
    positivity
  have hlen : s.toList.length = t := s.length_toList.trans hs
  have hdis : ∀ i ∈ s.toList, i ∉ sᶜ.toList := by
    intro i hi
    exact fun hj => (mem_compl.mp (mem_toList.mp hj)) (mem_toList.mp hi)
  have hrow : ∀ i ∈ s.toList, lookupRow id V i ≤
      Real.sqrt (2 * Real.log 2 / (2 : ℝ) ^ b * (1 + lookupA p e + lookupC p e q * X ^ r)) := by
    intro i hi
    have hH : (𝔼 x, Real.log (lookupRowCount V i x)) ≤
        Real.log 2 * (lookupA p e + lookupC p e q * X ^ r) := by
      have hpt : ∀ x, Real.log (lookupRowCount V i x) ≤
          Real.log 2 * (lookupA p e + lookupC p e q * (liveCount live i x : ℝ) ^ r) := by
        intro x
        have h := (physicalRowCount_logb hp hq W F hF test wt S c f hf i x).trans
          (rowCost_le hq hr hd _)
        have e : Real.log (lookupRowCount V i x) =
            Real.log 2 * Real.logb 2 (lookupRowCount V i x) := by
          unfold Real.logb
          field_simp
        rw [e]
        exact mul_le_mul_of_nonneg_left h h2.le
      refine (expect_le_expect fun x _ => hpt x).trans ?_
      rw [← mul_expect, expect_add_distrib, Fintype.expect_const, ← mul_expect,
        ← liveMoment_eq_expect]
      exact mul_le_mul_of_nonneg_left (add_le_add le_rfl
        (mul_le_mul_of_nonneg_left (hmom i (mem_toList.mp hi)) hC)) h2.le
    refine (lookupRow_le_of_mean_log V hv i hH).trans (le_of_eq ?_)
    congr 1
    simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Nat.cast_pow,
      Nat.cast_ofNat]
    ring
  have h := lookupAdvantage_le target htarget sᶜ.toList s.toList s.nodup_toList hdis id V hv hrow
    (by simpa only [lookupSum_partition, id_eq, Function.comp_apply] using herr)
  rw [hlen] at h
  exact h

/-- **Lemma 5.** For every `t ≤ B`, uniform agreement at least `1/2 + δ` implies
`2δ ≤ ‖P^t f‖_∞ + J_t √((2 ln 2 / M)(1 + A + C (K_r W₁₂ / (B - t + 1))^r))`,
with `J_t = ∑_{j<t} ‖Δ P^j f‖_∞ / 2`, `M = 2^b`, `A = E log₂ p`, `C = 1 + κ₂ + A`. -/
theorem lemma5 [NeZero p] {t : ℕ} (hp : p.Prime) (hr : 1 ≤ r)
    (hd : lookupDegree p es (e - 1) ≤ r) (ht : t ≤ Fintype.card I)
    (W : (Σ g, J g) → BottomWire I b) (F : ∀ g, (J g → Bool) → Bool)
    (hF : ∀ g, LowerGate q (F g)) (test : ZMod (p ^ e) → ℝ) (htest : ∀ z, |test z| = 1)
    (wt : ι → ℤ) (S : Finset ι) (c : ℤ) (f : ι → (G → Bool) → Bool)
    (hf : ∀ j ∈ S, UpperSignal p G es (f j))
    (target : ZMod p → ℝ) (htarget : ∀ z, |target z| = 1) {δ : ℝ}
    (herr : (𝔼 w : ((Fin b → Bool) → Bool) × (I → Fin b → Bool),
      if target (∑ i, if w.1 (w.2 i) then (1 : ZMod p) else 0) =
        physicalOutput W F test wt S c f w.1 w.2 then (0 : ℝ) else 1) ≤ 1/2 - δ) :
    2 * δ ≤ ‖lookupStep^[t] target‖ +
      (∑ j ∈ range t, ‖lookupGradient (lookupStep^[j] target)‖) *
        Real.sqrt (2 * Real.log 2 / (2 : ℝ) ^ b * (1 + lookupA p e + lookupC p e q *
          (lookupK r * Fintype.card (Σ g, J g) / (↑(Fintype.card I - t + 1) : ℝ)) ^ r)) := by
  rcases Nat.eq_zero_or_pos q with rfl | hq
  · have h := lemma5_aux (q := 1) hp le_rfl hr hd ht W F
      (fun g => absurd (hF g).one_le (by norm_num)) test htest wt S c f hf target htarget herr
    simpa only [lookupC, Nat.cast_zero, Nat.cast_one, Real.logb_zero, Real.logb_one] using h
  · exact lemma5_aux hp hq hr hd ht W F (fun g => (hF g).budget) test htest wt S c f hf
      target htarget herr

end Physical

end

end PrimeLookup
