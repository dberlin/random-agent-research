module

public import ClockTheorem1

@[expose] public section

/-! Corollary of Theorem 1 (paper, end of the Theorem 1 paragraph): for polynomially bounded
integer scores and `k = O(log L / log log L)` comparisons the product `B` of the score widths is
polynomial in `L`, hence so is the bit cost of `ctables`; for bounded integer scores one can take
`k = O(log L)`.

Lean's score bound is `scoreBound (frac f a) i` (the bound `U_i` on the cleared integer score),
its width is `widths f a i = Nat.log 2 U_i`, the paper's `b_i` is `widths f a i + 2`, and
`PanelCost.size (widths f a) = ∏ i, (widths f a i + 2)` is the paper's `B`. -/
namespace ThresholdCounting
open Counted Finset ProductPanel

/-- `ℓ + 1 ≤ 2 ^ (log ℓ + 1)`. -/
lemma succ_le_two_pow_log_succ (l : ℕ) : l + 1 ≤ 2 ^ (Nat.log 2 l + 1) :=
  Nat.lt_pow_succ_log_self (by decide) l

/-- The width of a number at most `L ^ c` is at most `c (log L + 1)`. -/
lemma log_le_of_le_pow {U L c : ℕ} (hU : U ≤ L ^ c) : Nat.log 2 U ≤ c * (Nat.log 2 L + 1) := by
  rcases Nat.eq_zero_or_pos U with h0 | hpos
  · simp [h0]
  rcases Nat.eq_zero_or_pos c with hc | hc
  · subst hc
    have : Nat.log 2 U ≤ Nat.log 2 1 := Nat.log_mono_right (by simpa using hU)
    simpa using this
  have h1 : L < 2 ^ (Nat.log 2 L + 1) := Nat.lt_pow_succ_log_self (by decide) L
  have h2 : U < 2 ^ (c * (Nat.log 2 L + 1)) := by
    calc U ≤ L ^ c := hU
      _ < (2 ^ (Nat.log 2 L + 1)) ^ c := Nat.pow_lt_pow_left h1 (by omega)
      _ = _ := by rw [← pow_mul, mul_comm]
  exact (Nat.log_lt_of_lt_pow (by omega) h2).le

/-- Arithmetic core of the corollary: `k` factors, each at most `c (log L + 1) + 2`, with
`k log log L ≤ c' log L` and `k ≤ L`, have product at most `L ^ ((c'+3) m + c')`, where
`m = log (2c+4) + 1`. -/
lemma prod_widths_le {K : Type} [Fintype K] (w : K → ℕ) (L c c' : ℕ) (hL : 2 ≤ L)
    (hkL : Fintype.card K ≤ L) (hw : ∀ i, w i ≤ c * (Nat.log 2 L + 1))
    (hk : Fintype.card K * Nat.log 2 (Nat.log 2 L) ≤ c' * Nat.log 2 L) :
    ∏ i, (w i + 2) ≤ L ^ ((c' + 3) * (Nat.log 2 (2 * c + 4) + 1) + c') := by
  set l := Nat.log 2 L with hl
  set lam := Nat.log 2 l with hlam
  set m := Nat.log 2 (2 * c + 4) + 1 with hm
  set k := Fintype.card K with hkdef
  have hl1 : 1 ≤ l := Nat.le_log_of_pow_le (by decide) (by simpa using hL)
  have h2l : 2 ^ l ≤ L := Nat.pow_log_le_self 2 (by omega)
  have hLl : L < 2 ^ (l + 1) := Nat.lt_pow_succ_log_self (by decide) L
  have hm2 : 2 * c + 4 ≤ 2 ^ m := (Nat.lt_pow_succ_log_self (by decide) _).le
  -- each factor
  have hfac : ∀ i, w i + 2 ≤ (2 * c + 4) * 2 ^ lam := by
    intro i
    have h1 := hw i
    have h2 : l + 1 ≤ 2 ^ (lam + 1) := succ_le_two_pow_log_succ l
    calc w i + 2 ≤ (c + 2) * (l + 1) := by nlinarith
      _ ≤ (c + 2) * 2 ^ (lam + 1) := Nat.mul_le_mul_left _ h2
      _ = (2 * c + 4) * 2 ^ lam := by rw [pow_succ]; ring
  -- the number of comparisons
  have hk3 : k ≤ c' * l + 3 := by
    rcases Nat.eq_zero_or_pos lam with h0 | hpos
    · have : l < 2 := by
        have := Nat.lt_pow_succ_log_self (b := 2) (by decide) l
        rw [← hlam, h0] at this; simpa using this
      have : L < 4 := by
        calc L < 2 ^ (l + 1) := hLl
          _ ≤ 2 ^ 2 := Nat.pow_le_pow_right (by decide) (by omega)
          _ = 4 := by norm_num
      omega
    · have : k ≤ k * lam := Nat.le_mul_of_pos_right _ hpos
      omega
  calc ∏ i, (w i + 2) ≤ ∏ _i : K, (2 * c + 4) * 2 ^ lam := prod_le_prod fun i _ => hfac i
    _ = ((2 * c + 4) * 2 ^ lam) ^ k := by rw [prod_const, card_univ]
    _ = (2 * c + 4) ^ k * 2 ^ (k * lam) := by rw [mul_pow, ← pow_mul, mul_comm lam]
    _ ≤ (2 ^ m) ^ (c' * l + 3) * 2 ^ (c' * l) :=
        Nat.mul_le_mul ((Nat.pow_le_pow_left hm2 _).trans
          (Nat.pow_le_pow_right (by positivity) hk3)) (Nat.pow_le_pow_right (by decide) hk)
    _ = (2 ^ l) ^ (m * c' + c') * 2 ^ (3 * m) := by
        simp only [← pow_mul, ← pow_add]; congr 1; ring
    _ ≤ L ^ (m * c' + c') * L ^ (3 * m) :=
        Nat.mul_le_mul (Nat.pow_le_pow_left h2l _) (Nat.pow_le_pow_left hL _)
    _ = L ^ ((c' + 3) * m + c') := by rw [← pow_add]; congr 1; ring

/-- Bounded scores: `k` factors, each at most `log c + 2`, with `k ≤ c' log L`, have product at
most `L ^ (m c')`, where `m = log (log c + 2) + 1`. -/
lemma prod_widths_le_bdd {K : Type} [Fintype K] (w : K → ℕ) (L c c' : ℕ) (hL : 2 ≤ L)
    (hw : ∀ i, w i ≤ Nat.log 2 c) (hk : Fintype.card K ≤ c' * Nat.log 2 L) :
    ∏ i, (w i + 2) ≤ L ^ ((Nat.log 2 (Nat.log 2 c + 2) + 1) * c') := by
  set m := Nat.log 2 (Nat.log 2 c + 2) + 1
  have hm : Nat.log 2 c + 2 ≤ 2 ^ m := (Nat.lt_pow_succ_log_self (by decide) _).le
  have h2l : 2 ^ Nat.log 2 L ≤ L := Nat.pow_log_le_self 2 (by omega)
  calc ∏ i, (w i + 2) ≤ ∏ _i : K, 2 ^ m := prod_le_prod fun i _ => by have := hw i; omega
    _ = (2 ^ m) ^ Fintype.card K := by rw [prod_const, card_univ]
    _ ≤ (2 ^ m) ^ (c' * Nat.log 2 L) := Nat.pow_le_pow_right (by positivity) hk
    _ = (2 ^ Nat.log 2 L) ^ (m * c') := by rw [← pow_mul, ← pow_mul]; congr 1; ring
    _ ≤ L ^ (m * c') := Nat.pow_le_pow_left h2l _

/-- `x + L ^ C ≤ x ^ (C + 2)` once `L ≤ x` and `2 ≤ x`. -/
lemma base_le_pow {x L C : ℕ} (hx : 2 ≤ x) (hL : L ≤ x) : x + L ^ C ≤ x ^ (C + 2) := by
  have h1 : L ^ C ≤ x ^ (C + 1) :=
    (Nat.pow_le_pow_left hL C).trans (Nat.pow_le_pow_right (by omega) (by omega))
  have h2 : x ≤ x ^ (C + 1) := by
    calc x = x ^ 1 := (pow_one x).symm
      _ ≤ x ^ (C + 1) := Nat.pow_le_pow_right (by omega) (by omega)
  calc x + L ^ C ≤ 2 * x ^ (C + 1) := by omega
    _ ≤ x * x ^ (C + 1) := Nat.mul_le_mul_right _ hx
    _ = x ^ (C + 2) := by rw [pow_succ x (C + 1), mul_comm]

namespace ProductPanel

variable {K I : Type} {A : I → Type} {J : K → Type} {d : ℕ} {ε : ℚ}
variable [Fintype K] [DecidableEq K] [∀ i, Fintype (J i)]
    [DecidableEq I] [∀ i, DecidableEq (A i)] [Fintype I] [∀ i, Fintype (A i)]

/-- The exponent `C(c, c')` of the corollary. -/
abbrev polyC (c c' : ℕ) : ℕ := (c' + 3) * (Nat.log 2 (2 * c + 4) + 1) + c'

/-- **Corollary (polynomially bounded scores).** If every cleared integer score bound is at
most `L ^ c` and `k log log L ≤ c' log L` (logarithms base two, rounded down), then
`B ≤ L ^ C(c,c')` and the bit cost of `ctables` is at most `(L + ⌈1/ε⌉) ^ ((C+2) 18620 2^d)`. -/
theorem tables_cost_poly_scores (w : ∀ i, A i → ℚ) (letters : ∀ i, Roster (A i))
    (io : Order I) (ko : Order K) (js : ∀ i, Order (J i)) (he : 0 < ε)
    (f : ∀ i, J i → RationalTable A d) (a : K → ℚ) (c c' : ℕ)
    (hU : ∀ i, scoreBound (frac f a) i ≤ (tableInputSize w letters io ko js f a ε) ^ c)
    (hk : Fintype.card K * Nat.log 2 (Nat.log 2 (tableInputSize w letters io ko js f a ε)) ≤
      c' * Nat.log 2 (tableInputSize w letters io ko js f a ε)) :
    PanelCost.size (widths f a) ≤ (tableInputSize w letters io ko js f a ε) ^ polyC c c' ∧
    (ctables w letters io ko js he f a).cost ≤
      (tableInputSize w letters io ko js f a ε + ⌈1/ε⌉₊) ^ ((polyC c c' + 2) * (18620 * 2^d)) := by
  have hL2 := tis_two w letters io ko js f a ε
  have hkL : Fintype.card K ≤ tableInputSize w letters io ko js f a ε := by
    rw [← ko.length]; exact tis_ko w letters io ko js f a ε
  have hB : PanelCost.size (widths f a) ≤ (tableInputSize w letters io ko js f a ε) ^ polyC c c' :=
    prod_widths_le (widths f a) _ c c' hL2 hkL (fun i => log_le_of_le_pow (hU i)) hk
  refine ⟨hB, ?_⟩
  have h := (tables_bit_cost w letters io ko js he f a).2
  generalize tableInputSize w letters io ko js f a ε = L at h hB hL2 ⊢
  generalize ⌈1/ε⌉₊ = E at h ⊢
  calc _ ≤ _ := h
    _ ≤ (L + E + L ^ polyC c c') ^ (18620 * 2^d) := by gcongr
    _ ≤ ((L + E) ^ (polyC c c' + 2)) ^ (18620 * 2^d) :=
        Nat.pow_le_pow_left (base_le_pow (by omega) (by omega)) _
    _ = _ := by rw [← pow_mul]

/-- The exponent of the bounded-score corollary. -/
abbrev bddC (c c' : ℕ) : ℕ := (Nat.log 2 (Nat.log 2 c + 2) + 1) * c'

/-- **Corollary (bounded scores).** If every cleared integer score bound is at most `c` and
`k ≤ c' log L`, then `B ≤ L ^ C(c,c')` and the bit cost of `ctables` is at most
`(L + ⌈1/ε⌉) ^ ((C+2) 18620 2^d)`. -/
theorem tables_cost_bounded_scores (w : ∀ i, A i → ℚ) (letters : ∀ i, Roster (A i))
    (io : Order I) (ko : Order K) (js : ∀ i, Order (J i)) (he : 0 < ε)
    (f : ∀ i, J i → RationalTable A d) (a : K → ℚ) (c c' : ℕ)
    (hU : ∀ i, scoreBound (frac f a) i ≤ c)
    (hk : Fintype.card K ≤ c' * Nat.log 2 (tableInputSize w letters io ko js f a ε)) :
    PanelCost.size (widths f a) ≤ (tableInputSize w letters io ko js f a ε) ^ bddC c c' ∧
    (ctables w letters io ko js he f a).cost ≤
      (tableInputSize w letters io ko js f a ε + ⌈1/ε⌉₊) ^ ((bddC c c' + 2) * (18620 * 2^d)) := by
  have hL2 := tis_two w letters io ko js f a ε
  have hB : PanelCost.size (widths f a) ≤ (tableInputSize w letters io ko js f a ε) ^ bddC c c' :=
    prod_widths_le_bdd (widths f a) _ c c' hL2 (fun i => (Nat.log_mono_right (hU i) : Nat.log 2 _ ≤ _)) hk
  refine ⟨hB, ?_⟩
  have h := (tables_bit_cost w letters io ko js he f a).2
  generalize tableInputSize w letters io ko js f a ε = L at h hB hL2 ⊢
  generalize ⌈1/ε⌉₊ = E at h ⊢
  calc _ ≤ _ := h
    _ ≤ (L + E + L ^ bddC c c') ^ (18620 * 2^d) := by gcongr
    _ ≤ ((L + E) ^ (bddC c c' + 2)) ^ (18620 * 2^d) :=
        Nat.pow_le_pow_left (base_le_pow (by omega) (by omega)) _
    _ = _ := by rw [← pow_mul]

end ProductPanel
end ThresholdCounting
