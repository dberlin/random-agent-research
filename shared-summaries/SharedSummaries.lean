module

public import SharedSummaries.Analytic
public import SharedSummaries.Cell
public import SharedSummaries.Rate
public import SharedSummaries.Adaptive
public import SharedSummaries.Raw
public import SharedSummaries.Circuits

/-! Shared information and AND gates: the two preprocessing bounds (§3) and
arbitrary-depth multiplicative complexity (§4), on uniform ordered prime pairs. -/
@[expose] public section
namespace SharedSummaries
open Filter Real Raw
noncomputable section

/-- Theorem 2, equation (4). Both resource budgets can depend on `b`. -/
theorem parity_success (δ : ℝ) (hd : 0 < δ) (hu : δ ≤ 1/2) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ b : ℕ in atTop, ∀ r t : ℕ, ∀ M : AdaptiveSummary b r t,
      success b (fun x p => agrees δ (M.predict x) p) ≤
        C*(b:ℝ)^3 * (2:ℝ)^((r:ℝ)-c*b*log ((t:ℝ)+2)/(t+1)) :=
  adaptive_summary walsh_discrepancy δ hd hu

/-- A uniform polynomial prefactor only costs logarithmically many shared bits.
The rate constant can be fixed before the success exponent is chosen. -/
private theorem invert {C b A u r : ℝ} {d : ℕ} (hc : 0 < C) (hb : 1 ≤ b) (hcb : C ≤ b)
    (hs : b^(-A) ≤ C*b^d*(2:ℝ)^(r-u)) : u - (A+d+1)*logb 2 b ≤ r := by
  have bp : 0 < b := by linarith
  have hl := log_le_log (show 0 < b^(-A) by positivity) hs
  rw [log_rpow bp, log_mul (by positivity) (by positivity), log_mul hc.ne' (by positivity),
    log_pow, log_rpow (by norm_num)] at hl
  unfold logb
  have h₂ : 0 < log 2 := by positivity
  field_simp
  linarith only [hl, log_le_log hc hcb]

/-- Theorem 2 at inverse-polynomial success. The same positive `c` works for
all exponents, summary maps and parity-query trees. -/
theorem parity_summary_bits (δ : ℝ) (hd : 0 < δ) (hu : δ ≤ 1/2) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ b : ℕ in atTop, ∀ (A : ℝ) (r t : ℕ) (M : AdaptiveSummary b r t),
      (b:ℝ)^(-A) ≤ success b (fun x p => agrees δ (M.predict x) p) →
      c*b*logb 2 ((t:ℝ)+2)/(t+1) - (A+4)*logb 2 b ≤ r := by
  obtain ⟨c,C,hc,hC,h⟩ := parity_success δ hd hu
  refine ⟨c*log 2, by positivity, ?_⟩
  filter_upwards [h, eventually_ge_atTop 1, eventually_ge_atTop ⌈C⌉₊] with b hb h1 h2
  intro A r t M hs
  have h1' : 1 ≤ (b:ℝ) := by exact_mod_cast h1
  have bound := invert hC h1' (Nat.ceil_le.mp h2) (hs.trans (hb r t M))
  have hlog : 0 < log 2 := by positivity
  convert bound using 2
  · unfold logb; field_simp
  · push_cast; ring

/-- The nonadaptive raw-bit estimate before taking logarithms. -/
theorem raw_success (δ : ℝ) (hd : 0 < δ) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ b : ℕ in atTop, ∀ t r : ℕ, 1 ≤ t → 2*t ≤ b →
      ∀ (H : Word (2*b) → Word r) (y : Word r → Word (2*b) → Word b),
      (∀ s, RawReads t (y s)) → success b (fun x p => agrees δ (y (H x) x) p) ≤
        C*(b:ℝ)^4*2^r*exp (-c*b/t * log ((t:ℝ)+2)^2) :=
  raw_tradeoff cell_discrepancy hd

/-- Theorem 2a. The probe supports may vary with the entire summary. -/
theorem raw_summary_bits (δ : ℝ) (hd : 0 < δ) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ b : ℕ in atTop, ∀ (A : ℝ) (t r : ℕ), 1 ≤ t → 2*t ≤ b →
      ∀ (H : Word (2*b) → Word r) (y : Word r → Word (2*b) → Word b),
      (∀ s, RawReads t (y s)) →
      (b:ℝ)^(-A) ≤ success b (fun x p => agrees δ (y (H x) x) p) →
      c*b/t * logb 2 ((t:ℝ)+2)^2 - (A+5)*logb 2 b ≤ (r:ℝ) := by
  obtain ⟨c,C,hc,hC,h⟩ := raw_success δ hd
  refine ⟨c*log 2, by positivity, ?_⟩
  filter_upwards [h, eventually_ge_atTop 1, eventually_ge_atTop ⌈C⌉₊] with b hb h1 h2
  intro A t r ht htb H y hy hs
  have h1' : 1 ≤ (b:ℝ) := by exact_mod_cast h1
  have hlog : 0 < log 2 := by positivity
  have he : (2:ℝ)^(r:ℝ) * exp (-c*b/t * log ((t:ℝ)+2)^2) =
      (2:ℝ)^((r:ℝ)-c*log 2*b/t * logb 2 ((t:ℝ)+2)^2) := by
    rw [Real.rpow_sub (by norm_num), div_eq_mul_inv ((2:ℝ)^(r:ℝ)),
      Real.rpow_def_of_pos (by norm_num : (0:ℝ)<2)
      (c*log 2*b/t * logb 2 ((t:ℝ)+2)^2), ← exp_neg]
    congr 2
    unfold logb
    field_simp
  rw [Real.rpow_natCast] at he
  have hp := hs.trans (hb t r ht htb H y hy)
  rw [mul_assoc (C * (b:ℝ)^4), he] at hp
  have bound := invert hC h1' (Nat.ceil_le.mp h2) hp
  rw [show A+5 = A+(4:ℕ)+1 by push_cast; ring]
  exact bound

/-- Theorem 3, equation (6), for arbitrary fixed sets of permitted XOR errors. -/
theorem and_error_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ b : ℕ, 21 ≤ b → ∀ {k s : ℕ}, s ≤ k →
      ∀ (c : AndCircuit b k) (E : Finset (Word b)),
      success b (fun x p => c.eval x + p ∈ E) ≤ 72*(b:ℝ)^2 *
        (2 * (E.card / (2:ℝ)^(b-(k-s))) + Real.sqrt E.card *
          (C*b*(2:ℝ)^(τ*(s:ℝ)-β*(b:ℝ)))) :=
  and_success walsh_discrepancy

/-- Theorem 3, equation (7), with the exact coefficient. -/
theorem and_gates_exact (A : ℝ) (hA : 0 ≤ A) :
    ∃ K : ℝ, 0 < K ∧ ∀ b : ℕ, 21 ≤ b → ∀ {k : ℕ} (c : AndCircuit b k),
      (b:ℝ)^(-A) ≤ success b (fun x p => c.eval x = p) →
      (1+β/τ)*(b:ℝ) - K*logb 2 b ≤ k :=
  and_lower_bound walsh_discrepancy A hA

/-- The abstract's decimal coefficient, rounded down with a proved inequality. -/
theorem and_gates (A : ℝ) (hA : 0 ≤ A) :
    ∃ K : ℝ, 0 < K ∧ ∀ b : ℕ, 21 ≤ b → ∀ {k : ℕ} (c : AndCircuit b k),
      (b:ℝ)^(-A) ≤ success b (fun x p => c.eval x = p) →
      1.1942*(b:ℝ) - K*logb 2 b ≤ k := by
  obtain ⟨K,hK,h⟩ := and_gates_exact A hA
  refine ⟨K,hK,fun b hb k c hc => le_trans ?_ (h b hb c hc)⟩
  exact sub_le_sub (mul_le_mul_of_nonneg_right rate_lower (Nat.cast_nonneg b)) le_rfl

#print axioms parity_success
#print axioms parity_summary_bits
#print axioms raw_success
#print axioms raw_summary_bits
#print axioms and_error_bound
#print axioms and_gates_exact
#print axioms and_gates

end
end SharedSummaries
