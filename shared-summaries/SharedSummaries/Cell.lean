module
public import SharedSummaries.CellTensor
public import SharedSummaries.Interpolation

/-! The raw-bit cell estimate of §3.1, with a logarithmic loss from interpolation. -/
@[expose] public section
namespace SharedSummaries
open Finset
noncomputable section
namespace Cell

/-- Large sieve at the prime fractions, by the squared interpolation bound. -/
theorem sieve {b : ℕ} (hb : 21 ≤ b) (f : Word (2*b) → ℝ) (hf : ∀ x, |f x| ≤ 1) :
    (∑ p ∈ primes b, ∑ j ∈ Ico 1 p, ‖trig f ((j:ℝ)/p)‖^2) ≤ (16*b:ℝ)^2 := by
  refine (grid_interpolation_sq hb f).trans ?_
  rw [trig_parseval]
  apply mul_le_of_le_one_right (sq_nonneg _)
  rw [div_le_iff₀ (by positivity), one_mul]
  calc
    _ ≤ ∑ _x : Word (2*b), (1:ℝ) := by
      apply sum_le_sum
      intro x _
      simpa using pow_le_pow_left₀ (abs_nonneg _) (hf x) 2
    _ = _ := by simp

private theorem leaf {b : ℕ} (hb : 21 ≤ b) {V : Type} [Fintype V]
    (f : Word (2*b) → ℝ) (q : V → ℕ) (w : V → ℝ) (T : ℝ)
    (hf : ∀ x, |f x| ≤ 1) (h : Ready (∅ : Finset (Fin b)) q w T) :
    mass b f q w ≤ 32*b*2^b*T := by
  have ht := h.nonneg
  have h₁ := sieve hb f hf
  have h₂ := energy hb phase phase_ortho_mod q h.inj h.bound w
  rw [h.square] at h₂
  have hw := h.total
  rw [card_empty, pow_zero, mul_one] at hw
  let s := (primes b).sigma fun p => Ico 1 p
  have cs := sum_mul_sq_le_sq_mul_sq s
    (fun z => ‖trig f ((z.2:ℝ)/z.1)‖) (fun z => ‖poly phase q w ((z.2:ℝ)/z.1)‖)
  simp only [s, sum_sigma] at cs
  apply le_of_sq_le_sq _ (by positivity)
  refine cs.trans ((mul_le_mul h₁ h₂ (by positivity) (sq_nonneg _)).trans ?_)
  calc
    _ ≤ (16*b:ℝ)^2 * (2^b * (2^b*T^2 + 2 * (2^b*T^2))) := by gcongr
    _ ≤ _ := by nlinarith only [show 0 ≤ (b:ℝ)^2 * (2^b)^2 * T^2 by positivity]

end Cell

/-- A cell which leaves the even bits in `S` free incurs exponential decay. -/
theorem cell_discrepancy_le {b : ℕ} (hb : 21 ≤ b) (S : Finset (Fin b))
    (f : Word (2*b) → ℝ) (g : ℕ → ℝ) (hf : ∀ x, |f x| ≤ 1)
    (hg : ∀ p ∈ primes b, |g p| ≤ 1)
    (free : ∀ x y, (∀ i, i ∉ S.image evenPos → x i = y i) → f x = f y) :
    |discrepancy b f g| ≤ 64*b*γ^S.card := by
  have init : Cell.Ready S (fun _ : Unit => 0) (fun _ => 1) 1 := by
    refine ⟨fun _ _ _ => Subsingleton.elim _ _, fun _ => by positivity,
      fun _ _ _ => by positivity, zero_le_one, by simp, ?_⟩
    simp only [abs_one, Fintype.sum_unique, one_pow, one_mul, mul_one]
    exact pow_le_pow_right₀ (by norm_num) ((card_le_univ S).trans_eq (Fintype.card_fin b))
  have he := Cell.tensor _ (Cell.leaf hb) S f _ _ _ hf init free
  simp only [Cell.mass, Cell.poly, Fintype.sum_unique, Nat.cast_zero, zero_mul, phase_zero,
    Complex.ofReal_one, mul_one, norm_one] at he
  refine (discrepancy_le f g hg).trans ?_
  rw [div_le_iff₀ (by positivity)]
  convert he using 1
  have e : (2:ℝ)^b = 2^(b-1)*2 := by rw [← pow_succ, Nat.sub_add_cancel (by omega)]
  rw [e]; ring

theorem cell_discrepancy : CellBound := by
  refine ⟨64, by norm_num, fun b hb S f g hf hg free =>
    (cell_discrepancy_le hb S f g hf hg free).trans ?_⟩
  have := gamma_pos
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (by exact_mod_cast (show b ≤ b^2 by nlinarith)) (by norm_num)) (by positivity)

#print axioms cell_discrepancy
end
end SharedSummaries
