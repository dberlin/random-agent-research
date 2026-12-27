module

public import PhaseWidth

@[expose] public section

namespace ThresholdCounting.ProductPanel

/-- The parameter path of `compress`. All recursive panels are singletons. -/
inductive BudgetPath (n H : ℕ) (ρ : ℚ) : ℕ → ℕ → ℚ → Prop where
  | root : BudgetPath n H ρ 0 H ρ
  | child {j h : ℕ} {δ : ℚ} (parent : BudgetPath n H ρ j h δ) :
      BudgetPath n H ρ (j+1) 1 (budget n h δ)

namespace BudgetPath
variable {n H j h b : ℕ} {ρ δ : ℚ}

def overhead (n H : ℕ) := 4 + (Nat.log 2 H + 1) + 2*(Nat.log 2 n + 1)

private lemma dim (n : ℕ) : Fits (max 1 (n : ℚ)) (Nat.log 2 n + 1) := by
  rcases le_total (n:ℚ) 1 with h|h
  · rw [max_eq_left h]; exact Fits.one.weaken (Nat.zero_le _)
  · rw [max_eq_right h]; exact Fits.digits n

private lemma panel (hH : h ≤ H) : Fits (h : ℚ) (Nat.log 2 H + 1) :=
  Fits.nat (hH.trans (Nat.lt_pow_succ_log_self (by decide) _).le)

private lemma next_fits (hH : h ≤ H) (hδ : Fits δ b) :
    Fits (budget n h δ) (2*b + overhead n H) := by
  have c : Fits (16:ℚ) 4 := by exact_mod_cast Fits.nat (show 16 ≤ 2^4 by decide)
  refine (((hδ.div (dim n)).pow 2).div (c.mul (panel hH))).weaken ?_
  unfold overhead; omega

private lemma next_size (hH : h ≤ H) (hp : 0 < δ) (hs : δ⁻¹ ≤ (2:ℚ)^b) :
    (budget n h δ)⁻¹ ≤ (2:ℚ)^(2*b + overhead n H) := by
  have hv := (le_abs_self _).trans (dim n).abs_le_pow
  have hh := (le_abs_self _).trans (panel hH).abs_le_pow
  rw [budget,inv_div,div_eq_mul_inv,← inv_pow,inv_div,div_eq_mul_inv]
  calc
    _ ≤ 16 * (2:ℚ)^(Nat.log 2 H + 1) * (2^(Nat.log 2 n + 1) * 2^b)^2 := by gcongr
    _ = _ := by
      rw [show 2*b + overhead n H = (4 + (Nat.log 2 H + 1)) + ((Nat.log 2 n + 1) + b)*2 by
        unfold overhead; omega, pow_add _ (4 + _), pow_add _ 4, pow_mul _ (_ + b), pow_add _ _ b]
      norm_num

/-- Separate binary payload and magnitude. List length depends on the
reciprocal tolerance, not on the denominator of its encoding. -/
theorem bounds (path : BudgetPath n H ρ j h δ) (hH : 0 < H) (hp : 0 < ρ) (hb : Fits ρ b) :
    0 < h ∧ h ≤ H ∧ 0 < δ ∧ ∃ a s : ℕ, Fits δ a ∧ δ⁻¹ ≤ (2:ℚ)^s ∧
      a + overhead n H ≤ 2^j*(b + overhead n H) ∧
      s + overhead n H ≤ 2^j*(phasePrecision ρ + overhead n H) := by
  induction path with
  | root =>
    refine ⟨hH,le_rfl,hp,b,phasePrecision ρ,hb,?_,by simp,by simp⟩
    rw [← one_div]
    exact (Nat.le_ceil _).trans (by
      unfold phasePrecision
      exact_mod_cast (Nat.lt_pow_succ_log_self (by decide : 1 < 2) ⌈1 / ρ⌉₊).le)
  | @child j h δ _ ih =>
    obtain ⟨pos,le,p,a,s,f,r,x,y⟩ := ih
    refine ⟨by decide,hH,budget_pos pos p,2*a + overhead n H,2*s + overhead n H,
      next_fits le f,next_size le p r,?_,?_⟩
    · rw [pow_succ,mul_right_comm]; omega
    · rw [pow_succ,mul_right_comm]; omega

theorem tolerance_bits (path : BudgetPath n H ρ j h δ) (hH : 0 < H) (hp : 0 < ρ) :
    scalarBits δ ≤ 2*(2^j*(scalarBits ρ + overhead n H)+1) := by
  obtain ⟨_,_,_,_,_,fit,_,le,_⟩ := path.bounds hH hp (Fits.of_bits ρ)
  exact fit.bits.trans (by omega)

theorem list_length (path : BudgetPath n H ρ j h δ) (hH : 0 < H) (hp : 0 < ρ) :
    count n h δ ≤ 2^(2^(j+1)*(phasePrecision ρ + overhead n H)) := by
  obtain ⟨_,le,p,_,s,_,r,_,bound⟩ := path.bounds hH hp (Fits.of_bits ρ)
  have next := next_size (n := n) le p r
  have cap : 2*s + overhead n H ≤ 2^(j+1)*(phasePrecision ρ + overhead n H) := by
    rw [pow_succ,mul_right_comm]; omega
  rw [count,Nat.ceil_le,Nat.cast_pow,Nat.cast_ofNat]
  refine le_trans ?_ (next.trans (pow_le_pow_right₀ (by norm_num) cap))
  rw [budget,inv_div,div_pow,div_div_eq_mul_div]
  gcongr; norm_num

end BudgetPath
end ThresholdCounting.ProductPanel
