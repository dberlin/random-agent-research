import PowerPrice
import ListBound

/-! Theorem 7, with no multiplicative cost for the number of tests. -/
namespace AffineCoverRank.Flats
open Finset Real
noncomputable section
variable {ι : Type*} [Fintype ι] {n w : ℕ} {γ M : ℝ}

private lemma missing (V : ι → Cube n → ℝ) (p : ι → ℝ)
    (width : ∀ i, Peeling.HasWidth w (V i)) (hp : ∀ i, 0 ≤ p i) (mass : ∑ i, p i = 1)
    (gap : ∀ x, γ ≤ ∑ i, p i * V i x) (proper : ∀ i, V i ≠ 1) :
    γ * 2^w + 1 ≤ 2^w := by
  classical
  have miss (i : ι) : (2:ℝ)^n ≤ ∑ x, (1 - V i x) * 2^w := by
    have h := uncertainty (1 - V i) (sub_ne_zero.mpr (proper i).symm)
    refine h.trans ?_
    have bound : (sp (1 - V i) : ℝ) ≤ 2^w := by exact_mod_cast (width i).sp_compl
    refine (mul_le_mul_of_nonneg_left bound (by positivity)).trans_eq ?_
    rw [← sum_mul]
    congr 1
    rw [← sum_boole]
    refine sum_congr rfl fun x _ => ?_
    rcases (width i).boolean x with h|h <;> simp [h]
  have lo : (2:ℝ)^n ≤ ∑ x, (∑ i, p i * ((1 - V i x) * 2^w)) := by
    rw [sum_comm]
    calc
      _ = ∑ i, p i * (2:ℝ)^n := by rw [← sum_mul,mass,one_mul]
      _ ≤ _ := sum_le_sum fun i _ => by rw [← mul_sum]; exact mul_le_mul_of_nonneg_left (miss i) (hp i)
  have hi (x : Cube n) : (∑ i, p i * ((1 - V i x) * 2^w)) ≤ (1-γ)*2^w := by
    simp only [← mul_assoc,← sum_mul,mul_sub,mul_one,sum_sub_distrib,mass]
    exact mul_le_mul_of_nonneg_right (sub_le_sub_left (gap x) 1) (by positivity)
  have e := lo.trans (sum_le_sum (s := univ) fun x _ => hi x)
  rw [sum_const,nsmul_eq_mul,card_univ,card_cube] at e
  have t := le_of_mul_le_mul_left (show (2:ℝ)^n * 1 ≤ 2^n * ((1-γ)*2^w) by simpa using e)
    (by positivity : (0:ℝ) < 2^n)
  linarith

/-- **Theorem 7**, strengthened by removing `q`. `M` may be any common
upper bound on the masked supports, in particular the maximum. -/
theorem weighted_power (f : Cube n → ℝ) (hf : f ≠ 0) (hw : 1 ≤ w)
    (V : ι → Cube n → ℝ) (p : ι → ℝ) (width : ∀ i, Peeling.HasWidth w (V i))
    (hp : ∀ i, 0 ≤ p i) (mass : ∑ i, p i = 1) (hg : 0 < γ) (h1 : γ ≤ 1)
    (gap : ∀ x, γ ≤ ∑ i, p i * V i x) (sparse : ∀ i, (sp (f * V i) : ℝ) ≤ M) :
    let K := (sp f : ℝ)
    let m : ℕ := ⌈logb 2 K⌉₊ + 1
    let η := γ / (12*(w:ℝ)^2*log (2/γ))
    K ^ η ≤ 8 * (1 + 2^(w+1)*(m:ℝ)) * M := by
  have cover (x) : ∃ i, V i x = 1 := by
    by_contra! bad
    have h (i) : V i x = 0 := ((width i).boolean x).resolve_right (bad i)
    have e := gap x
    simp [h] at e
    exact hg.not_ge e
  have pos (g : Cube n → ℝ) (h : g ≠ 0) : 1 ≤ (sp g : ℝ) := by
    exact_mod_cast (Nat.one_le_iff_ne_zero.mpr (fun he => h (zero_of_sp he)))
  have hm : 1 ≤ M := by
    obtain ⟨x,hx⟩ := Function.ne_iff.mp hf
    obtain ⟨i,hi⟩ := cover x
    refine (pos (f * V i) ?_).trans (sparse i)
    intro h
    exact hx (by simpa [hi] using congrFun h x)
  apply power_price hw hg h1 (pos f hf) hm
  by_cases proper : ∀ i, V i ≠ 1
  · exact .inr ⟨missing V p width hp mass gap proper,
      priced_cover f hf hm (parity_fibers f V width cover sparse)⟩
  push Not at proper
  obtain ⟨i,hi⟩ := proper
  exact .inl (by simpa [hi] using sparse i)

end
end AffineCoverRank.Flats
