module
public import DepthProofRoot

@[expose] public section
noncomputable section
namespace Oracle.PH.Depth
open Filter

/-- The depth parameter counts intermediate levels, not the top or bottom. -/
structure Parameters (m k w r : ℕ) (τ ε : ℝ) : Prop where
  hm : 1 ≤ m
  hw : 0 < w
  small : Small τ
  eps : 0 < ε
  tau : 16*τ ≤ ε^2
  width : r*τ ≤ ε
  sparse : r*τ ≤ 1/4
  cap : 32*m*τ ≤ 1/2
  rare : 2*δ m ≤ τ^5
  power : ∀ j ≤ k, spike m j ≤ 2*δ m
  root : |(1-spike m k)^topWidth m-1/2| ≤ ε
  loss : (w:ℝ)^(k+1) * δ r ≤ ε

theorem Parameters.step {m k w r : ℕ} {τ ε : ℝ} (h : Parameters m k w r τ ε)
    (j : ℕ) (hj : j < k) {Ω : Type} [Fintype Ω] {L : Law Ω} (g : Good L τ m j) :
    Good (liftLaw h.small g) τ m (j+1) := by
  apply lift_good h.small g _ (h.power _ hj) h.cap h.rare
  exact (h.power j hj.le).trans (h.rare.trans ((pow_le_of_le_one h.small.lo.le h.small.le
    (by decide : 5 ≠ 0)).trans (h.small.hi.trans (by norm_num))))

theorem Parameters.lesser {m k w r : ℕ} {τ ε : ℝ} (h : Parameters m k w r τ ε)
    (j : ℕ) (hj : j ≤ k+1) : (w:ℝ)^j * δ (r+1) ≤ ε := by
  have hw : (1:ℝ) ≤ w := by exact_mod_cast h.hw
  exact (mul_le_mul (pow_le_pow_right₀ hw hj) (δmono (Nat.le_succ r)) (δpos _).le
    (by positivity)).trans h.loss

theorem δadd (a b : ℕ) : δ (a+b) = δ a * δ b := pow_add ..

theorem δpow (a b : ℕ) : δ (a*b) = δ a ^ b := pow_mul ..

theorem all_spikes (k : ℕ) : ∀ᶠ m : ℕ in atTop, ∀ j ≤ k, spike m j ≤ 2*δ m := by
  induction k with
  | zero => filter_upwards with m; simp [spike]; linarith [δpos m]
  | succ k ih =>
    filter_upwards [ih,spike_close (k+1),δsmall (3*(k+1))] with m h h' hs j hj
    rcases Nat.eq_or_lt_of_le hj with he|hl
    · subst j
      linarith [(abs_le.mp h').2,mul_le_mul_of_nonneg_left hs (δpos m).le,δpos m]
    · exact h j (Nat.le_of_lt_succ hl)

theorem params (k : ℕ) : ∀ᶠ m : ℕ in atTop,
    let n := m/128
    Parameters m k (2^(2^n)) (2^(2*n)) (δ (8*n)) (δ (2*n)) ∧
      (k+4:ℝ) * δ (2*n) ≤ δ n := by
  obtain ⟨N,hN⟩ := power_growth (3*k+3) 128 (by decide)
  obtain ⟨M,hM⟩ := power_growth 2 128 (by decide)
  filter_upwards [eventually_ge_atTop (N+M+128*(k+64)),all_spikes k,top_close k] with m hm hs ht
  let n := m/128
  have hn : k+64 ≤ n := by unfold n; omega
  have hn' : 128*n ≤ m := Nat.mul_div_le ..
  have hk : k+4 ≤ 2^n := by have := Nat.lt_two_pow_self (n := n); omega
  have hpow : n+1 ≤ 2^n := Nat.lt_two_pow_self
  have hτ : δ (8*n) ≤ 1/4 := (δmono (show 2 ≤ 8*n by omega)).trans (by norm_num [δ])
  have he : δ (2*n) ≤ 1/4 := (δmono (show 2 ≤ 2*n by omega)).trans (by norm_num [δ])
  have hw : ((2^(2*n):ℕ):ℝ) * δ (8*n) ≤ δ (2*n) := by push_cast; exact shrink (by omega)
  refine ⟨⟨by omega,by positivity,⟨δpos _,hτ⟩,δpos _,?_,hw,hw.trans he,?_,?_,hs,?_,?_⟩,?_⟩
  · rw [← δpow,show (16:ℝ) = 2^4 by norm_num]; exact shrink (by omega)
  · have h : 32*m ≤ 2^n := by
      have := hM m (by omega)
      exact (show 32*m ≤ 2*(m+2)^2 by nlinarith).trans this
    have h' : (32:ℝ)*m ≤ 2^n := by exact_mod_cast h
    exact (mul_le_mul_of_nonneg_right h' (δpos _).le).trans
      ((shrink (a := n) (b := 1) (m := 8*n) (by omega)).trans (by norm_num [δ]))
  · rw [← δpow,show (2:ℝ) = 2^1 by norm_num]; exact shrink (by omega)
  · have h : ((m:ℝ)+2)^(3*k+3) ≤ 2^n := by
      exact_mod_cast (show (m+2)^(3*k+3) ≤ 2^n by have := hN m (by omega); unfold n; omega)
    exact ht.trans ((mul_le_mul_of_nonneg_right h (δpos _).le).trans (shrink (by omega)))
  · push_cast
    rw [← pow_mul]
    apply shrink
    rw [two_mul n,pow_add]
    nlinarith
  · have h : (k:ℝ)+4 ≤ 2^n := by exact_mod_cast hk
    exact (mul_le_mul_of_nonneg_right h (δpos _).le).trans (shrink (by omega))

#print axioms params
end Oracle.PH.Depth
end
