import LocalBounds
import LocalMoment
import LocalRestriction
import Mathlib.Order.Filter.AtTopBot.Basic

namespace LocalAcceptance
open Finset Filter
open scoped Classical
noncomputable section
variable {K D J H C m p k : ℕ}

/-- One common level works for every seed of size at most m^p. -/
def level (m p : ℕ) := Nat.clog 2 (m^p) + 2 * Nat.clog 2 m

def exponent (H p : ℕ) := 4*H*(2*(p+2))+1

theorem level_upper (m p : ℕ) : level m p ≤ (p+2) * Nat.clog 2 m := by
  rw [level, add_mul]
  refine Nat.add_le_add_right ?_ _
  rw [Nat.clog_le_iff_le_pow (by decide : 1 < 2), mul_comm, pow_mul]
  exact Nat.pow_le_pow_left (Nat.le_pow_clog (by decide) _) p

theorem level_lower (m p : ℕ) : m^2 ≤ 2^(level m p) := by
  have h := Nat.pow_le_pow_left (Nat.le_pow_clog (by decide : 1 < 2) m) 2
  rw [← pow_mul, mul_comm] at h
  exact h.trans (Nat.pow_le_pow_right (by decide) (Nat.le_add_left _ _))

theorem cost_bound (hm : 2 ≤ m) (H p : ℕ) : 2^(4*H*level m p) ≤ m^(4*H*(2*(p+2))) := by
  have hq : 2^(Nat.clog 2 m) ≤ m^2 := by
    have hp := Nat.pow_pred_clog_lt_self (by decide : 1 < 2) hm
    have ht := Nat.clog_pos (by decide : 1 < 2) hm
    calc
      _ = 2^(Nat.clog 2 m).pred * 2 := by rw [← pow_succ, ← Nat.succ_eq_add_one, Nat.succ_pred_eq_of_pos ht]
      _ ≤ m * m := Nat.mul_le_mul hp.le hm
      _ = _ := (pow_two _).symm
  calc
    _ ≤ 2^(4*H*((p+2)*Nat.clog 2 m)) := Nat.pow_le_pow_right (by decide)
      (Nat.mul_le_mul_left _ (level_upper m p))
    _ = (2^(Nat.clog 2 m))^(4*H*(p+2)) := by rw [← pow_mul]; congr 1; ring
    _ ≤ (m^2)^(4*H*(p+2)) := Nat.pow_le_pow_left hq _
    _ = _ := by rw [← pow_mul]; congr 1; ring

/-- An elementary eventual bound; the binomial term of degree two
suffices to dominate any fixed multiple of ceil(log₂ m). -/
theorem clog_sublinear (c : ℕ) : ∀ᶠ m : ℕ in atTop, c * Nat.clog 2 m ≤ m := by
  filter_upwards [eventually_ge_atTop (2^(4*c+3)+1), eventually_ge_atTop 2] with m hm hm'
  let n := Nat.clog 2 m
  have hn : 4*c+3 < n := (Nat.lt_clog_iff_pow_lt (by decide : 1 < 2)).mpr hm
  have he := (Nat.choose_le_two_pow n.pred 2).trans_lt (Nat.pow_pred_clog_lt_self
    (by decide : 1 < 2) hm')
  rw [Nat.choose_two_right, Nat.div_lt_iff_lt_mul (by decide : 0 < 2)] at he
  change c*n ≤ m
  have hpred : n.pred + 1 = n := Nat.succ_pred_eq_of_pos (by omega)
  have hx : 2*(c*n) ≤ n.pred * (n.pred-1) := by
    have ha := Nat.mul_le_mul (show n ≤ 2*n.pred by omega) (show 4*c ≤ n.pred-1 by omega)
    nlinarith only [ha]
  omega

theorem level_fits (J p : ℕ) : ∀ᶠ m : ℕ in atTop, J * level m p ≤ m := by
  filter_upwards [clog_sublinear (J*(p+2))] with m h
  rw [mul_assoc] at h
  exact (Nat.mul_le_mul_left _ (level_upper m p)).trans h

/-- Constants correspond to c=1/J and σ=1/D. Only the two upstream
estimates are inputs. Their quantifiers are uniform over the program. -/
structure Estimates (K H D J C : ℕ) : Prop where
  hH : 0 < H
  hJ : 2*H ≤ J
  hD : 7 ≤ D
  moments : ∀ᶠ m : ℕ in atTop, FourthEstimate m (m/D) C
  sparse : ∃ r q : ℕ, 0 < r ∧ 0 < q ∧ ∀ᶠ m : ℕ in atTop, ∀ (G : Program m) (L : ℕ),
    G.deadline ≤ K*m → Nat.clog 2 G.size + Nat.clog 2 m ≤ L → J*L ≤ m →
      SparseEstimate G K r q L H (m/D) C

theorem asymptotic_local (h : Estimates K H D J C) :
    ∀ᶠ m : ℕ in atTop, ∀ (G : Program m) (L : ℕ), G.deadline ≤ K*m →
      Nat.clog 2 G.size + Nat.clog 2 m ≤ L → J*L ≤ m →
      (exceptions G (m/D) L H).card * 2^L < 2^m ∧
      threshold L H * (((accepted G (primes m)).card : ℝ) - loss m L) ≤ (errorSet G (m/D)).card := by
  obtain ⟨r,q,hr,hq,hs⟩ := h.sparse
  filter_upwards [h.moments, hs, eventually_ge_atTop (33*D), eventually_ge_atTop 2,
    eventually_ge_atTop (2*q)] with m hc hsp hm hm' hmq
  intro G L ht hn hL
  have hd := (Nat.le_div_iff_mul_le (by have := h.hD; omega : 0 < D)).mpr hm
  have hl : 0 < L := by have := Nat.clog_pos (by decide : 1 < 2) hm'; omega
  have hmax := (Nat.mul_le_mul_right L h.hJ).trans hL
  have hres := sparse_to_restrictions hr hq h.hH hmq (by omega) ht (hsp G L ht hn hL)
  have hex := local_hitting hd (Nat.div_le_self m D) h.hH hl hmax hres (fourth_to_columns hc)
  exact ⟨hex, deterministic_count h.hH hmax hex⟩

theorem polynomial_local (h : Estimates K H D J C) (p : ℕ) :
    ∀ᶠ m : ℕ in atTop, 2*H*level m p ≤ m ∧
      ∀ G : Program m, G.deadline ≤ K*m → G.size ≤ m^p →
        (exceptions G (m/D) (level m p) H).card * 2^(level m p) < 2^m := by
  filter_upwards [asymptotic_local h, level_fits J p] with m hl hfit
  refine ⟨(Nat.mul_le_mul_right _ h.hJ).trans hfit, ?_⟩
  intro G ht hs
  apply (hl G _ ht _ hfit).1
  unfold level
  have := Nat.clog_mono_right 2 hs
  omega

theorem prime_count_pos (hm : 32 ≤ m) : 0 < (primes m).card := by
  by_contra! hn
  have h := prime_density m hm
  rw [Nat.eq_zero_of_le_zero hn, mul_zero] at h
  exact (Nat.two_pow_pos _).not_ge h

theorem loss_small {L : ℕ} (hm : 32 ≤ m) (hk : 12*k ≤ m) (hL : m^2 ≤ 2^L) :
    2*(k:ℝ)*loss m L ≤ (primes m).card := by
  rw [loss, ← mul_div_assoc, div_le_iff₀ (by positivity)]
  have hmul : 2*k*(3*(m+1)) ≤ m^2 := by
    nlinarith only [Nat.mul_le_mul hk (show m+1 ≤ 2*m by omega)]
  have he : 2*k*2^m ≤ (primes m).card * 2^L := by
    calc
      _ ≤ 2*k*(3*(m+1)*(primes m).card) := Nat.mul_le_mul_left _ (prime_density m hm)
      _ = (primes m).card * (2*k*(3*(m+1))) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ (hmul.trans hL)
  exact_mod_cast he

theorem absorb_dyadic_loss {a z : ℝ} {L : ℕ} (hm : 32 ≤ m) (hk : 12*k ≤ m)
    (hL : m^2 ≤ 2^L) (ha : (primes m).card ≤ (k:ℝ) * a)
    (hc : threshold L H * (a - loss m L) ≤ z) :
    ((primes m).card : ℝ) ≤ 2*k*2^(4*H*L) * z := by
  have he := loss_small hm hk hL
  rw [threshold, inv_mul_le_iff₀ (by positivity)] at hc
  calc
    _ ≤ 2*(k:ℝ)*(a - loss m L) := by linarith only [ha,he]
    _ ≤ 2*(k:ℝ)*(2^(4*H*L)*z) := mul_le_mul_of_nonneg_left hc (by positivity)
    _ = _ := by ring

theorem absorb_loss {a z : ℝ} (hm : 32 ≤ m) (hk : 12*k ≤ m) (hz : 0 ≤ z)
    (ha : (primes m).card ≤ (k:ℝ) * a)
    (hc : threshold (level m p) H * (a - loss m (level m p)) ≤ z) :
    ((primes m).card : ℝ) ≤ (m:ℝ)^(exponent H p) * z := by
  apply (absorb_dyadic_loss hm hk (level_lower m p) ha hc).trans
  apply mul_le_mul_of_nonneg_right _ hz
  unfold exponent
  rw [pow_succ, mul_comm _ (m:ℝ)]
  exact_mod_cast Nat.mul_le_mul (show 2*k ≤ m by omega) (cost_bound (by omega : 2 ≤ m) H p)

theorem deterministic_inverse_polynomial (h : Estimates K H D J C) (p k : ℕ) :
    ∀ᶠ m : ℕ in atTop, ∀ G : Program m, G.deadline ≤ K*m → G.size ≤ m^p →
      (primes m).card ≤ k * (accepted G (primes m)).card →
      2^m ≤ m^(exponent H p + 2) * (errorSet G (m/D)).card ∧
      ∀ y ∈ errorSet G (m/D), Accepts G y ∧ ¬(number y).Prime := by
  filter_upwards [polynomial_local h p, eventually_ge_atTop 32, eventually_ge_atTop (12*k),
    eventually_ge_atTop D] with m hp hm hk hd
  intro G ht hs ha
  have he := deterministic_count h.hH hp.1 (hp.2 G ht hs)
  have hb : (primes m).card ≤ m^(exponent H p) * (errorSet G (m/D)).card := by
    exact_mod_cast absorb_loss hm hk (by positivity) (by exact_mod_cast ha) he
  constructor
  · calc
      _ ≤ 3*(m+1)*(primes m).card := prime_density _ hm
      _ ≤ m^2 * (m^(exponent H p)*(errorSet G (m/D)).card) :=
        Nat.mul_le_mul (by nlinarith : 3*(m+1) ≤ m^2) hb
      _ = _ := by rw [pow_add]; ring
  · intro y hy
    have hD := h.hD
    exact ⟨(mem_filter.mp hy).2, negative_composite
      ((Nat.le_div_iff_mul_le (by omega : 0 < D)).mpr (by simpa using hd : 1*D ≤ m))
      (Nat.div_lt_self (by omega) (by omega)) (mem_filter.mp hy).1⟩

theorem randomized_inverse_polynomial (h : Estimates K H D J C) (p k : ℕ) :
    ∀ᶠ m : ℕ in atTop, ∀ {S : Type} (seeds : Finset S) (w : S → ℝ) (g : S → Program m) (β : ℝ),
      (∀ i ∈ seeds, 0 ≤ w i) → (∑ i ∈ seeds, w i = 1) → 0 ≤ β →
      (∀ i ∈ seeds, (g i).deadline ≤ K*m ∧ (g i).size ≤ m^p) →
      ((primes m).card : ℝ) ≤ k * (∑ i ∈ seeds, w i * (accepted (g i) (primes m)).card) →
      (∀ y ∈ negatives m (m/D), ∑ i ∈ seeds, w i * acceptsIndicator (g i) y ≤ β) →
      1 / (m:ℝ)^(exponent H p) ≤ β := by
  filter_upwards [polynomial_local h p, eventually_ge_atTop 32, eventually_ge_atTop (12*k)]
    with m hp hm hk
  intro S seeds w g β hw hn hb hs ha herr
  have he := randomized_count seeds w g β hw hn hb herr h.hH hp.1
    (fun i hi => hp.2 (g i) (hs i hi).1 (hs i hi).2)
  have hq := absorb_loss hm hk (by positivity) ha he
  have hpos : (0:ℝ) < (primes m).card := by exact_mod_cast prime_count_pos hm
  have hm' : (0:ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  rw [div_le_iff₀ (by positivity)]
  apply le_of_mul_le_mul_left _ hpos
  rw [mul_one]
  exact hq.trans_eq (by ring)

/-- The size/error tradeoff in dyadic form. A controls the desired
loss exponent, and W is the reciprocal size exponent. -/
theorem dyadic_tradeoff (h : Estimates K H D J C) (k A : ℕ) (hA : 0 < A) :
    ∃ W : ℕ, 0 < W ∧ ∀ᶠ m : ℕ in atTop,
      (∀ G : Program m, G.deadline ≤ K*m → G.size ≤ 2^(m/W) →
        (primes m).card ≤ k * (accepted G (primes m)).card →
        2^(m-m/A) ≤ (errorSet G (m/D)).card) ∧
      (∀ {S : Type} (seeds : Finset S) (w : S → ℝ) (g : S → Program m) (β : ℝ),
        (∀ i ∈ seeds, 0 ≤ w i) → (∑ i ∈ seeds, w i = 1) → 0 ≤ β →
        (∀ i ∈ seeds, (g i).deadline ≤ K*m ∧ (g i).size ≤ 2^(m/W)) →
        ((primes m).card : ℝ) ≤ k * (∑ i ∈ seeds, w i * (accepted (g i) (primes m)).card) →
        (∀ y ∈ negatives m (m/D), ∑ i ∈ seeds, w i * acceptsIndicator (g i) y ≤ β) →
        1 / (2:ℝ)^(m/A) ≤ β) := by
  let R := max J (A*(4*H+1))
  let W := 2*R
  have hr : 0 < R := lt_of_lt_of_le (by positivity) (le_max_right _ _)
  have hw : 0 < W := by unfold W; positivity
  refine ⟨W,hw,?_⟩
  filter_upwards [asymptotic_local h, clog_sublinear (4*R),
    eventually_ge_atTop 32, eventually_ge_atTop (12*k)] with m hlocal hlog hm hk
  let L := m/W + 2*Nat.clog 2 m
  have hfit : R*L ≤ m := by
    have hu : 2*R*(m/W) ≤ m := by rw [mul_comm]; exact Nat.div_mul_le_self _ _
    unfold L
    nlinarith only [hu,hlog]
  have hJ := (Nat.mul_le_mul_right L (le_max_left J (A*(4*H+1)))).trans hfit
  have he : (4*H+1)*L ≤ m/A := by
    rw [Nat.le_div_iff_mul_le hA, mul_comm, ← mul_assoc]
    exact (Nat.mul_le_mul_right L (le_max_right _ _)).trans hfit
  have he' : 2^(L+4*H*L) ≤ 2^(m/A) := Nat.pow_le_pow_right (by decide)
    ((by ring : L+4*H*L = (4*H+1)*L).le.trans he)
  have hL : m^2 ≤ 2^L := by
    have hh := Nat.pow_le_pow_left (Nat.le_pow_clog (by decide : 1 < 2) m) 2
    rw [← pow_mul, mul_comm] at hh
    exact hh.trans (Nat.pow_le_pow_right (by decide) (Nat.le_add_left _ _))
  have hs (G : Program m) (hsize : G.size ≤ 2^(m/W)) :
      Nat.clog 2 G.size + Nat.clog 2 m ≤ L := by
    have := (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr hsize
    unfold L; omega
  constructor
  · intro G ht hsize ha
    have hc := (hlocal G L ht (hs G hsize) hJ).2
    have hq : (primes m).card ≤ 2*k*2^(4*H*L) * (errorSet G (m/D)).card := by
      exact_mod_cast absorb_dyadic_loss hm hk hL (by exact_mod_cast ha) hc
    have ht' : 3*(m+1)*(2*k) ≤ 2^L := by
      apply le_trans _ hL
      nlinarith only [Nat.mul_le_mul hk (show m+1 ≤ 2*m by omega)]
    apply Nat.le_of_mul_le_mul_left _ (Nat.two_pow_pos (m/A))
    calc
      _ = 2^m := by rw [← pow_add, Nat.add_sub_of_le (Nat.div_le_self m A)]
      _ ≤ 3*(m+1)*(primes m).card := prime_density m hm
      _ ≤ 3*(m+1)*(2*k*2^(4*H*L)*(errorSet G (m/D)).card) := Nat.mul_le_mul_left _ hq
      _ = 3*(m+1)*(2*k)*2^(4*H*L)*(errorSet G (m/D)).card := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ ((Nat.mul_le_mul_right _ ht').trans
        (by rw [← pow_add]; exact he'))
  · intro S seeds w g β hp hn hb hsize ha hneg
    have hc := randomized_count seeds w g β hp hn hb hneg h.hH
      ((Nat.mul_le_mul_right L h.hJ).trans hJ)
      (fun i hi => (hlocal (g i) L (hsize i hi).1 (hs _ (hsize i hi).2) hJ).1)
    have hq := absorb_dyadic_loss hm hk hL ha hc
    have hp' : (0:ℝ) < (primes m).card := by exact_mod_cast prime_count_pos hm
    have ht' : 2*(k:ℝ)*2^(4*H*L) ≤ 2^(m/A) := by
      have hu : 2*k ≤ 2^L := le_trans (by nlinarith : 2*k ≤ m^2) hL
      rw [pow_add] at he'
      exact_mod_cast (Nat.mul_le_mul_right (2^(4*H*L)) hu).trans he'
    rw [div_le_iff₀ (by positivity)]
    apply le_of_mul_le_mul_left _ hp'
    rw [mul_one]
    exact hq.trans ((mul_le_mul_of_nonneg_right ht' (by positivity : 0 ≤ (primes m).card * β)).trans_eq (by ring))

/-- Explicit little-o formulation: for every A the surviving exponent
is at least m − floor(m/A), eventually. -/
theorem subexponential_count (h : Estimates K H D J C) (k : ℕ) (g : ∀ m, Program m)
    (ht : ∀ᶠ m in atTop, (g m).deadline ≤ K*m)
    (hsize : ∀ W : ℕ, 0 < W → ∀ᶠ m in atTop, W * Nat.clog 2 (g m).size ≤ m)
    (ha : ∀ᶠ m in atTop, (primes m).card ≤ k * (accepted (g m) (primes m)).card) :
    ∀ A : ℕ, 0 < A → ∀ᶠ m in atTop, 2^(m-m/A) ≤ (errorSet (g m) (m/D)).card := by
  intro A hA
  obtain ⟨W,hw,hb⟩ := dyadic_tradeoff h k A hA
  filter_upwards [hb, ht, hsize W hw, ha] with m hm htime hs hc
  apply hm.1 (g m) htime _ hc
  rw [← Nat.clog_le_iff_le_pow (by decide : 1 < 2), Nat.le_div_iff_mul_le hw, mul_comm]
  exact hs

#print axioms dyadic_tradeoff
#print axioms subexponential_count
#print axioms asymptotic_local
#print axioms polynomial_local
#print axioms deterministic_inverse_polynomial
#print axioms randomized_inverse_polynomial
end
end LocalAcceptance
