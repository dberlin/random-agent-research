module

public import PrimeGrid

@[expose] public section

namespace ThresholdCounting
noncomputable section
open Finset
open scoped Classical

variable {m K Q b : ℕ} {η : ℝ}

def avg (f : Fin m → ℂ) := (m : ℂ)⁻¹ * ∑ i, f i

lemma avg_norm (hm : 0 < m) {f : Fin m → ℂ} {A : ℝ} (h : ∀ i, ‖f i‖ ≤ A) : ‖avg f‖ ≤ A := by
  rw [avg, norm_mul, norm_inv, Complex.norm_natCast, ← div_eq_inv_mul, div_le_iff₀ (by positivity)]
  exact (norm_sum_le_of_le _ (fun i _ => h i)).trans_eq (by simp [mul_comm])

lemma avg_one (hm : 0 < m) : avg (fun _ : Fin m => 1) = 1 := by
  simp [avg, hm.ne']

abbrev Draw (K Q : ℕ) := Σ i : Fin K, Fin (primeAt i) × Fin Q

def sample (hm : 0 < m) (u : Draw K Q) : Fin m :=
  ⟨(m * u.2.1.val / primeAt u.1 + u.2.2.val) % m, Nat.mod_lt _ hm⟩

def rationalSampler (hm : 0 < m) (K Q : ℕ) (t : Fin m) : ℚ :=
  ∑ u : Draw K Q, if sample hm u = t then (K : ℚ)⁻¹ * (primeAt u.1 : ℚ)⁻¹ * (Q : ℚ)⁻¹ else 0

def sampler (hm : 0 < m) (K Q : ℕ) (t : Fin m) : ℝ := rationalSampler hm K Q t

lemma sampler_nonneg (hm : 0 < m) (K Q : ℕ) (t : Fin m) : 0 ≤ sampler hm K Q t := by
  unfold sampler rationalSampler
  apply Rat.cast_nonneg.mpr
  refine sum_nonneg fun _ _ => ?_; split <;> positivity

lemma sampler_eval (hm : 0 < m) (K Q : ℕ) (f : Fin m → ℂ) :
    mix (sampler hm K Q) f = avg (fun i : Fin K => avg (fun j : Fin (primeAt i) =>
      avg (fun a : Fin Q => f (sample hm ⟨i,j,a⟩)))) := by
  simp only [mix, sampler, rationalSampler, Complex.real_smul, Rat.cast_sum, Complex.ofReal_sum,
    apply_ite, Rat.cast_mul, Rat.cast_inv, Rat.cast_natCast, Rat.cast_zero, Complex.ofReal_mul,
    Complex.ofReal_inv, Complex.ofReal_natCast, Complex.ofReal_zero, sum_mul, ite_mul, zero_mul]
  rw [sum_comm]
  simp only [sum_ite_eq, mem_univ, ↓reduceIte, Fintype.sum_sigma, Fintype.sum_prod_type, avg, mul_sum,
    mul_assoc]

lemma sampler_mass (hm : 0 < m) (hk : 0 < K) (hq : 0 < Q) : ∑ t, sampler hm K Q t = 1 := by
  have e := sampler_eval hm K Q (fun _ => 1)
  simp_rw [avg_one hq, avg_one (isPrime _).pos, avg_one hk] at e
  exact Complex.ofReal_injective (by simpa [mix, Complex.real_smul] using e)

lemma sampler_support (hm : 0 < m) (K Q : ℕ) :
    Fintype.card {t // sampler hm K Q t ≠ 0} ≤ K * (32 * (K+1)^2 * Q) := by
  rw [Fintype.card_subtype]
  have h : (univ.filter fun t => sampler hm K Q t ≠ 0) ⊆ (univ : Finset (Draw K Q)).image (sample hm) := by
    intro t ht
    by_contra hn
    have e : ∀ u : Draw K Q, sample hm u ≠ t := fun u hu => hn (mem_image.mpr ⟨u,mem_univ _,hu⟩)
    exact (mem_filter.mp ht).2 (by simp [sampler, rationalSampler, e])
  refine (card_le_card h).trans (card_image_le.trans ?_)
  rw [card_univ, Fintype.card_sigma]
  calc
    _ ≤ ∑ _ : Fin K, 32 * (K+1)^2 * Q := sum_le_sum fun i _ => by
      rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]; exact Nat.mul_le_mul_right _ (prime_bound i)
    _ = _ := by simp

/-- Rounded grid at one prime, below the shift cutoff. -/
lemma small_grid (hm : 0 < m) (i : Fin K) (r : ℤ) (h : ¬(primeAt i : ℤ) ∣ r)
    (hl : |(r : ℝ) / m| ≤ η / 32) :
    ‖avg (fun j : Fin (primeAt i) => turn ((r : ℝ) / m * ((m*j.val/primeAt i : ℕ) : ℝ)))‖ ≤ η/4 := by
  have hp := (isPrime i).pos
  let f := fun j : Fin (primeAt i) => turn ((r : ℝ) / m * ((m*j.val/primeAt i : ℕ) : ℝ))
  let g := fun j : Fin (primeAt i) => turn ((r : ℝ) / primeAt i * j.val)
  have e : avg (fun j => f j - g j) = avg f := by
    unfold avg g; rw [sum_sub_distrib, cyclic_cancel hp h, sub_zero]
  change ‖avg f‖ ≤ _
  rw [← e]
  apply avg_norm hp
  intro j
  have t := floor_error (m := m) hp hl j.val
  rw [show (r : ℝ) / m * (m * (j.val : ℝ) / primeAt i) = (r : ℝ) / primeAt i * j.val by
    field_simp] at t
  exact t

def grids (m K : ℕ) (x : ℝ) := avg fun i : Fin K => avg fun j : Fin (primeAt i) =>
  turn (x * ((m*j.val/primeAt i : ℕ) : ℝ))

lemma small_grids (hm : 0 < m) (hk : 0 < K) (he : 0 < η) (hk' : 4 * (b : ℝ) / η ≤ K)
    {r : ℤ} (hr : r ≠ 0) (hs : r.natAbs ≤ 2^b) (hl : |(r : ℝ) / m| ≤ η/32) :
    ‖grids m K ((r : ℝ) / m)‖ ≤ η := by
  unfold grids
  rw [avg, norm_mul, norm_inv, Complex.norm_natCast, ← div_eq_inv_mul, div_le_iff₀ (by positivity)]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ i : Fin K, ((if (primeAt i : ℤ) ∣ r then (1:ℝ) else 0) + η/4) := sum_le_sum fun i _ => by
      split
      · exact (avg_norm (isPrime i).pos (fun _ => (norm_turn _).le)).trans (by linarith)
      next h => rw [zero_add]; exact small_grid hm i r h hl
    _ ≤ η * K := by
      rw [sum_add_distrib, sum_boole, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
      have hc : (#{i : Fin K | (primeAt i : ℤ) ∣ r} : ℝ) ≤ b := by exact_mod_cast few_divisors K hr hs
      linarith [(div_le_iff₀ he).mp hk', Nat.cast_nonneg (α := ℝ) b]

lemma sampler_character (hm : 0 < m) (K Q : ℕ) (k : ℕ) (x : ℝ)
    (hx : ∀ j : ℕ, turn ((k : ℝ) * j / m) = turn (x * j)) :
    mix (sampler hm K Q) (fun t => turn ((k : ℝ) * t.val / m)) =
      grids m K x * avg (fun a : Fin Q => turn (x * a.val)) := by
  rw [sampler_eval]
  have e (i : Fin K) (j : Fin (primeAt i)) (a : Fin Q) :
      turn ((k : ℝ) * (sample hm (Q := Q) ⟨i,j,a⟩).val / m) =
      turn (x * ((m*j.val/primeAt i : ℕ) : ℝ)) * turn (x * a.val) := by
    unfold sample
    rw [mul_comm (k : ℝ), turn_mod_nat _ _ hm, mul_comm _ (k : ℝ), hx, Nat.cast_add, mul_add, turn_add]
  have left {n : ℕ} (z : ℂ) (f : Fin n → ℂ) : avg (fun i => z * f i) = z * avg f := by
    rw [avg, ← mul_sum, avg, mul_left_comm]
  have right {n : ℕ} (z : ℂ) (f : Fin n → ℂ) : avg (fun i => f i * z) = avg f * z := by
    rw [avg, ← sum_mul, avg, mul_assoc]
  simp_rw [e, left (n := Q)]
  simp only [right, grids]

/-- Cyclic sampler with the one precision charge required by the packed box. -/
theorem sampler_bias (hm : 0 < m) (size : m ≤ 2^b) (he : 0 < η)
    (hk : 0 < K) (hk' : 4 * (b : ℝ) / η ≤ K) (hq : 32 / η^2 ≤ Q) : Bias (sampler hm K Q) η := by
  have hp : 0 < Q := by exact_mod_cast (show (0 : ℝ) < Q from lt_of_lt_of_le (by positivity) hq)
  intro k
  obtain ⟨r, hr, hx⟩ := centered hm k
  by_cases hz : r = 0
  · subst r
    simp only [hx, Int.cast_zero, zero_div, zero_mul, turn_zero, mix, Complex.real_smul, mul_one,
      ← Complex.ofReal_sum, uniform_mass hm, sampler_mass hm hk hp, sub_self, norm_zero]
    exact he.le
  have hn : ¬ (m : ℤ) ∣ r := by
    rw [Int.natCast_dvd]; intro hd
    have := Nat.le_of_dvd (Int.natAbs_pos.mpr hz) hd; omega
  have hu : mix (uniform m) (fun t => turn ((k : ℝ) * t.val / m)) = 0 := by
    simp only [hx, mix, uniform, Complex.real_smul, ← mul_sum, cyclic_cancel hm hn, mul_zero]
  rw [hu, sub_zero, sampler_character hm _ _ _ _ hx, norm_mul]
  let x := (r : ℝ) / m
  rcases le_total |x| (η/32) with hl|hl
  · refine (mul_le_of_le_one_right (norm_nonneg _) (avg_norm hp (fun a => (norm_turn _).le))).trans ?_
    exact small_grids hm hk he hk' hz (by omega) hl
  · have hs : |x| ≤ 1/2 := by
      rw [show x = (r : ℝ) / m from rfl, abs_div, abs_of_pos (by positivity : (0:ℝ) < m),
        div_le_div_iff₀ (by positivity) (by norm_num)]
      have t : 2 * |r| ≤ (m : ℤ) := by rw [← Int.natCast_natAbs]; exact_mod_cast hr
      rw [one_mul, mul_comm]; exact_mod_cast t
    refine (mul_le_of_le_one_left (norm_nonneg _) ?_).trans ((shift_bound he hq hs hl).trans (by linarith))
    exact avg_norm hk (fun i => avg_norm (isPrime i).pos fun _ => (norm_turn _).le)

end
end ThresholdCounting
