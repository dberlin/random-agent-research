import New.Reduction.Zeros.PrimeNumberTheorem

/-! Prime counts on open dyadic intervals in the two odd classes modulo four.
We only use the unconditional fixed-modulus remainder theorem, with auxiliary
prime 3. Taking a second difference in the reciprocal endpoint localizes its
smoothed sum, and subtracting the class 1 mod 4 from the odd numbers isolates
class 3 mod 4. -/
noncomputable section
namespace LeastPrimeBitBounds.Narrow
open Finset Filter Real Topology ArithmeticFunction.vonMangoldt New
open scoped Classical

private def tent (x : ℝ) (n : ℕ) :=
  (1 / (n : ℝ) - 1 / x)⁺ + (1 / (n : ℝ) - 1 / (x / 2))⁺ -
    2 * (1 / (n : ℝ) - 1 / (x / (3/2)))⁺

private def total (q : ℕ) (x : ℝ) :=
  ∑ n ∈ Icc 1 ⌊x⌋₊, lambdaKResidueClass 3 q n * tent x n

private theorem total_limit {q : ℕ} [NeZero q] (hq : q.Coprime 3) :
    Tendsto (total q) atTop (𝓝 (log (9/8) / Nat.totient q)) := by
  have h := tendsto_primeRemainder (by decide : (3:ℕ) ≠ 2) hq
  have h₂ := h.comp (tendsto_id.atTop_div_const (by norm_num : (0:ℝ) < 2))
  have h₃ := h.comp (tendsto_id.atTop_div_const (by norm_num : (0:ℝ) < 3/2))
  have ht := ((h.add h₂).sub (h₃.const_mul 2)).add_const (log (9/8) / Nat.totient q)
  simp only [mul_zero, add_zero, sub_zero, zero_add] at ht
  refine ht.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with x hx
  have hlog : log (9/8) = 2 * log (3/2) - log 2 := by
    rw [show (9/8:ℝ) = (3/2)^2 / 2 by norm_num, log_div (by norm_num) (by norm_num), log_pow]
    norm_num
  have e {z : ℝ} (hz : 0 < z) (hle : z ≤ x) :=
    primeRemainder_eq_sum_posPart (d := 3) (q := q) hz (Nat.floor_mono hle)
  simp only [Function.comp_apply, id_eq]
  rw [e hx le_rfl, e (by positivity : 0 < x / 2) (by linarith),
    e (by positivity : 0 < x / (3/2)) (by linarith), hlog,
    log_div hx.ne' (by norm_num : (2:ℝ) ≠ 0), log_div hx.ne' (by norm_num : (3/2:ℝ) ≠ 0)]
  simp only [total, tent, mul_sub, mul_add, sum_sub_distrib, sum_add_distrib, mul_sum]
  simp_rw [mul_left_comm (2:ℝ)]
  ring

private def massIn (a : ZMod 4) (x : ℝ) :=
  ∑ n ∈ Icc 1 ⌊x⌋₊, residueClass a n * (1 - chiK 3 n) * tent x n

private theorem mass_limit {a : ZMod 4} (ha : a = 1 ∨ a = 3) :
    Tendsto (massIn a) atTop (𝓝 (log (9/8) / 2)) := by
  have h₄ := total_limit (by decide : Nat.Coprime 4 3)
  rw [show Nat.totient 4 = 2 by decide, Nat.cast_ofNat] at h₄
  rcases ha with rfl | rfl
  · exact h₄
  have h₂ := total_limit (by decide : Nat.Coprime 2 3)
  rw [show Nat.totient 2 = 1 by decide, Nat.cast_one, div_one] at h₂
  have h := h₂.sub h₄
  rw [show log (9/8) - log (9/8)/2 = log (9/8)/2 by ring] at h
  refine h.congr (fun x => ?_)
  simp only [total, massIn, ← sum_sub_distrib]
  apply sum_congr rfl
  intro n _
  have e₂ : (n : ZMod 2) = 1 ↔ n % 2 = 1 := by
    rw [← (ZMod.val_injective 2).eq_iff, ZMod.val_natCast]; rfl
  have e₁ : (n : ZMod 4) = 1 ↔ n % 4 = 1 := by
    rw [← (ZMod.val_injective 4).eq_iff, ZMod.val_natCast]; rfl
  have e₃ : (n : ZMod 4) = 3 ↔ n % 4 = 3 := by
    rw [← (ZMod.val_injective 4).eq_iff, ZMod.val_natCast]; rfl
  simp only [lambdaKResidueClass, residueClass, Set.indicator, Set.mem_ofPred_eq, e₂, e₁, e₃]
  split_ifs <;> first | omega | ring

private theorem tent_bounds {x : ℝ} (hx : 0 < x) {n : ℕ} (hn : 0 < (n:ℝ)) :
    (x / 2 < n ∧ (n:ℝ) < x ∧ tent x n ≤ 1 / (n:ℝ)) ∨ tent x n = 0 := by
  by_cases h : x / 2 < n
  · have e := one_div_le_one_div_of_le (by positivity) h.le
    rw [tent, posPart_of_nonpos (sub_nonpos.mpr e), add_zero]
    by_cases h' : (n:ℝ) < x
    · left
      rw [posPart_of_nonneg (sub_nonneg.mpr (one_div_le_one_div_of_le hn h'.le))]
      exact ⟨h, h', by linarith [show (0:ℝ) < 1/x by positivity,
        show 0 ≤ (1 / (n : ℝ) - 1 / (x / (3/2)))⁺ from posPart_nonneg _]⟩
    right
    rw [posPart_of_nonpos (sub_nonpos.mpr (one_div_le_one_div_of_le hx (le_of_not_gt h'))),
      posPart_of_nonpos (sub_nonpos.mpr (one_div_le_one_div_of_le (by positivity) (by linarith)))]
    ring
  right
  unfold tent
  rw [posPart_of_nonneg (sub_nonneg.mpr (one_div_le_one_div_of_le hn (by linarith))),
    posPart_of_nonneg (sub_nonneg.mpr (one_div_le_one_div_of_le hn (by linarith))),
    posPart_of_nonneg (sub_nonneg.mpr (one_div_le_one_div_of_le hn (by linarith)))]
  field_simp
  ring

private def window (x : ℝ) : Finset ℕ :=
  (Icc 1 ⌊x⌋₊).filter fun n : ℕ => x / 2 < n ∧ (n:ℝ) < x

def primeBand (x : ℝ) (a : ZMod 4) :=
  (window x).filter fun n => Nat.Prime n ∧ (n : ZMod 4) = a

theorem mem_primeBand {x : ℝ} {a : ZMod 4} {n : ℕ} :
    n ∈ primeBand x a ↔ Nat.Prime n ∧ (n : ZMod 4) = a ∧ x / 2 < n ∧ (n:ℝ) < x := by
  simp only [primeBand, window, mem_filter, mem_Icc]
  exact ⟨fun h => ⟨h.2.1,h.2.2,h.1.2⟩,
    fun h => ⟨⟨⟨h.1.pos,Nat.le_floor h.2.2.2.le⟩,h.2.2⟩,h.1,h.2.1⟩⟩

private theorem bound_mass (a : ZMod 4) {x : ℝ} (hx : 1 < x) :
    massIn a x ≤ (primeBand x a).card * (4 * log x / x) +
      2 * ∑ n ∈ window x, (if n.Prime then 0 else residueClass a n) / n := by
  have hx' : 0 < x := by linarith
  have e : massIn a x =
      ∑ n ∈ window x, residueClass a n * (1 - chiK 3 n) * tent x n := by
    symm
    apply sum_subset (filter_subset _ _)
    intro n hn hnot
    have hn' : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n from (mem_Icc.mp hn).1)
    rcases tent_bounds hx' hn' with h|h
    · exact False.elim (hnot (mem_filter.mpr ⟨hn,h.1,h.2.1⟩))
    rw [h, mul_zero]
  rw [e, ← nsmul_eq_mul, ← sum_const, primeBand, sum_filter, mul_sum, ← sum_add_distrib]
  apply sum_le_sum
  intro n hn
  obtain ⟨hn,lo,hi⟩ := mem_filter.mp hn
  have hn' : 0 < (n:ℝ) := by linarith
  have hw : tent x n ≤ 1 / n := (tent_bounds hx' hn').elim (fun h => h.2.2)
    fun h => h.trans_le (by positivity)
  have hr := residueClass_nonneg a n
  have hc := one_sub_chiK_mem_Icc 3 n
  have H : residueClass a n * (1 - chiK 3 n) * tent x n ≤ 2 * (residueClass a n / n) := by
    calc
      _ ≤ residueClass a n * (1 - chiK 3 n) * (1 / n) :=
        mul_le_mul_of_nonneg_left hw (mul_nonneg hr hc.1)
      _ ≤ residueClass a n * 2 * (1 / n) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hc.2 hr) (by positivity)
      _ = _ := by ring
  refine H.trans ?_
  by_cases hp : Nat.Prime n
  · by_cases ha : (n:ZMod 4) = a
    · simp only [hp,ha,and_self,ite_true,zero_div,mul_zero,add_zero]
      rw [residueClass, Set.indicator_of_mem (by exact ha), ArithmeticFunction.vonMangoldt_apply_prime hp]
      calc
        _ ≤ 2 * (log x / (x / 2)) := by
          gcongr
          exact log_nonneg hx.le
        _ = _ := by ring
    simp [hp,residueClass,Set.indicator,ha]
  simp [hp]

private theorem lower_band {a : ZMod 4} (ha : a = 1 ∨ a = 3) :
    ∀ᶠ x : ℝ in atTop, log (9/8) / 32 * x ≤ (primeBand x a).card * log x := by
  have hL : 0 < log (9/8) := log_pos (by norm_num)
  obtain ⟨S,hS⟩ := summable_iff_vanishing_norm.mp (summable_residueClass_non_primes_div a)
    (log (9/8) / 16) (by positivity)
  obtain ⟨N,hN⟩ := S.exists_nat_subset_range
  filter_upwards [eventually_gt_atTop 1, eventually_ge_atTop (2*(N:ℝ)),
    (mass_limit ha).eventually_const_lt (show log (9/8)/4 < log (9/8)/2 by linarith)]
    with x hx hN' hm
  have hd : Disjoint (window x) S := by
    apply disjoint_left.mpr
    intro n hn hs
    have h : (n:ℝ) < N := by exact_mod_cast mem_range.mp (hN hs)
    linarith [(mem_filter.mp hn).2.1]
  have he := hS _ hd
  rw [Real.norm_eq_abs] at he
  have hb := bound_mass a hx
  rw [← mul_div_assoc] at hb
  have hh : log (9/8)/8 ≤ (primeBand x a).card * (4 * log x) / x := by
    linarith [(abs_lt.mp he).2]
  linarith only [(le_div_iff₀ (by linarith : 0 < x)).mp hh]

private theorem upper_band (a : ZMod 4) {x : ℝ} (hx : 4 ≤ x) :
    (primeBand x a).card * log x ≤ 12 * x := by
  have hsub : primeBand x a ⊆ Icc 0 ⌊x⌋₊ := fun n hn =>
    mem_Icc.mpr ⟨Nat.zero_le _, Nat.le_floor (mem_primeBand.mp hn).2.2.2.le⟩
  have h : (∑ n ∈ primeBand x a, ArithmeticFunction.vonMangoldt n) ≤ 6 * x :=
    (sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg)).trans
      (sum_Icc_vonMangoldt_le_six_mul (by linarith))
  rw [← nsmul_eq_mul, ← sum_const]
  refine le_trans ?_ (show 2 * (∑ n ∈ primeBand x a, ArithmeticFunction.vonMangoldt n) ≤ 12*x
    by linarith)
  rw [mul_sum]
  apply sum_le_sum
  intro n hn
  obtain ⟨hp,_,hl,_⟩ := mem_primeBand.mp hn
  rw [ArithmeticFunction.vonMangoldt_apply_prime hp, ← Nat.cast_ofNat (n := 2), ← log_pow]
  apply log_le_log (by linarith)
  nlinarith

/-- The constants and threshold are uniform in both odd residue classes. -/
theorem dyadic_primes : ∃ c : ℝ, 0 < c ∧ ∀ᶠ x : ℝ in atTop,
    ∀ a : ZMod 4, a = 1 ∨ a = 3 →
    c*x ≤ (primeBand x a).card * log x ∧ (primeBand x a).card * log x ≤ 12*x := by
  refine ⟨log (9/8) / 32, div_pos (log_pos (by norm_num)) (by norm_num), ?_⟩
  filter_upwards [lower_band (a := 1) (.inl rfl), lower_band (a := 3) (.inr rfl),
    eventually_ge_atTop 4] with x h₁ h₃ hx a ha
  exact ⟨by rcases ha with rfl|rfl <;> assumption, upper_band a hx⟩

#print axioms dyadic_primes
end LeastPrimeBitBounds.Narrow
