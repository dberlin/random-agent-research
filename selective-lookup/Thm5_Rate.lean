module

public import Thm5_Pooled
public import Theorem5

/-!
# Theorem 5: uniform pooled laws

The constant vector attains the pooled bound, regardless of the individual rows.
For an interior limiting budget per word, all three optimal bases converge to
`Iinv` of that budget, with relative error tending to zero. Even query counts
make complementary tables indistinguishable pointwise, not just on average.
-/

@[expose] public section

namespace SelectiveLookup

open Real Finset Filter Topology
open scoped Classical BigOperators

noncomputable section

/-- The uniform pooled bound is exact, including at saturation. The second and
third clauses exhibit the constant vector attaining this value. -/
theorem theorem5_uniform_pooled {k M : ℕ} {p : Fin k → Fin M → ℝ} {D : ℝ}
    (hk : 1 ≤ k) (hp : ∀ i a, 0 ≤ p i a) (hsum : ∀ i, ∑ a, p i a = 1)
    (hpool : ∀ a, pooled p a = 1 / (M : ℝ)) (hD : 0 ≤ D) :
    let z := Iinv (min (log 2) (D / M))
    Urate p D = z ∧ (fun _ => z) ∈ feasible (Fin M) D ∧
      rateValue p (fun _ => z) = Urate p D := by
  let y := min (log 2) (D / M)
  obtain ⟨hz0, hz1, hz⟩ := Iinv_spec (y := y)
    (le_min (log_nonneg (by norm_num)) (by positivity)) (min_le_left _ _)
  have hfeas : (fun _ => Iinv y) ∈ feasible (Fin M) D := by
    refine ⟨fun _ => ⟨hz0, hz1⟩, ?_⟩
    rw [Jcost, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, hz]
    rcases M.eq_zero_or_pos with hM | hM
    · simpa [hM] using hD
    rw [mul_comm, ← le_div_iff₀ (by positivity)]
    exact min_le_right _ _
  have hval : rateValue p (fun _ => Iinv y) = Iinv y := by
    have hm (i) : rowMean p (fun _ => Iinv y) i = Iinv y := by
      rw [rowMean, ← sum_mul, hsum, one_mul]
    simp only [rateValue, hm, prod_const, card_univ, Fintype.card_fin, one_div]
    exact pow_rpow_inv_natCast hz0 (by omega)
  have hΔ : poolDelta p = 0 := by simp [poolDelta, Fintype.card_fin, hpool]
  have hupper := (theorem5_pooled.2.2 k M p D hk hp hsum hD).2
  rw [hΔ, sub_zero, one_mul, one_mul, zero_add] at hupper
  obtain ⟨w, _, hw, hwmax⟩ := theorem5_max k M p D hk hp hsum hD
  have heq : Urate p D = Iinv y := le_antisymm hupper
    (hval.symm.le.trans ((hwmax _ hfeas).trans hw.le))
  exact ⟨heq, hfeas, hval.trans heq.symm⟩

/-- The target sign in `tupleCorr` is unchanged for every address tuple,
including those with repeated entries. -/
theorem lookup_product_complement {k : ℕ} {A : Type*} (hk : Even k)
    (g : A → Bool) (x : Fin k → A) :
    (∏ i, tableSign (!(g (x i)))) = ∏ i, tableSign (g (x i)) := by
  have flip (b : Bool) : tableSign (!b) = -1 * tableSign b := by
    cases b <;> simp [tableSign]
  simp only [flip, prod_mul_distrib, prod_const, card_univ, Fintype.card_fin,
    hk.neg_one_pow, one_mul]

/-- The Boolean parity itself is identical on complementary tables. -/
theorem recPredict_complement {k : ℕ} {A : Type*} (hk : Even k)
    (g : A → Bool) (x : Fin k → A) : recPredict (fun a => !(g a)) x = recPredict g x := by
  unfold recPredict
  rw [lookup_product_complement hk]

theorem tupleCorr_complement {k : ℕ} {A : Type*} [Fintype A] (hk : Even k)
    (p : Fin k → A → ℝ) (f : (Fin k → A) → Bool) (g : A → Bool) :
    tupleCorr p f (fun a => !(g a)) = tupleCorr p f g := by
  simp only [tupleCorr, lookup_product_complement hk]

variable {ι : Type*} {l : Filter ι}

/-- In the interior, comparisons with any fixed point of `[0,1]` transfer
through the strictly increasing entropy deficit. -/
theorem tendsto_Iinv_interior {r : ℝ} (hr : 0 < r) (hr' : r < log 2) :
    Tendsto Iinv (𝓝 r) (𝓝 (Iinv r)) := by
  obtain ⟨hz0, hz1, hz⟩ := Iinv_spec hr.le hr'.le
  have he : ∀ᶠ y in 𝓝 r, 0 ≤ Iinv y ∧ Iinv y ≤ 1 ∧ Ient (Iinv y) = y := by
    filter_upwards [Ioo_mem_nhds hr hr'] with y hy using Iinv_spec hy.1.le hy.2.le
  refine tendsto_order.mpr ⟨fun a ha => ?_, fun b hb => ?_⟩
  · by_cases h : a < 0
    · exact he.mono fun _ hy => h.trans_le hy.1
    have ha' : a ∈ Set.Icc (0 : ℝ) 1 := ⟨not_lt.mp h, ha.le.trans hz1⟩
    have hlt : Ient a < r := (strictMonoOn_Ient ha' ⟨hz0, hz1⟩ ha).trans_eq hz
    filter_upwards [he, lt_mem_nhds hlt] with y hy hay
    exact (strictMonoOn_Ient.lt_iff_lt ha' ⟨hy.1, hy.2.1⟩).mp (hay.trans_eq hy.2.2.symm)
  · by_cases h : 1 < b
    · exact he.mono fun _ hy => hy.2.1.trans_lt h
    have hb' : b ∈ Set.Icc (0 : ℝ) 1 := ⟨hz0.trans hb.le, not_lt.mp h⟩
    have hlt : r < Ient b := hz.symm.trans_lt (strictMonoOn_Ient ⟨hz0, hz1⟩ hb' hb)
    filter_upwards [he, gt_mem_nhds hlt] with y hy hyb
    exact (strictMonoOn_Ient.lt_iff_lt ⟨hy.1, hy.2.1⟩ hb').mp (hy.2.2.trans_lt hyb)

/-- A base tends to the stated limit and is asymptotically equal both to the
finite-instance optimum `U` of the variational problem and to the limit. -/
def HasPooledRate (l : Filter ι) (U : ι → ℝ) (r : ℝ) (base : ι → ℝ) : Prop :=
  Tendsto base l (𝓝 (Iinv r)) ∧
  Tendsto (fun n => base n / U n) l (𝓝 1) ∧
  Tendsto (fun n => base n / Iinv r) l (𝓝 1)

private theorem pooled_rate_of_bounds {U base : ι → ℝ} {r : ℝ}
    (hz : 0 < Iinv r) (hU : Tendsto U l (𝓝 (Iinv r)))
    (hb : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in l,
      (1 - ε) * U n ≤ base n ∧ base n ≤ (1 + ε) * U n) :
    HasPooledRate l U r base := by
  have hpos : ∀ᶠ n in l, 0 < U n := hU.eventually (lt_mem_nhds hz)
  have hratio : Tendsto (fun n => base n / U n) l (𝓝 1) := by
    refine Metric.tendsto_nhds.mpr fun ε hε => ?_
    filter_upwards [hpos, hb (ε / 2) (by positivity)] with n hn h
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith [(le_div_iff₀ hn).mpr h.1, (div_le_iff₀ hn).mpr h.2]
  have hlim : Tendsto base l (𝓝 (Iinv r)) := by
    have ht := hratio.mul hU
    rw [one_mul] at ht
    exact ht.congr' (hpos.mono fun n hn => div_mul_cancel₀ (base n) hn.ne')
  exact ⟨hlim, hratio, by simpa only [div_self hz.ne'] using hlim.div_const (Iinv r)⟩

/-- Fixed interior rate for the single-message, signed and absolute optima.
The two small ratios are `k/D` and `h/k`: neither `k → ∞` nor any other
growth or positivity hypothesis on the parameters is needed. -/
theorem theorem5_uniform_rate {k M h : ι → ℕ} {D : ι → ℝ}
    {p : ∀ n, Fin (k n) → Fin (M n) → ℝ} {r : ℝ}
    (hp : ∀ n i a, 0 ≤ p n i a) (hsum : ∀ n i, ∑ a, p n i a = 1)
    (hpool : ∀ n a, pooled (p n) a = 1 / (M n : ℝ))
    (hr : 0 < r) (hr' : r < log 2)
    (hrate : Tendsto (fun n => D n / (M n : ℝ)) l (𝓝 r))
    (hkD : Tendsto (fun n => (k n : ℝ) / D n) l (𝓝 0))
    (hhk : Tendsto (fun n => (h n : ℝ) / k n) l (𝓝 0)) :
    let U := fun n => Urate (p n) (D n)
    Tendsto U l (𝓝 (Iinv r)) ∧
    HasPooledRate l U r (fun n => optSingle (p n) (D n) ^ (1 / (k n : ℝ))) ∧
    HasPooledRate l U r (fun n => optSigned (p n) (D n) (h n) ^ (1 / (k n : ℝ))) ∧
    HasPooledRate l U r (fun n => optAbs (p n) (D n) (h n) ^ (1 / (k n : ℝ))) := by
  intro U
  have hz : 0 < Iinv r := by
    obtain ⟨hz0, _, he⟩ := Iinv_spec hr.le hr'.le
    exact hz0.lt_of_ne fun heq => hr.ne (Ient_zero.symm.trans ((congrArg Ient heq).trans he))
  have hvalid : ∀ᶠ n in l, 1 ≤ k n ∧ 0 < D n ∧ D n / M n < log 2 := by
    filter_upwards [hrate.eventually (Ioo_mem_nhds hr hr')] with n hn
    have hM : 0 < M n := Nat.pos_of_ne_zero fun he => by simpa [he] using hn.1
    have hM' : 0 < (M n : ℝ) := by positivity
    refine ⟨?_, (div_pos_iff_of_pos_right hM').mp hn.1, hn.2⟩
    have hne : (k n : ℝ) ≠ 0 := by
      intro he
      have hc := hpool n ⟨0, hM⟩
      rw [pooled, Fintype.card_fin, he, div_zero] at hc
      exact (one_div_pos.mpr hM').ne hc
    exact Nat.pos_of_ne_zero fun he => hne (by rw [he, Nat.cast_zero])
  have hU : Tendsto U l (𝓝 (Iinv r)) := by
    refine ((tendsto_Iinv_interior hr hr').comp hrate).congr' ?_
    filter_upwards [hvalid] with n hn
    have hu := (theorem5_uniform_pooled hn.1 (hp n) (hsum n) (hpool n) hn.2.1.le).1
    rw [min_eq_right hn.2.2.le] at hu
    exact hu.symm
  let S := fun n => optSingle (p n) (D n) ^ (1 / (k n : ℝ))
  let P := fun n => optSigned (p n) (D n) (h n) ^ (1 / (k n : ℝ))
  let A := fun n => optAbs (p n) (D n) (h n) ^ (1 / (k n : ℝ))
  have hb (ε : ℝ) (hε : 0 < ε) : ∀ᶠ n in l,
      (1 - ε) * U n ≤ S n ∧ S n ≤ P n ∧ P n ≤ A n ∧ A n ≤ (1 + ε) * U n := by
    obtain ⟨T, hT, hthm⟩ := theorem5 ε hε
    have hsmall : 0 < 1 / T := by positivity
    filter_upwards [hvalid, hkD.eventually (gt_mem_nhds hsmall),
      hhk.eventually (gt_mem_nhds hsmall)] with n hn hkd hhk'
    have hk : 0 < (k n : ℝ) := by exact_mod_cast hn.1
    have hD : T * k n ≤ D n := by
      have ht := (div_lt_div_iff₀ hn.2.1 hT).mp hkd
      simpa only [one_mul, mul_comm T] using ht.le
    have hh : T * h n ≤ k n := by
      have ht := (div_lt_div_iff₀ hk hT).mp hhk'
      simpa only [one_mul, mul_comm T] using ht.le
    obtain ⟨_, ⟨c, hc, hc0, _⟩, hsub, hdom, hbdd, hlo, hsp, hpa, hhi⟩ :=
      hthm _ _ (p n) (D n) (h n) hn.1 (hp n) (hsum n) hD hh
    have hbddP : BddAbove (signedValues (p n) (D n) (h n)) := by
      obtain ⟨b, hb'⟩ := hbdd
      refine ⟨b, fun y hy => ?_⟩
      obtain ⟨x, hx, hyx⟩ := hdom y hy
      exact hyx.trans (hb' hx)
    have hs : 0 ≤ optSingle (p n) (D n) := hc0.trans (le_csSup (hbddP.mono hsub) hc)
    exact ⟨hlo, rpow_le_rpow hs hsp (by positivity),
      rpow_le_rpow (hs.trans hsp) hpa (by positivity), hhi⟩
  refine ⟨hU, pooled_rate_of_bounds hz hU ?_, pooled_rate_of_bounds hz hU ?_,
    pooled_rate_of_bounds hz hU ?_⟩
  · exact fun ε hε => (hb ε hε).mono fun _ hn =>
      ⟨hn.1, hn.2.1.trans (hn.2.2.1.trans hn.2.2.2)⟩
  · exact fun ε hε => (hb ε hε).mono fun _ hn =>
      ⟨hn.1.trans hn.2.1, hn.2.2.1.trans hn.2.2.2⟩
  · exact fun ε hε => (hb ε hε).mono fun _ hn =>
      ⟨(hn.1.trans hn.2.1).trans hn.2.2.1, hn.2.2.2⟩

#print axioms theorem5_uniform_pooled
#print axioms lookup_product_complement
#print axioms recPredict_complement
#print axioms tupleCorr_complement
#print axioms tendsto_Iinv_interior
#print axioms theorem5_uniform_rate

end

end SelectiveLookup
