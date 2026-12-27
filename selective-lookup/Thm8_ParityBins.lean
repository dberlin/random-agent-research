module

public import Thm8_Lower

/-! # Theorem 8: binning only the realizable residual characters -/

set_option autoImplicit false

@[expose] public section

namespace SelectiveLookup.ReadPrice

open Finset Real
open scoped Classical BigOperators

noncomputable section

variable {b B t m K : ℕ} {r : ℝ}

/-- Restricting to any rows realizes precisely the parity-compatible range. -/
theorem residual_oddSets (R : Finset (Fin B)) :
    (univ : Finset (Tuple b B)).image (fiberOdd R) = oddSets b R.card := by
  let restrict (x : Tuple b B) : Tuple b R.card := fun i => x (R.equivFin.symm i).val
  have he (x : Tuple b B) : fiberOdd R x = fiberOdd univ (restrict x) := by
    ext a
    simp only [fiberOdd, mem_filter, mem_univ, true_and]
    apply iff_of_eq
    apply congrArg Odd
    let f (i : Fin B) := @ite ℕ (x i = a) (Classical.propDecidable _) 1 0
    change ∑ i ∈ R, f i = ∑ i : Fin R.card, f (R.equivFin.symm i).val
    rw [← sum_attach R f]
    exact (Equiv.sum_comp R.equivFin.symm (fun i => f i.val)).symm
  ext T
  rw [oddSets, mem_image, mem_image]
  constructor
  · rintro ⟨x, -, rfl⟩
    exact ⟨restrict x, mem_univ _, (he x).symm⟩
  · rintro ⟨y, -, rfl⟩
    let x : Tuple b B := fun i => if h : i ∈ R then y (R.equivFin ⟨i, h⟩) else fun _ => false
    have hx : restrict x = y := by
      funext i
      simp [restrict, x, (R.equivFin.symm i).property]
    exact ⟨x, mem_univ _, by rw [he, hx]⟩

/-- Exact count `N₀`, including the empty residual tuple. -/
theorem residual_oddCount (ht : t ≤ B * b) :
    ((univ : Finset (Tuple b B)).image (fiberOdd (highRows B (k0 b t)))).card =
      oddCount (2 ^ b) (n0 b B t) := by
  have hk : k0 b t ≤ B := Nat.div_le_of_le_mul (by rw [Nat.mul_comm]; exact ht)
  rw [residual_oddSets, highRows_card hk, oddSets_card]
  rfl

/-- Counting with weight `1/b` gives the logarithmic estimate uniformly, even at `n = 0`. -/
theorem logb_oddCount_le {c : ℝ} (hc : 0 < c) (hb : 1 ≤ b)
    (hB : c * 2 ^ b / b ≤ (B : ℝ)) :
    Real.logb 2 (oddCount (2 ^ b) (n0 b B t)) ≤
      (n0 b B t : ℝ) * Real.logb 2 b + (B : ℝ) / (c * Real.log 2) := by
  let n := n0 b B t
  let M := 2 ^ b
  have hb' : (1 : ℝ) ≤ b := by exact_mod_cast hb
  have hb0 : (0 : ℝ) < b := by linarith
  have hs : 0 < oddCount M n := by
    unfold M
    rw [← oddSets_card]
    exact card_pos.mpr ⟨_, mem_image.mpr ⟨fun _ _ => false, mem_univ _, rfl⟩⟩
  have hsum : (oddCount M n : ℝ) ≤ (b : ℝ) ^ n * (1 / (b : ℝ) + 1) ^ M := by
    have sub : oddCount M n ≤ (Small b n).card := by
      unfold M
      rw [← oddSets_card]
      exact card_le_card fun _ h => mem_Small.mpr (mem_oddSets.mp h).1
    rw [Small_card] at sub
    refine (Nat.cast_le.mpr sub).trans ?_
    rw [add_pow, mul_sum]
    push_cast
    let f (j : ℕ) := (b : ℝ) ^ n *
      ((1 / (b : ℝ)) ^ j * 1 ^ (M - j) * (M.choose j : ℝ))
    trans ∑ j ∈ range (n + 1), f j
    · refine sum_le_sum fun j hj => ?_
      have hjn : j ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hj)
      unfold f
      rw [one_pow, mul_one, ← mul_assoc, one_div, inv_pow, ← div_eq_mul_inv]
      exact le_mul_of_one_le_left (Nat.cast_nonneg _)
        ((one_le_div (by positivity)).mpr (pow_le_pow_right₀ hb' hjn))
    trans ∑ j ∈ range (max n M + 1), f j
    · exact sum_le_sum_of_subset_of_nonneg (range_mono (Nat.succ_le_succ (le_max_left n M)))
        (fun _ _ _ => by unfold f; positivity)
    apply le_of_eq
    symm
    refine sum_subset (range_mono (Nat.succ_le_succ (le_max_right n M))) ?_
    intro j _ hj
    have hj' : M < j := by rw [mem_range] at hj; omega
    simp [Nat.choose_eq_zero_of_lt hj']
  have hlog := Real.logb_le_logb_of_le (b := 2) (by norm_num)
    (show (0 : ℝ) < oddCount M n by exact_mod_cast hs) hsum
  unfold Real.logb at hlog
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow] at hlog
  refine hlog.trans ?_
  have h := mul_le_mul_of_nonneg_left
    (Real.log_le_sub_one_of_pos (x := 1 / (b : ℝ) + 1) (by positivity)) (Nat.cast_nonneg M : (0 : ℝ) ≤ M)
  have hM : (M : ℝ) * Real.log (1 / (b : ℝ) + 1) ≤ (B : ℝ) / c := by
    refine h.trans ?_
    rw [add_sub_cancel_right, le_div_iff₀ hc]
    unfold M
    push_cast
    convert hB using 1
    ring
  rw [add_div, Real.logb]
  refine (add_le_add le_rfl (div_le_div_of_nonneg_right hM
    (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2)))).trans_eq ?_
  unfold n
  ring

/-- `K = ⌈N₀ / ⌊2^r⌋⌉` with no parity-incompatible sets included. -/
def parityCap (b B t : ℕ) (r : ℝ) : ℕ :=
  ⌈(oddCount (2 ^ b) (n0 b B t) : ℝ) / nbins r⌉₊

namespace ParityBins

/-- Place distinct characters into distinct slots of the message-by-capacity rectangle. -/
theorem partition (S : Finset (Finset (Word b))) (h : S.card ≤ m * K) (hm : 0 < m) :
    ∃ send : Finset (Word b) → Fin m, ∀ u, (S.filter fun T => send T = u).card ≤ K := by
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (α := ↥S) (β := Fin m × Fin K)
    (by simpa using h)
  let send (T : Finset (Word b)) : Fin m := if hT : T ∈ S then (e ⟨T, hT⟩).1 else ⟨0, hm⟩
  refine ⟨send, fun u => ?_⟩
  let F := S.filter fun T => send T = u
  let slot (T : ↥F) := (e ⟨T.val, (mem_filter.mp T.property).1⟩).2
  have first (T : ↥F) : (e ⟨T.val, (mem_filter.mp T.property).1⟩).1 = u := by
    simpa [send, (mem_filter.mp T.property).1] using (mem_filter.mp T.property).2
  have hinj : Function.Injective slot := by
    intro T U hTU
    have he := e.injective (Prod.ext ((first T).trans (first U).symm) hTU)
    exact Subtype.ext (congrArg (fun z : ↥S => z.val) he)
  simpa only [Fintype.card_coe, Fintype.card_fin] using Fintype.card_le_of_injective slot hinj

variable (t) (enc : Tuple b B → Fin m)

/-- Unnormalized conditional mean: multiplication by the bin probability preserves its sign. -/
def mean (u : Fin m) (g : Table b) : ℝ :=
  fiberQ univ (highRows B (k0 b t)) enc u g

/-- Probe exactly the public prefix and multiply its product by the sign prediction. -/
def decoder (g : Table b) (u : Fin m) : ProbeTree (Pos b B) :=
  listTree (fun w => xor (decide (mean t enc u g < 0))
    (decide ((∏ i ∈ lowRows B (k0 b t), tableSign (g (fun j => w (i, j)))) < 0)))
    (lowList b B (k0 b t)) (fun _ => false)

theorem depth (g : Table b) (u : Fin m) : (decoder t enc g u).depth ≤ t := by
  rw [decoder, listTree_depth, lowList_length]
  exact (Nat.mul_le_mul_right b (lowRows_card_le _ _)).trans (Nat.div_mul_le_self t b)

private theorem output (g : Table b) (x : Tuple b B) :
    tableSign ((decoder t enc g (enc x)).eval (bits x)) =
      tableSign (decide (mean t enc (enc x) g < 0)) *
        ∏ i ∈ lowRows B (k0 b t), tableSign (g (x i)) := by
  have hw : ∀ p ∈ lowList b B (k0 b t),
      (fun q => if q ∈ lowList b B (k0 b t) then bits x q else false) p = bits x p := by
    intro p hp
    simp [hp]
  rw [decoder, listTree_eval, tableSign_xor, prod_lowRows_eq g x _ hw,
    tableSign_decide_eq (abs_prod_tableSign _ g x)]

private theorem split_lookup (g : Table b) (x : Tuple b B) :
    lookupSign g x = fiberCharacter (fiberOdd (highRows B (k0 b t)) x) g *
      ∏ i ∈ lowRows B (k0 b t), tableSign (g (x i)) := by
  rw [mul_comm, fiberCharacter_odd, lookupSign, lowRows, highRows]
  exact (prod_filter_mul_prod_filter_not univ _ _).symm

theorem correlation : corr enc (decoder t enc) = ∑ u, 𝔼 g, |mean t enc u g| := by
  have h (g : Table b) : (𝔼 x, tableSign ((decoder t enc g (enc x)).eval (bits x)) *
      lookupSign g x) = ∑ u, |mean t enc u g| := by
    simp only [← tableSign_decide_mul, mean, fiberQ, mul_expect, ← expect_sum_comm]
    refine expect_congr rfl fun x _ => ?_
    rw [output, split_lookup t, mul_mul_mul_comm]
    have hs := sq_abs (∏ i ∈ lowRows B (k0 b t), tableSign (g (x i)))
    rw [abs_prod_tableSign, one_pow, sq] at hs
    rw [← hs, mul_one]
    simp only [mul_ite, mul_zero, Fintype.sum_ite_eq, mean, fiberQ]
    rfl
  rw [corr, expect_congr rfl (fun g _ => h g), expect_sum_comm]
  exact abs_of_nonneg (sum_nonneg fun _ _ => expect_nonneg fun _ _ => abs_nonneg _)

/-- Singleton bins are pointwise exact, not just good on average. -/
theorem singleton (hinj : ∀ x y, enc x = enc y →
    fiberOdd (highRows B (k0 b t)) x = fiberOdd (highRows B (k0 b t)) y) :
    Exact enc (decoder t enc) := by
  intro g x
  rw [output, split_lookup t]
  let χ := fiberCharacter (fiberOdd (highRows B (k0 b t)) x) g
  let p := 𝔼 y, if enc y = enc x then (1 : ℝ) else 0
  have hp : 0 < p := by
    unfold p
    rw [Fintype.expect_eq_sum_div_card]
    exact div_pos (sum_pos' (fun _ _ => by positivity) ⟨x, mem_univ _, by simp⟩) (by positivity)
  have he : mean t enc (enc x) g = p * χ := by
    unfold mean fiberQ p
    rw [expect_mul]
    refine expect_congr rfl fun y _ => ?_
    by_cases hy : enc y = enc x
    · simp [hy, hinj y x hy, χ]
    · simp [hy]
  have ha : |χ| = 1 := by
    unfold χ
    rw [fiberCharacter_odd, abs_prod_tableSign]
  have hd : decide (p * χ < 0) = decide (χ < 0) := by
    have h : p * χ < p * 0 ↔ χ < 0 := mul_lt_mul_iff_right₀ hp
    simpa using h
  rw [he, hd, tableSign_decide_eq ha]

variable {t enc}

/-- The support bound is per message; no uniformity of the residual odd sets is assumed. -/
theorem lower (hK : 0 < K) (n : ℕ) (R : Finset (Fin B)) (hR : R = highRows B (k0 b t))
    (hn : R.card = n) (S : Fin m → Finset (Finset (Word b)))
    (hS : ∀ u, (S u).card ≤ K) (hs : ∀ x, fiberOdd R x ∈ S (enc x)) :
    1 / ((3 : ℝ) ^ n * Real.sqrt K) ≤ corr enc (decoder t enc) := by
  subst R
  subst n
  let R := highRows B (k0 b t)
  let p := fiberCoeff univ R enc
  have supp (u : Fin m) (T : Finset (Word b)) (h : ∀ x, enc x = u → fiberOdd R x ≠ T) :
      p u T = 0 := by
    unfold p fiberCoeff
    trans 𝔼 _x : Tuple b B, (0 : ℝ)
    swap
    · simp
    refine expect_congr rfl fun x _ => ?_
    by_cases hu : enc x = u
    · simp [h x hu]
    · simp [hu]
  have total : ∑ u, ∑ T, p u T = 1 := by
    simp only [p, fiberCoeff, ← expect_sum_comm]
    trans 𝔼 _x : Tuple b B, (1 : ℝ)
    swap
    · simp
    refine expect_congr rfl fun x _ => ?_
    convert (Fintype.sum_ite_eq (enc x) (fun _ => (1 : ℝ))) using 1
    refine sum_congr rfl fun u _ => ?_
    by_cases hu : enc x = u <;> simp [hu]
  have per (u : Fin m) : ∑ T, p u T ≤ Real.sqrt K *
      ((3 : ℝ) ^ R.card * 𝔼 g, |mean t enc u g|) := by
    have cs := sum_le_sqrt_card_mul (p u) (S u) K (fun T hT => supp u T (by
      rintro x rfl rfl
      exact hT (hs x))) (hS u)
    refine cs.trans (mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _))
    have hc := sqrt_le_expect_abs (A := Word b) (k := R.card) (p u)
      (fun T hT => supp u T fun x _ he => (not_le.mpr hT) (he ▸ fiberOdd_card_le_card R x))
    refine hc.trans (le_of_eq ?_)
    congr 1
    congr 1
    · ext g
      simp
    funext g
    apply congrArg abs
    simp only [p, fiberCoeff, expect_mul, ← expect_sum_comm, mean, fiberQ]
    refine expect_congr rfl fun x _ => ?_
    simp only [ite_mul, zero_mul, one_mul, Fintype.sum_ite_eq]
    by_cases hu : enc x = u <;> simp [hu, R]
  rw [correlation, div_le_iff₀ (by positivity)]
  have hsum := sum_le_sum (s := univ) (fun u _ => per u)
  rw [total, ← mul_sum, ← mul_sum] at hsum
  exact hsum.trans_eq (by unfold R; ring)

end ParityBins

/-- The actual prefix-probe protocol, with exact ceiling capacity and exactness when
all possible residual characters fit in separate messages. -/
theorem theorem8_parityBins (ht : t ≤ B * b) (hr : 0 ≤ r) :
    ∃ send : Finset (Word b) → Fin (nbins r),
      let enc := fun x : Tuple b B => send (fiberOdd (highRows B (k0 b t)) x)
      let dec := ParityBins.decoder t enc
      (∀ u, ((oddSets b (n0 b B t)).filter fun T => send T = u).card ≤ parityCap b B t r) ∧
      (∀ g u, (dec g u).depth ≤ t) ∧
      1 / ((3 : ℝ) ^ (n0 b B t) * Real.sqrt (parityCap b B t r)) ≤ corr enc dec ∧
      (oddCount (2 ^ b) (n0 b B t) ≤ nbins r → Exact enc dec) := by
  let R := highRows B (k0 b t)
  let S := oddSets b (n0 b B t)
  have hk : k0 b t ≤ B := Nat.div_le_of_le_mul (by rw [Nat.mul_comm]; exact ht)
  have hn : R.card = n0 b B t := highRows_card hk
  have mem (x : Tuple b B) : fiberOdd R x ∈ S := by
    unfold S
    rw [← hn, ← residual_oddSets]
    exact mem_image.mpr ⟨x, mem_univ _, rfl⟩
  have hm : (0 : ℝ) < nbins r := by exact_mod_cast nbins_pos hr
  have hcap : S.card ≤ nbins r * parityCap b B t r := by
    unfold S
    rw [oddSets_card, Nat.mul_comm]
    exact_mod_cast (div_le_iff₀ hm).mp (Nat.le_ceil
      ((oddCount (2 ^ b) (n0 b B t) : ℝ) / nbins r))
  have hpos : 0 < parityCap b B t r := Nat.pos_of_ne_zero fun he => by
    have hs : 0 < S.card := card_pos.mpr ⟨_, mem (fun _ _ => false)⟩
    rw [he, mul_zero] at hcap
    omega
  obtain ⟨send, hsend⟩ := ParityBins.partition S hcap (nbins_pos hr)
  let F (u : Fin (nbins r)) := S.filter fun T => send T = u
  refine ⟨send, hsend, ParityBins.depth t _, ParityBins.lower hpos _ R rfl hn F hsend
    (fun x => mem_filter.mpr ⟨mem x, rfl⟩), fun h => ParityBins.singleton t _ ?_⟩
  intro x y hxy
  have h1 : parityCap b B t r ≤ 1 := by
    rw [parityCap, Nat.ceil_le, Nat.cast_one, div_le_one hm]
    exact_mod_cast h
  exact card_le_one.mp ((hsend (send (fiberOdd R y))).trans h1) _ (mem_filter.mpr ⟨mem x, hxy⟩)
    _ (mem_filter.mpr ⟨mem y, rfl⟩)

theorem Cstar_parity_lower (ht : t ≤ B * b) (hr : 0 ≤ r) :
    1 / ((3 : ℝ) ^ (n0 b B t) * Real.sqrt (parityCap b B t r)) ≤ Cstar b B t r := by
  obtain ⟨send, _, hd, hc, _⟩ := theorem8_parityBins ht hr
  exact hc.trans (le_Cstar ⟨nbins r, _, _, nbins_le r, hd, rfl⟩)

theorem parityBins_no_residual (ht : t ≤ B * b) (hr : 0 ≤ r) (hn : n0 b B t = 0) :
    parityCap b B t r = 1 ∧ ∃ (enc : Tuple b B → Fin (nbins r))
      (dec : Table b → Fin (nbins r) → ProbeTree (Pos b B)),
      (∀ g u, (dec g u).depth ≤ t) ∧ Exact enc dec := by
  have hcount : oddCount (2 ^ b) (n0 b B t) = 1 := by simp [hn, oddCount]
  have hm : (0 : ℝ) < nbins r := by exact_mod_cast nbins_pos hr
  have hfit : oddCount (2 ^ b) (n0 b B t) ≤ nbins r := hcount ▸ nbins_pos hr
  obtain ⟨send, _, hd, _, hex⟩ := theorem8_parityBins ht hr
  refine ⟨le_antisymm ?_ ?_, _, _, hd, hex hfit⟩
  · rw [parityCap, Nat.ceil_le, Nat.cast_one, div_le_one hm]
    exact_mod_cast hfit
  · rw [parityCap, hcount]
    exact Nat.ceil_pos.mpr (by positivity)

#print axioms residual_oddCount
#print axioms logb_oddCount_le
#print axioms theorem8_parityBins
#print axioms Cstar_parity_lower
#print axioms parityBins_no_residual

end

end SelectiveLookup.ReadPrice
