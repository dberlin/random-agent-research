module

public import Thm8_Attain
public import Thm8_Khin
public import Thm8_Exact

/-!
# Theorem 8: attainment

Paper, "Attainment". Read the first `⌊t/b⌋` complete addresses, fixed publicly in advance,
leaving `n₀` rows. Partition the possible residual odd sets into at most `⌊2^r⌋` bins of size
at most `K`; send the bin. Conditional on a bin the unknown product has mean polynomial with
nonnegative coefficients summing to the bin's probability, so interpolation and Bonami give
correlation at least `3^(-n₀) K^(-1/2)`.
-/

set_option autoImplicit false

@[expose] public section

namespace SelectiveLookup

namespace ReadPrice

open Finset Real
open scoped Classical BigOperators

noncomputable section

/-! ### Counting -/

/-- Every element of an odd set is read by one of the rows. -/
theorem fiberOdd_subset_image {b B : ℕ} (R : Finset (Fin B)) (x : Tuple b B) :
    fiberOdd R x ⊆ R.image x := by
  intro a ha
  simp only [fiberOdd, mem_filter] at ha
  obtain ⟨-, hodd⟩ := ha
  obtain ⟨i, hiR, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hodd.pos.ne'
  have hxi : x i = a := by
    by_contra hne
    exact hi (by simp [hne])
  exact mem_image.mpr ⟨i, hiR, hxi⟩

/-- The odd set of a set of rows has at most that many elements. -/
theorem fiberOdd_card_le_card {b B : ℕ} (R : Finset (Fin B)) (x : Tuple b B) :
    (fiberOdd R x).card ≤ R.card :=
  le_trans (card_le_card (fiberOdd_subset_image R x)) (card_image_le)

/-- `∑_{j ≤ n} binom(M,j) ≤ (M/n)^n e^n`. -/
theorem sum_choose_le {M n : ℕ} (hn : 1 ≤ n) (hnM : n ≤ M) :
    ((∑ j ∈ range (n + 1), M.choose j : ℕ) : ℝ) ≤ ((M : ℝ) / n) ^ n * Real.exp n := by
  have hM : 1 ≤ M := le_trans hn hnM
  have hMR : (0 : ℝ) < M := by exact_mod_cast hM
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  set x : ℝ := (n : ℝ) / M with hx
  have hx0 : 0 < x := by rw [hx]; positivity
  have hx1 : x ≤ 1 := by rw [hx, div_le_one hMR]; exact_mod_cast hnM
  have hstep1 : ((∑ j ∈ range (n + 1), M.choose j : ℕ) : ℝ) * x ^ n
      ≤ ∑ j ∈ range (n + 1), (M.choose j : ℝ) * x ^ j := by
    push_cast
    rw [sum_mul]
    refine sum_le_sum fun j hj => ?_
    have hjn : j ≤ n := by have := mem_range.mp hj; omega
    have hpow : x ^ n ≤ x ^ j := pow_le_pow_of_le_one hx0.le hx1 hjn
    have : (0 : ℝ) ≤ (M.choose j : ℝ) := Nat.cast_nonneg _
    nlinarith
  have hstep2 : ∑ j ∈ range (n + 1), (M.choose j : ℝ) * x ^ j
      ≤ ∑ j ∈ range (M + 1), (M.choose j : ℝ) * x ^ j :=
    sum_le_sum_of_subset_of_nonneg
      (by intro j hj; rw [mem_range] at hj ⊢; omega) (fun j _ _ => by positivity)
  have hbin : ∑ j ∈ range (M + 1), (M.choose j : ℝ) * x ^ j = (1 + x) ^ M := by
    rw [show (1 + x : ℝ) = x + 1 by ring, add_pow]
    refine sum_congr rfl fun j _ => ?_
    rw [one_pow, mul_one]
    ring
  have hexp : (1 + x) ^ M ≤ Real.exp n := by
    have h1 : (1 + x) ^ M ≤ (Real.exp x) ^ M :=
      pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp x]) M
    have h2 : (Real.exp x) ^ M = Real.exp ((M : ℝ) * x) := by
      rw [← Real.exp_nat_mul]
    have h3 : (M : ℝ) * x = (n : ℝ) := by rw [hx]; field_simp
    rw [h2, h3] at h1
    exact h1
  have hxpow : (0 : ℝ) < x ^ n := by positivity
  have hfin : ((∑ j ∈ range (n + 1), M.choose j : ℕ) : ℝ) * x ^ n ≤ Real.exp n := by
    linarith [hstep1, hstep2, hbin ▸ hexp]
  have hinv : ((M : ℝ) / n) ^ n = (x ^ n)⁻¹ := by
    rw [hx, ← inv_pow]
    congr 1
    rw [inv_div]
  rw [hinv]
  have hdiv := (le_div_iff₀ hxpow).mpr hfin
  rwa [div_eq_inv_mul] at hdiv

/-- Subsets of the words of size at most `n`. -/
def Small (b n : ℕ) : Finset (Finset (Word b)) :=
  (univ : Finset (Finset (Word b))).filter fun T => T.card ≤ n

theorem mem_Small {b n : ℕ} {T : Finset (Word b)} : T ∈ Small b n ↔ T.card ≤ n := by
  simp [Small]

theorem Small_nonempty (b n : ℕ) : (Small b n).Nonempty :=
  ⟨∅, mem_Small.mpr (by simp)⟩

theorem Small_card (b n : ℕ) : (Small b n).card = ∑ j ∈ range (n + 1), (2 ^ b).choose j := by
  classical
  have hfib : ∀ T ∈ Small b n, T.card ∈ range (n + 1) := by
    intro T hT
    rw [mem_range]
    have := mem_Small.mp hT
    omega
  rw [card_eq_sum_card_fiberwise hfib]
  refine sum_congr rfl fun j hj => ?_
  have hjn : j ≤ n := by have := mem_range.mp hj; omega
  have hset : (Small b n).filter (fun T => T.card = j) = powersetCard j (univ : Finset (Word b)) := by
    ext T
    simp only [mem_filter, mem_Small, mem_powersetCard_univ]
    constructor
    · rintro ⟨-, h⟩; exact h
    · intro h; exact ⟨h ▸ hjn, h⟩
  rw [hset, card_powersetCard, card_univ]
  congr 1
  simp

/-! ### Cauchy-Schwarz on a small support -/

theorem sum_le_sqrt_card_mul {A : Type*} [Fintype A] (p : Finset A → ℝ)
    (S : Finset (Finset A)) (K : ℕ) (hsupp : ∀ T, T ∉ S → p T = 0) (hK : S.card ≤ K) :
    (∑ T, p T) ≤ Real.sqrt K * Real.sqrt (∑ T, p T ^ 2) := by
  have hS : ∑ T ∈ S, p T = ∑ T, p T :=
    sum_subset (subset_univ S) fun T _ hT => hsupp T hT
  have hcs : (∑ T ∈ S, p T) ^ 2 ≤ (S.card : ℝ) * ∑ T ∈ S, p T ^ 2 :=
    sq_sum_le_card_mul_sum_sq
  have hsub : ∑ T ∈ S, p T ^ 2 ≤ ∑ T, p T ^ 2 :=
    sum_le_sum_of_subset_of_nonneg (subset_univ S) fun T _ _ => sq_nonneg _
  have hq : (0 : ℝ) ≤ ∑ T, p T ^ 2 := sum_nonneg fun T _ => sq_nonneg _
  have hKR : (S.card : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
  have hcs2 : (∑ T, p T) ^ 2 ≤ (K : ℝ) * ∑ T, p T ^ 2 := by
    rw [← hS]
    nlinarith [hcs, hsub, hq, sum_nonneg (fun (T : Finset A) (_ : T ∈ S) => sq_nonneg (p T))]
  calc (∑ T, p T) ≤ |∑ T, p T| := le_abs_self _
    _ = Real.sqrt ((∑ T, p T) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
    _ ≤ Real.sqrt ((K : ℝ) * ∑ T, p T ^ 2) := Real.sqrt_le_sqrt hcs2
    _ = Real.sqrt K * Real.sqrt (∑ T, p T ^ 2) := Real.sqrt_mul (Nat.cast_nonneg _) _

/-! ### Signs -/

theorem tableSign_xor (a c : Bool) : tableSign (xor a c) = tableSign a * tableSign c := by
  cases a <;> cases c <;> norm_num [tableSign]

theorem tableSign_decide_mul (z : ℝ) : tableSign (decide (z < 0)) * z = |z| := by
  by_cases h : z < 0
  · rw [abs_of_neg h]
    simp only [h, decide_true, tableSign]
    norm_num
  · rw [abs_of_nonneg (by linarith [not_lt.mp h])]
    simp only [h, decide_false, tableSign]
    norm_num

theorem tableSign_decide_eq {z : ℝ} (h : |z| = 1) : tableSign (decide (z < 0)) = z := by
  have hz := tableSign_decide_mul z
  rw [h] at hz
  rcases abs_eq (by norm_num : (0:ℝ) ≤ 1) |>.mp h with h1 | h1 <;>
    rw [h1] at hz ⊢ <;> linarith

theorem abs_prod_tableSign {b B : ℕ} (s : Finset (Fin B)) (g : Table b) (x : Tuple b B) :
    |∏ i ∈ s, tableSign (g (x i))| = 1 := by
  rw [abs_prod]
  simp [abs_tableSign]

/-! ### The construction -/

/-- Rows whose addresses are read in advance. -/
def lowRows (B k : ℕ) : Finset (Fin B) := univ.filter fun i => (i : ℕ) < k

/-- The remaining rows. -/
def highRows (B k : ℕ) : Finset (Fin B) := univ.filter fun i => ¬ ((i : ℕ) < k)

/-- The positions read in advance. -/
def lowList (b B k : ℕ) : List (Pos b B) :=
  ((lowRows B k) ×ˢ (univ : Finset (Fin b))).toList

theorem lowRows_card {B k : ℕ} (h : k ≤ B) : (lowRows B k).card = k := by
  have himg : (lowRows B k).image (Fin.val) = range k := by
    ext j
    simp only [mem_image, mem_range, lowRows, mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨i, hi, rfl⟩; exact hi
    · intro hj; exact ⟨⟨j, by omega⟩, by simpa using hj, rfl⟩
  calc (lowRows B k).card = ((lowRows B k).image Fin.val).card :=
        (card_image_of_injective _ Fin.val_injective).symm
    _ = (range k).card := by rw [himg]
    _ = k := card_range k

theorem lowRows_card_le (B k : ℕ) : (lowRows B k).card ≤ k := by
  rcases le_or_gt k B with h | h
  · exact (lowRows_card h).le
  · have : (lowRows B k).card ≤ B := by simpa using card_le_univ (lowRows B k)
    omega

theorem highRows_card {B k : ℕ} (h : k ≤ B) : (highRows B k).card = B - k := by
  have hadd := Finset.card_filter_add_card_filter_not (s := (univ : Finset (Fin B)))
    (p := fun i => (i : ℕ) < k)
  rw [card_univ, Fintype.card_fin] at hadd
  have hl : (univ.filter fun i : Fin B => (i : ℕ) < k).card = k := lowRows_card h
  rw [hl] at hadd
  rw [highRows]
  omega

theorem lowList_length (b B k : ℕ) : (lowList b B k).length = (lowRows B k).card * b := by
  rw [lowList, Finset.length_toList, card_product, card_univ, Fintype.card_fin]

theorem mem_lowList {b B k : ℕ} {i : Fin B} {j : Fin b} (hi : i ∈ lowRows B k) :
    (i, j) ∈ lowList b B k := by
  rw [lowList, Finset.mem_toList, mem_product]
  exact ⟨hi, mem_univ _⟩

/-- Address prefix read in advance, as a function of the probed bits. -/
theorem prod_lowRows_eq {b B k : ℕ} (g : Table b) (x : Tuple b B)
    (w : Pos b B → Bool) (hw : ∀ p ∈ lowList b B k, w p = bits x p) :
    (∏ i ∈ lowRows B k, tableSign (g (fun j => w (i, j))))
      = ∏ i ∈ lowRows B k, tableSign (g (x i)) := by
  refine prod_congr rfl fun i hi => ?_
  have heq : (fun j => w (i, j)) = x i := by
    funext j
    have := hw (i, j) (mem_lowList hi)
    simpa [bits] using this
  rw [heq]

/-! ### Bins -/

/-- The number of messages used. -/
def nbins (r : ℝ) : ℕ := ⌊(2 : ℝ) ^ r⌋₊

/-- The number of rows read in advance. -/
def k0 (b t : ℕ) : ℕ := t / b

/-- The number of rows left unread. -/
def n0 (b B t : ℕ) : ℕ := B - t / b

/-- The number of candidate residual odd sets. -/
def capN (b B t : ℕ) : ℕ := (Small b (n0 b B t)).card

/-- The bin capacity. -/
def binCap (b B t : ℕ) (r : ℝ) : ℕ := (capN b B t - 1) / nbins r + 1

theorem nbins_pos {r : ℝ} (hr : 0 ≤ r) : 0 < nbins r := by
  rw [nbins]
  refine Nat.lt_of_lt_of_le Nat.zero_lt_one (Nat.le_floor ?_)
  rw [Nat.cast_one]
  calc (1 : ℝ) = (2 : ℝ) ^ (0 : ℝ) := (Real.rpow_zero 2).symm
    _ ≤ (2 : ℝ) ^ r := Real.rpow_le_rpow_of_exponent_le (by norm_num) hr

theorem nbins_le (r : ℝ) : ((nbins r : ℕ) : ℝ) ≤ (2 : ℝ) ^ r :=
  Nat.floor_le (by positivity)

theorem capN_pos (b B t : ℕ) : 0 < capN b B t := card_pos.mpr (Small_nonempty _ _)

theorem binCap_pos (b B t : ℕ) (r : ℝ) : 0 < binCap b B t r := by
  rw [binCap]; exact Nat.succ_pos _

theorem capN_le_binCap_mul {r : ℝ} (hr : 0 ≤ r) (b B t : ℕ) :
    capN b B t ≤ binCap b B t r * nbins r := by
  have hm := nbins_pos (r := r) hr
  have h1 := capN_pos b B t
  have h2 : capN b B t - 1 < ((capN b B t - 1) / nbins r + 1) * nbins r :=
    (Nat.div_lt_iff_lt_mul hm).mp (Nat.lt_succ_self _)
  rw [binCap]
  omega

/-- The index of a candidate odd set. -/
def smallIdx (b B t : ℕ) (T : Finset (Word b)) : ℕ :=
  if h : T ∈ Small b (n0 b B t) then
    (((Small b (n0 b B t)).equivFin ⟨T, h⟩ : Fin (Small b (n0 b B t)).card) : ℕ)
  else 0

/-- The bin of a candidate odd set. -/
def binOf (b B t : ℕ) (r : ℝ) (T : Finset (Word b)) : ℕ :=
  smallIdx b B t T / binCap b B t r

theorem smallIdx_eq {b B t : ℕ} {T : Finset (Word b)} (hT : T ∈ Small b (n0 b B t)) :
    smallIdx b B t T
      = (((Small b (n0 b B t)).equivFin ⟨T, hT⟩ : Fin (Small b (n0 b B t)).card) : ℕ) := by
  rw [smallIdx]
  simp [hT]

theorem smallIdx_lt {b B t : ℕ} {T : Finset (Word b)} (hT : T ∈ Small b (n0 b B t)) :
    smallIdx b B t T < capN b B t := by
  rw [smallIdx_eq hT]
  exact Fin.isLt _

theorem binOf_lt {b B t : ℕ} {r : ℝ} (hr : 0 ≤ r) (T : Finset (Word b)) :
    binOf b B t r T < nbins r := by
  have hc := binCap_pos b B t r
  rw [binOf]
  refine (Nat.div_lt_iff_lt_mul hc).mpr ?_
  by_cases hT : T ∈ Small b (n0 b B t)
  · have h1 := smallIdx_lt hT
    have h2 := capN_le_binCap_mul hr b B t
    calc smallIdx b B t T < capN b B t := h1
      _ ≤ binCap b B t r * nbins r := h2
      _ = nbins r * binCap b B t r := by ring
  · have : smallIdx b B t T = 0 := by rw [smallIdx]; simp [hT]
    have hm := nbins_pos (r := r) hr
    have := Nat.mul_pos hm hc
    omega

theorem binFiber_card_le {b B t : ℕ} {r : ℝ} (u : ℕ) :
    ((Small b (n0 b B t)).filter (fun T => binOf b B t r T = u)).card ≤ binCap b B t r := by
  have hc := binCap_pos b B t r
  have hmem : ∀ T ∈ (Small b (n0 b B t)).filter (fun T => binOf b B t r T = u),
      smallIdx b B t T ∈ Finset.Ico (u * binCap b B t r) (u * binCap b B t r + binCap b B t r) := by
    intro T hT
    rw [mem_filter] at hT
    have hu : smallIdx b B t T / binCap b B t r = u := hT.2
    have h1 : u * binCap b B t r ≤ smallIdx b B t T := by
      conv_lhs => rw [← hu]
      exact Nat.div_mul_le_self _ _
    have h2 : smallIdx b B t T < (u + 1) * binCap b B t r :=
      (Nat.div_lt_iff_lt_mul hc).mp (by rw [hu]; omega)
    have h3 : (u + 1) * binCap b B t r = u * binCap b B t r + binCap b B t r := by ring
    rw [Finset.mem_Ico]
    omega
  have hinj : Set.InjOn (smallIdx b B t)
      ((Small b (n0 b B t)).filter (fun T => binOf b B t r T = u)) := by
    intro T hT T' hT' h
    rw [Finset.mem_coe, mem_filter] at hT hT'
    have hTs : T ∈ Small b (n0 b B t) := hT.1
    have hTs' : T' ∈ Small b (n0 b B t) := hT'.1
    rw [smallIdx_eq hTs, smallIdx_eq hTs'] at h
    have h2 := (Small b (n0 b B t)).equivFin.injective (Fin.val_injective h)
    exact congrArg Subtype.val h2
  refine le_trans (card_le_card_of_injOn (smallIdx b B t) hmem hinj) ?_
  rw [Nat.card_Ico]
  omega

/-! ### Encoder and decoder -/

/-- The encoder: the bin of the residual odd set. -/
def encBin (b B t : ℕ) (r : ℝ) (hr : 0 ≤ r) (x : Tuple b B) : Fin (nbins r) :=
  ⟨binOf b B t r (fiberOdd (highRows B (k0 b t)) x), binOf_lt hr _⟩

/-- The coefficients of the conditional mean character. -/
def tailCoeff (b B t : ℕ) (r : ℝ) (hr : 0 ≤ r) (u : Fin (nbins r)) (T : Finset (Word b)) : ℝ :=
  𝔼 x : Tuple b B,
    if encBin b B t r hr x = u ∧ fiberOdd (highRows B (k0 b t)) x = T then 1 else 0

/-- The conditional mean of the unknown product. -/
def tailPoly (b B t : ℕ) (r : ℝ) (hr : 0 ≤ r) (u : Fin (nbins r)) (g : Table b) : ℝ :=
  ∑ T, tailCoeff b B t r hr u T * fiberCharacter T g

/-- The decoder: read the first rows, then predict the sign of the conditional mean. -/
def decBin (b B t : ℕ) (r : ℝ) (hr : 0 ≤ r) (g : Table b) (u : Fin (nbins r)) :
    ProbeTree (Pos b B) :=
  listTree (fun w => xor (decide (tailPoly b B t r hr u g < 0))
      (decide ((∏ i ∈ lowRows B (k0 b t), tableSign (g (fun j => w (i, j)))) < 0)))
    (lowList b B (k0 b t)) (fun _ => false)

theorem decBin_depth {b B t : ℕ} {r : ℝ} (hr : 0 ≤ r) (g : Table b)
    (u : Fin (nbins r)) : (decBin b B t r hr g u).depth ≤ t := by
  rw [decBin, listTree_depth, lowList_length]
  calc (lowRows B (k0 b t)).card * b ≤ k0 b t * b :=
        Nat.mul_le_mul_right _ (lowRows_card_le _ _)
    _ ≤ t := by rw [k0]; exact Nat.div_mul_le_self t b

theorem decBin_eval {b B t : ℕ} {r : ℝ} (hr : 0 ≤ r) (g : Table b) (u : Fin (nbins r))
    (x : Tuple b B) :
    tableSign ((decBin b B t r hr g u).eval (bits x))
      = tableSign (decide (tailPoly b B t r hr u g < 0))
        * ∏ i ∈ lowRows B (k0 b t), tableSign (g (x i)) := by
  have hw : ∀ p ∈ lowList b B (k0 b t),
      (fun q => if q ∈ lowList b B (k0 b t) then bits x q else false) p = bits x p := by
    intro p hp
    simp [hp]
  rw [decBin, listTree_eval, tableSign_xor, prod_lowRows_eq g x _ hw,
    tableSign_decide_eq (abs_prod_tableSign _ g x)]

theorem tailPoly_eq {b B t : ℕ} {r : ℝ} (hr : 0 ≤ r) (u : Fin (nbins r)) (g : Table b) :
    tailPoly b B t r hr u g
      = 𝔼 x : Tuple b B, if encBin b B t r hr x = u then
          fiberCharacter (fiberOdd (highRows B (k0 b t)) x) g else 0 := by
  rw [tailPoly]
  simp only [tailCoeff, Finset.expect_mul, ← Finset.expect_sum_comm]
  refine expect_congr rfl fun x _ => ?_
  simp only [ite_mul, zero_mul, one_mul]
  by_cases hu : encBin b B t r hr x = u
  · simp only [hu, true_and]
    exact Fintype.sum_ite_eq _ _
  · simp [hu]

/-! ### The correlation of the construction -/

theorem tailCoeff_nonneg {b B t : ℕ} {r : ℝ} (hr : 0 ≤ r) (u : Fin (nbins r))
    (T : Finset (Word b)) : 0 ≤ tailCoeff b B t r hr u T :=
  expect_nonneg fun x _ => by positivity

theorem tailCoeff_supp {b B t : ℕ} {r : ℝ} (hr : 0 ≤ r) (hkB : k0 b t ≤ B)
    (u : Fin (nbins r)) {T : Finset (Word b)}
    (hT : T ∉ (Small b (n0 b B t)).filter (fun T => binOf b B t r T = (u : ℕ))) :
    tailCoeff b B t r hr u T = 0 := by
  have hz : ∀ x : Tuple b B,
      (if encBin b B t r hr x = u ∧ fiberOdd (highRows B (k0 b t)) x = T then (1 : ℝ) else 0)
        = 0 := by
    intro x
    refine ite_eq_right_iff.mpr ?_
    rintro ⟨hu, hodd⟩
    refine absurd (mem_filter.mpr ⟨?_, ?_⟩) hT
    · refine mem_Small.mpr ?_
      rw [← hodd]
      have h1 := fiberOdd_card_le_card (highRows B (k0 b t)) x
      rw [highRows_card hkB] at h1
      exact h1
    · have := congrArg Fin.val hu
      rw [encBin] at this
      rw [← hodd]
      exact this
  rw [tailCoeff]
  simp [hz]

theorem tailCoeff_card {b B t : ℕ} {r : ℝ} (hr : 0 ≤ r) (hkB : k0 b t ≤ B)
    (u : Fin (nbins r)) {T : Finset (Word b)} (h : n0 b B t < T.card) :
    tailCoeff b B t r hr u T = 0 := by
  refine tailCoeff_supp hr hkB u ?_
  intro hc
  have := mem_Small.mp (mem_filter.mp hc).1
  omega

theorem tailCoeff_total {b B t : ℕ} {r : ℝ} (hr : 0 ≤ r) :
    ∑ u, ∑ T, tailCoeff b B t r hr u T = 1 := by
  have h1 : ∀ x : Tuple b B, (∑ u : Fin (nbins r), ∑ T : Finset (Word b),
      (if encBin b B t r hr x = u ∧ fiberOdd (highRows B (k0 b t)) x = T then (1 : ℝ) else 0))
      = 1 := by
    intro x
    have hinner : ∀ u : Fin (nbins r), (∑ T : Finset (Word b),
        (if encBin b B t r hr x = u then
          (if fiberOdd (highRows B (k0 b t)) x = T then (1 : ℝ) else 0) else 0))
        = if encBin b B t r hr x = u then (1 : ℝ) else 0 := by
      intro u
      by_cases hu : encBin b B t r hr x = u
      · simp only [hu, ite_true]
        exact Fintype.sum_ite_eq _ _
      · simp [hu]
    simp only [ite_and, hinner]
    exact Fintype.sum_ite_eq _ _
  simp only [tailCoeff, ← Finset.expect_sum_comm]
  rw [expect_congr rfl (fun x _ => h1 x)]
  simp

theorem expect_x_eq {b B t : ℕ} {r : ℝ} (hr : 0 ≤ r) (g : Table b) :
    (𝔼 x : Tuple b B, tableSign ((decBin b B t r hr g (encBin b B t r hr x)).eval (bits x))
        * lookupSign g x)
      = ∑ u, |tailPoly b B t r hr u g| := by
  have hpt : ∀ x : Tuple b B,
      tableSign ((decBin b B t r hr g (encBin b B t r hr x)).eval (bits x)) * lookupSign g x
        = tableSign (decide (tailPoly b B t r hr (encBin b B t r hr x) g < 0))
          * fiberCharacter (fiberOdd (highRows B (k0 b t)) x) g := by
    intro x
    rw [decBin_eval]
    have hsplit : lookupSign g x
        = (∏ i ∈ lowRows B (k0 b t), tableSign (g (x i)))
          * fiberCharacter (fiberOdd (highRows B (k0 b t)) x) g := by
      rw [fiberCharacter_odd, lookupSign, lowRows, highRows]
      exact (prod_filter_mul_prod_filter_not univ _ _).symm
    rw [hsplit]
    have habs := abs_prod_tableSign (lowRows B (k0 b t)) g x
    have hsq : (∏ i ∈ lowRows B (k0 b t), tableSign (g (x i))) ^ 2 = 1 := by
      have h := sq_abs (∏ i ∈ lowRows B (k0 b t), tableSign (g (x i)))
      rw [habs] at h
      rw [← h]
      norm_num
    set Λ : ℝ := ∏ i ∈ lowRows B (k0 b t), tableSign (g (x i))
    set sg : ℝ := tableSign (decide (tailPoly b B t r hr (encBin b B t r hr x) g < 0))
    set χ : ℝ := fiberCharacter (fiberOdd (highRows B (k0 b t)) x) g
    calc sg * Λ * (Λ * χ) = sg * Λ ^ 2 * χ := by ring
      _ = sg * χ := by rw [hsq]; ring
  rw [expect_congr rfl (fun x _ => hpt x)]
  have hexp : ∀ x : Tuple b B,
      tableSign (decide (tailPoly b B t r hr (encBin b B t r hr x) g < 0))
        * fiberCharacter (fiberOdd (highRows B (k0 b t)) x) g
      = ∑ u : Fin (nbins r), (if encBin b B t r hr x = u then
          tableSign (decide (tailPoly b B t r hr u g < 0))
            * fiberCharacter (fiberOdd (highRows B (k0 b t)) x) g else 0) := by
    intro x
    exact (Fintype.sum_ite_eq (encBin b B t r hr x)
      (fun u => tableSign (decide (tailPoly b B t r hr u g < 0))
        * fiberCharacter (fiberOdd (highRows B (k0 b t)) x) g)).symm
  rw [expect_congr rfl (fun x _ => hexp x), Finset.expect_sum_comm]
  refine sum_congr rfl fun u _ => ?_
  have hu2 : (𝔼 x : Tuple b B, if encBin b B t r hr x = u then
      tableSign (decide (tailPoly b B t r hr u g < 0)) *
        fiberCharacter (fiberOdd (highRows B (k0 b t)) x) g else 0)
      = tableSign (decide (tailPoly b B t r hr u g < 0)) * tailPoly b B t r hr u g := by
    rw [tailPoly_eq, Finset.mul_expect]
    refine expect_congr rfl fun x _ => ?_
    by_cases hu : encBin b B t r hr x = u <;> simp [hu]
  rw [hu2, tableSign_decide_mul]

/-- The attainment bound. -/
theorem Cstar_lower {b B t : ℕ} {r : ℝ} (hr : 0 ≤ r) (ht : t ≤ B * b) :
    1 / ((3 : ℝ) ^ (n0 b B t) * Real.sqrt (binCap b B t r)) ≤ Cstar b B t r := by
  have hkB : k0 b t ≤ B := by
    rw [k0]
    exact Nat.div_le_of_le_mul (by rw [Nat.mul_comm]; exact ht)
  have hDpos : (0 : ℝ) < (3 : ℝ) ^ (n0 b B t) := by positivity
  have hKpos : (0 : ℝ) < Real.sqrt (binCap b B t r) := by
    refine Real.sqrt_pos.mpr ?_
    exact_mod_cast binCap_pos b B t r
  have hbin : ∀ u : Fin (nbins r),
      ∑ T, tailCoeff b B t r hr u T
        ≤ Real.sqrt (binCap b B t r) *
            ((3 : ℝ) ^ (n0 b B t) * 𝔼 g : Table b, |tailPoly b B t r hr u g|) := by
    intro u
    have h1 : ∑ T, tailCoeff b B t r hr u T
        ≤ Real.sqrt (binCap b B t r) * Real.sqrt (∑ T, tailCoeff b B t r hr u T ^ 2) :=
      sum_le_sqrt_card_mul _ _ _ (fun T hT => tailCoeff_supp hr hkB u hT)
        (binFiber_card_le (u : ℕ))
    have h2 := sqrt_le_expect_abs (A := Word b) (k := n0 b B t)
      (fun T => tailCoeff b B t r hr u T) (fun T hT => tailCoeff_card hr hkB u hT)
    have h3 : Real.sqrt (∑ T, tailCoeff b B t r hr u T ^ 2)
        ≤ (3 : ℝ) ^ (n0 b B t) * 𝔼 g : Table b, |tailPoly b B t r hr u g| := by
      simp only [tailPoly]
      refine le_trans h2 (le_of_eq ?_)
      congr 1
      congr 1
      ext g
      simp
    exact le_trans h1 (mul_le_mul_of_nonneg_left h3 (Real.sqrt_nonneg _))
  have hmem : corr (encBin b B t r hr) (decBin b B t r hr) ∈ achievable b B t r :=
    ⟨nbins r, encBin b B t r hr, decBin b B t r hr, nbins_le r,
      fun g u => decBin_depth hr g u, rfl⟩
  have hcorr : corr (encBin b B t r hr) (decBin b B t r hr)
      = 𝔼 g : Table b, ∑ u, |tailPoly b B t r hr u g| := by
    rw [corr, expect_congr rfl (fun g _ => expect_x_eq hr g)]
    exact abs_of_nonneg (expect_nonneg fun g _ => sum_nonneg fun u _ => abs_nonneg _)
  refine le_trans ?_ (le_Cstar hmem)
  rw [hcorr, Finset.expect_sum_comm]
  have htot : (1 : ℝ) ≤ Real.sqrt (binCap b B t r) *
      ((3 : ℝ) ^ (n0 b B t) * ∑ u, 𝔼 g : Table b, |tailPoly b B t r hr u g|) := by
    calc (1 : ℝ) = ∑ u, ∑ T, tailCoeff b B t r hr u T := (tailCoeff_total hr).symm
      _ ≤ ∑ u : Fin (nbins r), Real.sqrt (binCap b B t r) *
            ((3 : ℝ) ^ (n0 b B t) * 𝔼 g : Table b, |tailPoly b B t r hr u g|) :=
          sum_le_sum fun u _ => hbin u
      _ = Real.sqrt (binCap b B t r) *
            ((3 : ℝ) ^ (n0 b B t) * ∑ u, 𝔼 g : Table b, |tailPoly b B t r hr u g|) := by
          rw [← Finset.mul_sum, ← Finset.mul_sum]
  rw [div_le_iff₀ (by positivity)]
  nlinarith [htot, hDpos, hKpos]

/-! ### Numerics for the bin capacity -/

theorem log_le_div_e {z : ℝ} (hz : 0 < z) : Real.log z ≤ z / Real.exp 1 := by
  have h := Real.log_le_sub_one_of_pos (x := z / Real.exp 1) (by positivity)
  rw [Real.log_div (ne_of_gt hz) (ne_of_gt (Real.exp_pos 1)), Real.log_exp] at h
  linarith

theorem capN_le_pow (b B t : ℕ) : (capN b B t : ℝ) ≤ (2 : ℝ) ^ (2 ^ b) := by
  have h1 : capN b B t ≤ Fintype.card (Finset (Word b)) := by
    rw [capN, ← card_univ]
    exact card_le_univ _
  rw [Fintype.card_finset, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at h1
  exact_mod_cast h1

theorem capN_le_exp {b B t : ℕ} (hb : 1 ≤ b) (hn1 : 1 ≤ n0 b B t) (hnM : n0 b B t ≤ 2 ^ b) :
    (capN b B t : ℝ) ≤ Real.exp ((n0 b B t : ℝ) * Real.log b
      + (2 : ℝ) ^ b / ((b : ℝ) * Real.exp 1) + (n0 b B t : ℝ)) := by
  have hbR : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
  have hnR : (0 : ℝ) < (n0 b B t : ℝ) := by exact_mod_cast hn1
  have hMR : (0 : ℝ) < (2 : ℝ) ^ b := by positivity
  have hsum : (capN b B t : ℝ)
      ≤ (((2 ^ b : ℕ) : ℝ) / (n0 b B t : ℝ)) ^ (n0 b B t) * Real.exp (n0 b B t) := by
    rw [capN, Small_card]
    exact sum_choose_le hn1 hnM
  have hcast : (((2 ^ b : ℕ) : ℝ)) = (2 : ℝ) ^ b := by push_cast; ring
  rw [hcast] at hsum
  have hpow : (((2 : ℝ) ^ b) / (n0 b B t : ℝ)) ^ (n0 b B t)
      = Real.exp ((n0 b B t : ℝ) * Real.log (((2 : ℝ) ^ b) / (n0 b B t : ℝ))) := by
    rw [Real.exp_nat_mul, Real.exp_log (by positivity)]
  have hsplit : Real.log (((2 : ℝ) ^ b) / (n0 b B t : ℝ))
      = Real.log b + Real.log (((2 : ℝ) ^ b) / ((b : ℝ) * (n0 b B t : ℝ))) := by
    rw [Real.log_div (by positivity) (by positivity),
      Real.log_div (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity)]
    ring
  have hkey : (n0 b B t : ℝ) * Real.log (((2 : ℝ) ^ b) / ((b : ℝ) * (n0 b B t : ℝ)))
      ≤ (2 : ℝ) ^ b / ((b : ℝ) * Real.exp 1) := by
    have h := log_le_div_e (z := ((2 : ℝ) ^ b) / ((b : ℝ) * (n0 b B t : ℝ))) (by positivity)
    have h2 := mul_le_mul_of_nonneg_left h hnR.le
    refine h2.trans (le_of_eq ?_)
    field_simp
  calc (capN b B t : ℝ)
      ≤ (((2 : ℝ) ^ b) / (n0 b B t : ℝ)) ^ (n0 b B t) * Real.exp (n0 b B t) := hsum
    _ = Real.exp ((n0 b B t : ℝ) * Real.log (((2 : ℝ) ^ b) / (n0 b B t : ℝ))
          + (n0 b B t : ℝ)) := by rw [hpow, ← Real.exp_add]
    _ ≤ Real.exp ((n0 b B t : ℝ) * Real.log b
          + (2 : ℝ) ^ b / ((b : ℝ) * Real.exp 1) + (n0 b B t : ℝ)) := by
        refine Real.exp_le_exp.mpr ?_
        rw [hsplit, mul_add]
        linarith [hkey]

theorem nbins_ge {r : ℝ} (hr : 0 ≤ r) : (2 : ℝ) ^ r / 2 ≤ (nbins r : ℝ) := by
  have hy : (1 : ℝ) ≤ (2 : ℝ) ^ r := by
    calc (1 : ℝ) = (2 : ℝ) ^ (0 : ℝ) := (Real.rpow_zero 2).symm
      _ ≤ (2 : ℝ) ^ r := Real.rpow_le_rpow_of_exponent_le (by norm_num) hr
  rcases le_or_gt (2 : ℝ) ((2 : ℝ) ^ r) with h2 | h2
  · have hlt : (2 : ℝ) ^ r - 1 < (nbins r : ℝ) := by
      have := Nat.lt_floor_add_one ((2 : ℝ) ^ r)
      rw [nbins]
      linarith
    linarith
  · have h1 : (1 : ℝ) ≤ (nbins r : ℝ) := by
      have : 1 ≤ nbins r := nbins_pos hr
      exact_mod_cast this
    linarith

theorem binCap_le {b B t : ℕ} {r : ℝ} (hr : 0 ≤ r) :
    (binCap b B t r : ℝ) ≤ 2 * (capN b B t : ℝ) / (2 : ℝ) ^ r + 1 := by
  have hnb : (0 : ℝ) < (nbins r : ℝ) := by
    have := nbins_pos (r := r) hr
    exact_mod_cast this
  have hy : (0 : ℝ) < (2 : ℝ) ^ r := by positivity
  have h1 : ((((capN b B t - 1) / nbins r : ℕ)) : ℝ) ≤ ((capN b B t - 1 : ℕ) : ℝ) / (nbins r : ℝ) :=
    Nat.cast_div_le
  have h2 : ((capN b B t - 1 : ℕ) : ℝ) ≤ (capN b B t : ℝ) := by
    have : capN b B t - 1 ≤ capN b B t := Nat.sub_le _ _
    exact_mod_cast this
  have h3 : (capN b B t : ℝ) / (nbins r : ℝ) ≤ 2 * (capN b B t : ℝ) / (2 : ℝ) ^ r := by
    rw [div_le_div_iff₀ hnb (by positivity)]
    have hge := nbins_ge (r := r) hr
    have hc : (0 : ℝ) ≤ (capN b B t : ℝ) := Nat.cast_nonneg _
    nlinarith [hge, hc]
  have h4 : (binCap b B t r : ℝ) = ((((capN b B t - 1) / nbins r : ℕ)) : ℝ) + 1 := by
    rw [binCap]; push_cast; ring
  rw [h4]
  have h5 : ((capN b B t - 1 : ℕ) : ℝ) / (nbins r : ℝ) ≤ (capN b B t : ℝ) / (nbins r : ℝ) := by
    gcongr
  linarith [h1, h5, h3]

theorem Cstar_pos {b B t : ℕ} {r : ℝ} (hr : 0 ≤ r) (ht : t ≤ B * b) : 0 < Cstar b B t r := by
  refine lt_of_lt_of_le ?_ (Cstar_lower hr ht)
  have h1 : (0 : ℝ) < (3 : ℝ) ^ (n0 b B t) := by positivity
  have h2 : (0 : ℝ) < Real.sqrt (binCap b B t r) := by
    refine Real.sqrt_pos.mpr ?_
    exact_mod_cast binCap_pos b B t r
  positivity

theorem logb_Cstar_lower {b B t : ℕ} {r : ℝ} (hr : 0 ≤ r) (ht : t ≤ B * b) :
    -((n0 b B t : ℝ) * Real.logb 2 3) - Real.logb 2 (binCap b B t r) / 2
      ≤ Real.logb 2 (Cstar b B t r) := by
  have h1 : (0 : ℝ) < (3 : ℝ) ^ (n0 b B t) := by positivity
  have hcb : (0 : ℝ) < (binCap b B t r : ℝ) := by exact_mod_cast binCap_pos b B t r
  have h2 : (0 : ℝ) < Real.sqrt (binCap b B t r) := Real.sqrt_pos.mpr hcb
  have hval : Real.logb 2 (1 / ((3 : ℝ) ^ (n0 b B t) * Real.sqrt (binCap b B t r)))
      = -((n0 b B t : ℝ) * Real.logb 2 3) - Real.logb 2 (binCap b B t r) / 2 := by
    rw [one_div, Real.logb_inv, Real.logb_mul (by positivity) (by positivity)]
    simp only [Real.logb]
    rw [Real.log_pow, Real.log_sqrt hcb.le]
    have hl2 : Real.log 2 ≠ 0 := ne_of_gt (Real.log_pos (by norm_num))
    field_simp
    ring
  rw [← hval]
  exact Real.logb_le_logb_of_le (by norm_num) (by positivity) (Cstar_lower hr ht)

end

end ReadPrice

end SelectiveLookup
