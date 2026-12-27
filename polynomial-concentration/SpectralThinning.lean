module

public import JumpModal
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Data.Nat.Choose.Bounds
public import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
public import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
namespace SpectralThinning
open Finset JumpCharge
open scoped BigOperators RealInnerProductSpace

variable {I : Type*} [DecidableEq I] {H R : Finset I} {p : ℝ}

/-- Mark the sites of `H` independently at rate `p`. The marked set `B` is removed. -/
def splitAvg (H : Finset I) (p : ℝ) (f : Finset I → ℝ) : ℝ :=
  ∑ B ∈ H.powerset, p ^ B.card * (1 - p) ^ (H.card - B.card) * f B

omit [DecidableEq I] in
theorem split_mono (hp : 0 ≤ p) (hp' : p ≤ 1) {f g : Finset I → ℝ}
    (h : ∀ B ∈ H.powerset, f B ≤ g B) : splitAvg H p f ≤ splitAvg H p g := by
  have : 0 ≤ 1 - p := sub_nonneg.mpr hp'
  exact sum_le_sum fun B hB => mul_le_mul_of_nonneg_left (h B hB) (by positivity)

theorem split_insert {i : I} (hi : i ∉ H) (p : ℝ) (f : Finset I → ℝ) :
    splitAvg (insert i H) p f = (1-p) * splitAvg H p f +
      p * splitAvg H p (fun B => f (insert i B)) := by
  unfold splitAvg
  rw [sum_powerset_insert hi, mul_sum, mul_sum, card_insert_of_notMem hi]
  congr 1
  · apply sum_congr rfl
    intro B hB
    have h := card_le_card (mem_powerset.mp hB)
    rw [show H.card + 1 - B.card = H.card - B.card + 1 by omega, pow_succ]
    ring
  · apply sum_congr rfl
    intro B hB
    rw [card_insert_of_notMem (notMem_mono (mem_powerset.mp hB) hi),
      Nat.add_sub_add_right, pow_succ]
    ring

theorem split_const (H : Finset I) (p c : ℝ) : splitAvg H p (fun _ => c) = c := by
  induction H using Finset.induction_on with
  | empty => simp [splitAvg]
  | insert i H hi ih => rw [split_insert hi, ih]; ring

omit [DecidableEq I] in
theorem split_add (H : Finset I) (p : ℝ) (f g : Finset I → ℝ) :
    splitAvg H p (fun B => f B + g B) = splitAvg H p f + splitAvg H p g := by
  simp only [splitAvg, mul_add, sum_add_distrib]

omit [DecidableEq I] in
theorem split_mul (H : Finset I) (p c : ℝ) (f : Finset I → ℝ) :
    splitAvg H p (fun B => c * f B) = c * splitAvg H p f := by
  simp only [splitAvg, mul_sum]
  exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

/-- Marginalization over sites not used by a Walsh term. -/
theorem split_inter (hR : R ⊆ H) (p : ℝ) (f : Finset I → ℝ) :
    splitAvg H p (fun B => f (R ∩ B)) = splitAvg R p f := by
  suffices ∀ S : Finset I, Disjoint S R →
      splitAvg (S ∪ R) p (fun B => f (R ∩ B)) = splitAvg R p f by
    simpa only [sdiff_union_of_subset hR] using this (H \ R) sdiff_disjoint
  intro S
  induction S using Finset.induction_on with
  | empty =>
    intro _
    rw [empty_union]
    apply sum_congr rfl
    intro B hB
    simp only [inter_eq_right.mpr (mem_powerset.mp hB)]
  | insert i S hi ih =>
    intro hd
    obtain ⟨hiR, hSR⟩ := disjoint_insert_left.mp hd
    rw [insert_union, split_insert (by simp [hi, hiR])]
    simp only [inter_insert_of_notMem hiR, ih hSR]
    ring

/-- Full binomial law, including the degenerate parameters and the empty term. -/
theorem split_binomial (hR : R ⊆ H) (p : ℝ) (f : ℕ → ℝ) :
    splitAvg H p (fun B => f (R ∩ B).card) =
      ∑ j ∈ range (R.card + 1), (R.card.choose j : ℝ) *
        (p ^ j * (1-p) ^ (R.card - j) * f j) := by
  rw [split_inter hR p (fun S => f S.card)]
  simpa only [splitAvg, nsmul_eq_mul] using
    (sum_powerset_apply_card (x := R) (fun j => p ^ j * (1-p) ^ (R.card - j) * f j))

theorem split_choose (hR : R ⊆ H) (p : ℝ) (k : ℕ) :
    splitAvg H p (fun B => ((R ∩ B).card.choose k : ℝ)) = R.card.choose k * p ^ k := by
  rw [split_inter hR p (fun S => (S.card.choose k : ℝ))]
  clear hR
  induction R using Finset.induction_on generalizing k with
  | empty => cases k <;> simp [splitAvg]
  | insert i R hi ih =>
    cases k with
    | zero => simp [split_const]
    | succ k =>
      have he : splitAvg R p (fun B => ((insert i B : Finset I).card.choose (k+1) : ℝ)) =
          splitAvg R p (fun B => (B.card.choose k : ℝ) + B.card.choose (k+1)) := by
        apply sum_congr rfl
        intro B hB
        simp only [card_insert_of_notMem (notMem_mono (mem_powerset.mp hB) hi),
          Nat.choose_succ_succ, Nat.cast_add]
      rw [split_insert hi, he, split_add, ih, ih, card_insert_of_notMem hi,
        Nat.choose_succ_succ, Nat.cast_add, pow_succ]
      ring

theorem split_live_card (hR : R ⊆ H) (p : ℝ) :
    splitAvg H p (fun B => ((R \ B).card : ℝ)) = (1-p) * R.card := by
  have h := split_choose hR p 1
  simp only [Nat.choose_one_right, pow_one] at h
  have he : splitAvg H p (fun B => ((R \ B).card : ℝ) + (R ∩ B).card) = R.card := by
    rw [← split_const H p (R.card : ℝ)]
    apply sum_congr rfl
    intro B _
    simp only [← Nat.cast_add, card_sdiff_add_card_inter]
  rw [split_add, h] at he
  linarith

theorem split_live_pow (hR : R ⊆ H) (p v : ℝ) :
    splitAvg H p (fun B => (1+v) ^ (R \ B).card) = (1+(1-p)*v) ^ R.card := by
  have ed (B : Finset I) : R \ (R ∩ B) = R \ B := by ext; simp
  have aux (S : Finset I) : splitAvg S p (fun B => (1+v) ^ (S \ B).card) =
      (1+(1-p)*v) ^ S.card := by
    induction S using Finset.induction_on with
    | empty => simp [splitAvg]
    | insert i S hi ih =>
      rw [split_insert hi, card_insert_of_notMem hi, pow_succ]
      have hu : splitAvg S p (fun B => (1+v) ^ ((insert i S) \ B).card) =
          splitAvg S p (fun B => (1+v) * (1+v) ^ (S \ B).card) := by
        apply sum_congr rfl
        intro B hB
        have hib := notMem_mono (mem_powerset.mp hB) hi
        have eq : insert i S \ B = insert i (S \ B) := by ext; simp; grind
        simp only [eq, card_insert_of_notMem (show i ∉ S \ B by simp [hi]), pow_succ']
      have hs (B : Finset I) : insert i S \ insert i B = S \ B := by ext; simp; grind
      simp only [hu, hs, split_mul, ih]
      ring
  simpa only [ed] using (split_inter hR p (fun S => (1+v) ^ (R \ S).card)).trans (aux R)

/-- Unnormalized masses. Lean's division by zero implements the common-zero convention. -/
def mass (H : Finset I) (m : Finset I → ℝ) := ∑ R ∈ H.powerset, m R

def raw (H : Finset I) (m : Finset I → ℝ) (k : ℕ → ℝ) :=
  ∑ R ∈ H.powerset, m R * k R.card

def score (H : Finset I) (m : Finset I → ℝ) (k : ℕ → ℝ) := raw H m k / mass H m

def first (d : ℕ) (j : ℕ) : ℝ := (j : ℝ) / d

def gen (v : ℝ) (j : ℕ) : ℝ := (1+v)^j - 1

def restricted (H : Finset I) (m : Finset I → ℝ) (B : Finset I) (k : ℕ → ℝ) :=
  ∑ R ∈ H.powerset, m R * k (R \ B).card

omit [DecidableEq I] in
theorem raw_zero {m : Finset I → ℝ} (hm : ∀ S, 0 ≤ m S) (hz : mass H m = 0)
    (k : ℕ → ℝ) : raw H m k = 0 := by
  have h := (sum_eq_zero_iff_of_nonneg (s := H.powerset) (fun S _ => hm S)).mp hz
  exact sum_eq_zero fun S hS => by rw [h S hS, zero_mul]

omit [DecidableEq I] in
theorem score_zero {m : Finset I → ℝ} (hz : mass H m = 0) (k : ℕ → ℝ) :
    score H m k = 0 := by simp [score, hz]

omit [DecidableEq I] in
theorem split_weighted (H : Finset I) (m : Finset I → ℝ) (p : ℝ)
    (f : Finset I → Finset I → ℝ) :
    splitAvg H p (fun B => ∑ R ∈ H.powerset, m R * f R B) =
      ∑ R ∈ H.powerset, m R * splitAvg H p (f R) := by
  unfold splitAvg
  simp only [mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem weighted_J (H : Finset I) (m : Finset I → ℝ) (p : ℝ) (d : ℕ) :
    splitAvg H p (fun B => restricted H m B (first d) / mass H m) =
      (1-p) * score H m (first d) := by
  have he (R : Finset I) (hR : R ∈ H.powerset) :
      splitAvg H p (fun B => first d (R \ B).card) = (1-p) * first d R.card := by
    simp only [first, div_eq_mul_inv, mul_comm _ (d : ℝ)⁻¹, split_mul,
      split_live_card (mem_powerset.mp hR)]; ring
  simp only [div_eq_inv_mul, restricted, score, raw, split_mul, split_weighted]
  rw [mul_left_comm (1-p)]
  conv_rhs => rhs; rw [mul_sum]
  congr 1
  apply sum_congr rfl
  intro R hR
  rw [he R hR, mul_left_comm]

theorem weighted_T (H : Finset I) (m : Finset I → ℝ) (p v : ℝ) :
    splitAvg H p (fun B => restricted H m B (gen v) / mass H m) =
      score H m (gen ((1-p)*v)) := by
  have he (R : Finset I) (hR : R ∈ H.powerset) :
      splitAvg H p (fun B => gen v (R \ B).card) = gen ((1-p)*v) R.card := by
    simp only [gen, sub_eq_add_neg, split_add, split_const]
    rw [split_live_pow (mem_powerset.mp hR), sub_eq_add_neg]
  simp only [div_eq_inv_mul, restricted, score, raw, split_mul, split_weighted]
  congr 1
  exact sum_congr rfl fun R hR => congrArg (m R * ·) (he R hR)

section Fiber
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The conditional coefficient on the surviving Walsh set `S`, after fixing `B`
to `z`. The unused bits of `z` simply repeat each assignment equally often. -/
def coeff (H : Finset I) (c : Finset I → E) (B : Finset I) (z : Cube I) (S : Finset I) : E :=
  ∑ R ∈ H.powerset with R \ B = S, walsh (R ∩ B) z • c R

def energy (c : Finset I → E) (R : Finset I) : ℝ := ‖c R‖ ^ 2

def density (H : Finset I) (c : Finset I → E) (B : Finset I) (z : Cube I) : ℝ :=
  if mass H (energy c) = 0 then 1 else mass H (energy (coeff H c B z)) / mass H (energy c)

def live (H : Finset I) (c : Finset I → E) (k : ℕ → ℝ) (B : Finset I) (z : Cube I) :=
  score H (energy (coeff H c B z)) k

theorem coeff_outside (H : Finset I) (c : Finset I → E) (B : Finset I) (z : Cube I)
    {S : Finset I} (h : ¬ S ⊆ H \ B) : coeff H c B z S = 0 := by
  apply sum_eq_zero
  intro R hR
  obtain ⟨hr, rfl⟩ := mem_filter.mp hR
  exact (h (sdiff_subset_sdiff (mem_powerset.mp hr) (Subset.refl B))).elim

theorem coeff_zero {c : Finset I → E} (hz : mass H (energy c) = 0)
    (B : Finset I) (z : Cube I) (S : Finset I) : coeff H c B z S = 0 := by
  have h := (sum_eq_zero_iff_of_nonneg (s := H.powerset) (f := energy c)
    (fun _ _ => sq_nonneg _)).mp hz
  apply sum_eq_zero
  intro R hR
  have hr : ‖c R‖ ^ 2 = 0 := h R (mem_filter.mp hR).1
  rw [norm_eq_zero.mp (sq_eq_zero_iff.mp hr), smul_zero]

theorem live_zero {c : Finset I → E} (hz : mass H (energy c) = 0)
    (k : ℕ → ℝ) (B : Finset I) (z : Cube I) : live H c k B z = 0 := by
  simp [live, score, raw, energy, coeff_zero hz]

omit [DecidableEq I] [InnerProductSpace ℝ E] in
theorem mass_nonneg (H : Finset I) (c : Finset I → E) : 0 ≤ mass H (energy c) :=
  sum_nonneg fun _ _ => sq_nonneg _

theorem density_nonneg (H : Finset I) (c : Finset I → E) (B : Finset I) (z : Cube I) :
    0 ≤ density H c B z := by
  unfold density
  split
  · exact zero_le_one
  · exact div_nonneg (mass_nonneg _ _) (mass_nonneg _ _)

variable [Fintype I]

omit [Fintype I] in
theorem walsh_toggle (S : Finset I) (i : I) (z : Cube I) :
    walsh S (toggle i z) = if i ∈ S then -walsh S z else walsh S z := by
  have hu (T : Finset I) (hi : i ∉ T) : walsh T (toggle i z) = walsh T z := by
    apply prod_congr rfl
    intro j hj
    have : j ≠ i := by rintro rfl; exact hi hj
    simp [toggle, this]
  split
  · rename_i hi
    have he := hu (S.erase i) (notMem_erase _ _)
    unfold walsh at he ⊢
    rw [← mul_prod_erase _ _ hi, ← mul_prod_erase S (fun j => if z j then (-1 : ℝ) else 1) hi,
      he]
    cases hz : z i <;> simp [toggle, hz]
  · exact hu _ ‹_›

theorem walsh_pair (S T : Finset I) :
    (𝔼 z, walsh S z * walsh T z) = if S = T then (1 : ℝ) else 0 := by
  split
  · subst T
    have he (z : Cube I) : walsh S z * walsh S z = 1 := by
      unfold walsh
      rw [← prod_mul_distrib]
      apply prod_eq_one
      intro i _
      split <;> norm_num
    simp only [he, expect_const univ_nonempty]
  · rename_i h
    obtain ⟨i, hi⟩ : ∃ i, ¬ (i ∈ S ↔ i ∈ T) := by
      by_contra! he
      exact h (Finset.ext he)
    have he := expect_toggle i (fun z => walsh S z * walsh T z)
    have hp (z : Cube I) : walsh S (toggle i z) * walsh T (toggle i z) =
        -(walsh S z * walsh T z) := by
      rw [walsh_toggle, walsh_toggle]
      split_ifs <;> grind
    simp only [hp, expect_neg_distrib] at he
    linarith

theorem coeff_parseval (H : Finset I) (c : Finset I → E) (B S : Finset I) :
    (𝔼 z, energy (coeff H c B z) S) =
      ∑ R ∈ H.powerset with R \ B = S, energy c R := by
  simp only [energy, coeff, ← real_inner_self_eq_norm_sq, sum_inner, inner_sum,
    real_inner_smul_left, real_inner_smul_right, ← mul_assoc, expect_sum_comm,
    ← expect_mul, walsh_pair]
  apply sum_congr rfl
  intro R hR
  rw [sum_eq_single_of_mem R hR, ite_eq_left rfl, one_mul]
  intro T hT hne
  have he : R ∩ B ≠ T ∩ B := by
    intro he
    have hs := (mem_filter.mp hR).2.trans (mem_filter.mp hT).2.symm
    exact hne (by rw [← sdiff_union_inter T B, ← hs, ← he, sdiff_union_inter])
  rw [ite_eq_right he, zero_mul]

theorem raw_parseval (H : Finset I) (c : Finset I → E) (B : Finset I) (k : ℕ → ℝ) :
    (𝔼 z, raw H (energy (coeff H c B z)) k) = restricted H (energy c) B k := by
  simp only [raw, expect_sum_comm, ← expect_mul, coeff_parseval, sum_filter, sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro R hR
  have h : R \ B ∈ H.powerset := mem_powerset.mpr (sdiff_subset.trans (mem_powerset.mp hR))
  simp only [ite_mul, zero_mul, sum_ite_eq, ite_eq_left h]

theorem mass_parseval (H : Finset I) (c : Finset I → E) (B : Finset I) :
    (𝔼 z, mass H (energy (coeff H c B z))) = mass H (energy c) := by
  simpa only [mass, raw, restricted, mul_one] using raw_parseval H c B (fun _ => 1)

theorem density_mean (H : Finset I) (c : Finset I → E) (B : Finset I) :
    (𝔼 z, density H c B z) = 1 := by
  by_cases hz : mass H (energy c) = 0
  · simp only [density, ite_eq_left hz, expect_const univ_nonempty]
  simp only [density, ite_eq_right hz, ← expect_div, mass_parseval, div_self hz]

theorem tilt_identity (H : Finset I) (c : Finset I → E) (B : Finset I) (k : ℕ → ℝ) :
    (𝔼 z, density H c B z * live H c k B z) = restricted H (energy c) B k / mass H (energy c) := by
  by_cases hz : mass H (energy c) = 0
  · simp [live_zero hz, hz]
  rw [← raw_parseval, expect_div]
  apply expect_congr rfl
  intro z _
  simp only [density, ite_eq_right hz, live, score]
  by_cases he : mass H (energy (coeff H c B z)) = 0
  · rw [raw_zero (m := energy (coeff H c B z)) (fun _ => sq_nonneg _) he, zero_div,
      mul_zero, zero_div]
  field_simp

theorem tilt_J (H : Finset I) (c : Finset I → E) (p : ℝ) (d : ℕ) :
    splitAvg H p (fun B => 𝔼 z, density H c B z * live H c (first d) B z) =
      (1-p) * score H (energy c) (first d) := by
  simp only [tilt_identity, weighted_J]

theorem tilt_T (H : Finset I) (c : Finset I → E) (p v : ℝ) :
    splitAvg H p (fun B => 𝔼 z, density H c B z * live H c (gen v) B z) =
      score H (energy c) (gen ((1-p)*v)) := by
  simp only [tilt_identity, weighted_T]

theorem tilt_cap (H : Finset I) (c : Finset I → E) (hp : 0 ≤ p) (hp' : p ≤ 1) (v : ℝ) :
    splitAvg H p (fun B => 𝔼 z, density H c B z * min 1 (live H c (gen v) B z)) ≤
      min 1 (score H (energy c) (gen ((1-p)*v))) := by
  apply le_min
  · conv_rhs => rw [← split_const H p 1]
    apply split_mono hp hp'
    intro B _
    conv_rhs => rw [← density_mean H c B]
    exact expect_le_expect fun z _ => mul_le_of_le_one_right
      (density_nonneg H c B z) (min_le_left _ _)
  · rw [← tilt_T]
    exact split_mono hp hp' fun B _ => expect_le_expect fun z _ =>
      mul_le_mul_of_nonneg_left (min_le_right _ _) (density_nonneg H c B z)


omit [Fintype I] in
/-- Removing `B` cannot increase the degree of a surviving coefficient. -/
theorem live_degree {c : Finset I → E} {d : ℕ} (hd : ∀ R ∈ H.powerset, d < R.card → c R = 0)
    (B : Finset I) (z : Cube I) (S : Finset I) (hS : d < S.card) : coeff H c B z S = 0 := by
  apply sum_eq_zero
  intro R hR
  obtain ⟨hr, rfl⟩ := mem_filter.mp hR
  rw [hd R hr (lt_of_lt_of_le hS (card_le_card sdiff_subset)), smul_zero]

omit [Fintype I] [DecidableEq I] [InnerProductSpace ℝ E] in
theorem score_first_bounds {c : Finset I → E} {d : ℕ}
    (hd : ∀ R ∈ H.powerset, d < R.card → c R = 0) :
    0 ≤ score H (energy c) (first d) ∧ score H (energy c) (first d) ≤ 1 := by
  have h := mass_nonneg H c
  constructor
  · exact div_nonneg (sum_nonneg fun _ _ => mul_nonneg (sq_nonneg _) (by unfold first; positivity)) h
  rcases h.eq_or_lt with h|h
  · rw [score_zero h.symm]; exact zero_le_one
  apply (div_le_iff₀ h).mpr
  rw [one_mul]
  apply sum_le_sum
  intro R hR
  by_cases hr : d < R.card
  · simp [energy, hd R hR hr]
  apply mul_le_of_le_one_right (sq_nonneg _)
  exact div_le_one_of_le₀ (by exact_mod_cast not_lt.mp hr) (by positivity)

/-- The diagonal action of summing the losses over all one-site deletions. -/
def loss (k : ℕ → ℝ) (j : ℕ) : ℝ := j * (k j - k (j - 1))

theorem singleton_loss (H : Finset I) (c : Finset I → E) (k : ℕ → ℝ) :
    (∑ i ∈ H, (score H (energy c) k -
      𝔼 z, density H c {i} z * live H c k {i} z)) = score H (energy c) (loss k) := by
  simp only [tilt_identity, score, raw, restricted, ← sub_div, ← sum_div]
  congr 1
  simp only [← sum_sub_distrib, ← mul_sub]
  rw [sum_comm]
  refine sum_congr rfl fun R hR => ?_
  rw [← mul_sum]
  congr 1
  have h (i : I) : k R.card - k (R \ {i}).card =
      if i ∈ R then k R.card - k (R.card - 1) else 0 := by
    rw [sdiff_singleton_eq_erase]
    split
    · rename_i hi; rw [card_erase_of_mem hi]
    · rename_i hi; rw [erase_eq_of_notMem hi, sub_self]
  have hf : H.filter (· ∈ R) = R := by
    ext i
    simp only [mem_filter, and_iff_right_iff_imp]
    exact fun hi => mem_powerset.mp hR hi
  simp only [h, ← sum_filter, hf, sum_const, nsmul_eq_mul, loss]

/-- Mass-biased pinning, summed over the live sites, loses exactly J. -/
theorem singleton_J (H : Finset I) (c : Finset I → E) (d : ℕ) :
    (∑ i ∈ H, (score H (energy c) (first d) -
      𝔼 z, density H c {i} z * live H c (first d) {i} z)) = score H (energy c) (first d) := by
  have h : loss (first d) = first d := by
    funext j
    cases j with
    | zero => simp [loss, first]
    | succ j => simp [loss, first]; ring
  rw [singleton_loss, h]

def smooth (x : ℝ) : ℝ := x / (1+x)

private theorem tangent {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    (x-y) / (1+x)^2 ≤ smooth x - smooth y := by
  unfold smooth
  have hp : 0 < 1+x := by positivity
  have hq : 0 < 1+y := by positivity
  field_simp
  nlinarith [sq_nonneg (x-y)]

omit [Fintype I] [DecidableEq I] [InnerProductSpace ℝ E] in
theorem gen_nonneg (H : Finset I) (c : Finset I → E) {v : ℝ} (hv : 0 ≤ v) :
    0 ≤ score H (energy c) (gen v) := by
  apply div_nonneg _ (mass_nonneg H c)
  exact sum_nonneg fun _ _ => mul_nonneg (sq_nonneg _)
    (sub_nonneg.mpr (one_le_pow₀ (by linarith : 1 ≤ 1+v)))

/-- `v` times the formal derivative of the generating kernel. -/
def genSlope (v : ℝ) (j : ℕ) : ℝ := v * j * (1+v)^(j-1)

theorem loss_gen (v : ℝ) : loss (gen v) = genSlope v := by
  funext j
  cases j with
  | zero => simp [loss, gen, genSlope]
  | succ j => simp [loss, gen, genSlope, pow_succ]; ring

/-- Total tilted loss of the smoothed generating score dominates its logarithmic
slope, also when the original mass or one of the two pin masses vanishes. -/
theorem singleton_smooth (H : Finset I) (c : Finset I → E) {v : ℝ} (hv : 0 ≤ v) :
    score H (energy c) (genSlope v) / (1 + score H (energy c) (gen v))^2 ≤
      ∑ i ∈ H, (smooth (score H (energy c) (gen v)) -
        𝔼 z, density H c {i} z * smooth (live H c (gen v) {i} z)) := by
  rw [← loss_gen, ← singleton_loss, sum_div]
  apply sum_le_sum
  intro i _
  have h := expect_le_expect (s := univ) (fun z _ => mul_le_mul_of_nonneg_left
    (tangent (gen_nonneg H c hv) (gen_nonneg H (coeff H c {i} z) hv))
    (density_nonneg H c {i} z))
  simp only [← mul_div_assoc, mul_sub, ← expect_div, expect_sub_distrib,
    ← expect_mul, density_mean, one_mul] at h
  exact h

omit [Fintype I] [DecidableEq I] [InnerProductSpace ℝ E] in
theorem smooth_slope (H : Finset I) (c : Finset I → E) {v : ℝ} (hv : 0 ≤ v) :
    v * deriv (fun t => smooth (score H (energy c) (gen t))) v =
      score H (energy c) (genSlope v) / (1 + score H (energy c) (gen v))^2 := by
  let r (j : ℕ) : ℝ := j * (1+v)^(j-1)
  have h (j : ℕ) : HasDerivAt (fun t => gen t j) (r j) v := by
    simpa [gen, r] using ((((hasDerivAt_id' v).const_add 1).pow j).sub_const 1)
  have ht : HasDerivAt (fun t => score H (energy c) (gen t)) (score H (energy c) r) v := by
    exact (HasDerivAt.fun_sum (u := H.powerset) fun S _ =>
      HasDerivAt.const_mul (energy c S) (h S.card)).div_const (mass H (energy c))
  have hp : 1 + score H (energy c) (gen v) ≠ 0 := by
    have := gen_nonneg H c hv
    positivity
  have hs : score H (energy c) (genSlope v) = v * score H (energy c) r := by
    unfold score raw
    rw [← mul_div_assoc, mul_sum]
    congr 1
    apply sum_congr rfl
    intro S _
    unfold genSlope r
    ring
  refine (congrArg (fun y : ℝ => v * y) (ht.div (ht.const_add 1) hp).deriv).trans ?_
  rw [hs]
  ring

/-- The tilted deletion inequality with the actual derivative in the tilt variable. -/
theorem singleton_transport (H : Finset I) (c : Finset I → E) {v : ℝ} (hv : 0 ≤ v) :
    v * deriv (fun t => smooth (score H (energy c) (gen t))) v ≤
      ∑ i ∈ H, (smooth (score H (energy c) (gen v)) -
        𝔼 z, density H c {i} z * smooth (live H c (gen v) {i} z)) := by
  rw [smooth_slope H c hv]
  exact singleton_smooth H c hv

end Fiber
end SpectralThinning
