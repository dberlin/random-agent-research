module

public import Basic
public import PruneDefs
public import PoissonBinomial
public import SliceLower
public import SearchBalance
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Topology.Algebra.Order.Field
public import Mathlib.Topology.Order.Lattice

@[expose] public section

/-! # Pruning

The pruned search algorithm of the paper (paragraph "Pruning"): basic facts on the
continuation probabilities, the change of measure from the product law to the slice law,
the realisation of the pruned algorithm as an input-independent mixture of deterministic
trees (all branch coins sampled in advance), cost and mass bounds, continuity in the
product parameter and the balanced product. -/

namespace AdaptiveSearch

open Finset

/-! ## Batched algorithms: histories -/

namespace BatchAlg

variable {ι A O : Type*} [DecidableEq ι] {d : ℕ} (T : BatchAlg ι A O d)

theorem askedBefore_zero (x : ι → A) : T.askedBefore 0 x = ∅ := by
  simp [askedBefore]

theorem askedBefore_succ (r : ℕ) (x : ι → A) :
    T.askedBefore (r + 1) x = T.askedBefore r x ∪ T.query r x := by
  unfold askedBefore
  rw [range_add_one, biUnion_insert, union_comm]

theorem query_subset_askedBefore {r' r : ℕ} (h : r' < r) (x : ι → A) :
    T.query r' x ⊆ T.askedBefore r x :=
  subset_biUnion_of_mem (fun r' => T.query r' x) (mem_range.2 h)

theorem query_congr' {r : ℕ} {x y : ι → A} (h : ∀ j ∈ T.askedBefore r x, y j = x j) {r' : ℕ}
    (hr : r' ≤ r) : T.query r' y = T.query r' x :=
  T.query_consistent r' x y fun _ hr'' j hj =>
    h j (T.query_subset_askedBefore (lt_of_lt_of_le hr'' hr) x hj)

theorem askedBefore_congr' {r : ℕ} {x y : ι → A} (h : ∀ j ∈ T.askedBefore r x, y j = x j)
    {r' : ℕ} (hr : r' ≤ r) : T.askedBefore r' y = T.askedBefore r' x := by
  unfold askedBefore
  exact biUnion_congr rfl fun r'' hr'' => T.query_congr' h ((mem_range.1 hr'').le.trans hr)

/-- Predictability: the history before batch `r` depends only on the answers in it. -/
theorem askedBefore_congr {r : ℕ} {x y : ι → A} (h : ∀ j ∈ T.askedBefore r x, y j = x j) :
    T.askedBefore r y = T.askedBefore r x := T.askedBefore_congr' h le_rfl

theorem query_congr {r : ℕ} {x y : ι → A} (h : ∀ j ∈ T.askedBefore r x, y j = x j) :
    T.query r y = T.query r x := T.query_congr' h le_rfl

theorem firstAt_congr {r : ℕ} {x y : ι → A} (h : ∀ j ∈ T.askedBefore r x, y j = x j) :
    T.firstAt r y = T.firstAt r x := by
  unfold firstAt
  rw [T.query_congr h, T.askedBefore_congr h]

theorem askedBefore_succ_eq (r : ℕ) (x : ι → A) :
    T.askedBefore (r + 1) x = T.askedBefore r x ∪ T.firstAt r x := by
  rw [askedBefore_succ, firstAt, union_sdiff_self_eq_union]

theorem card_askedBefore (k : ℕ) (x : ι → A) :
    (T.askedBefore k x).card = ∑ r ∈ range k, (T.firstAt r x).card := by
  induction k with
  | zero => simp [askedBefore_zero]
  | succ k ih =>
    rw [sum_range_succ, ← ih, askedBefore_succ_eq,
      card_union_of_disjoint (by unfold firstAt; exact disjoint_sdiff)]

theorem cost_eq (x : ι → A) : T.cost x = ∑ r ∈ range d, (T.firstAt r x).card :=
  T.card_askedBefore d x

theorem ite_mem_askedBefore (k : ℕ) (x : ι → A) (j : ι) (a : ℝ) :
    (if j ∈ T.askedBefore k x then a else 0)
      = ∑ r ∈ range k, if j ∈ T.firstAt r x then a else 0 := by
  induction k with
  | zero => simp [askedBefore_zero]
  | succ k ih =>
    rw [sum_range_succ, ← ih, askedBefore_succ_eq]
    by_cases h : j ∈ T.askedBefore k x
    · have h' : j ∉ T.firstAt k x := fun h' => (mem_sdiff.1 h').2 h
      simp [h, h']
    · simp [h]

end BatchAlg

variable {W K d : ℕ} {O : Type*}

/-! ## A. Basic facts -/

/-- Positivity of the slice probability on the hypersimplex. -/
theorem pbin_univ_pos (hKW : K ≤ W) {p : Fin W → ℝ} (hp : ∀ j, 0 ≤ p j ∧ p j ≤ 1)
    (hK : ∑ j, p j = K) : 0 < pbin p univ (K : ℤ) := by
  refine lt_of_lt_of_le ?_ (slice_lower_R hKW p hp hK)
  have hK' : (K : ℝ) ≤ W := by exact_mod_cast hKW
  have h : (0 : ℝ) < (W : ℝ) - K + 1 := by linarith
  exact div_pos one_pos (mul_pos (by norm_num) (Real.sqrt_pos.2 h))

theorem onesIn_empty (x : Fin W → Bool) : onesIn (∅ : Finset (Fin W)) x = 0 := by
  simp [onesIn]

theorem onesIn_congr {S : Finset (Fin W)} {x y : Fin W → Bool} (h : ∀ j ∈ S, y j = x j) :
    onesIn S y = onesIn S x := by
  unfold onesIn
  rw [filter_congr fun j hj => by rw [h j hj]]

theorem onesIn_le (S : Finset (Fin W)) (x : Fin W → Bool) : onesIn S x ≤ W := by
  unfold onesIn
  exact ((card_filter_le _ _).trans (card_le_univ S)).trans (by simp)

theorem Zratio_nonneg {p : Fin W → ℝ} (hp : ∀ j, 0 ≤ p j ∧ p j ≤ 1) (S : Finset (Fin W))
    (x : Fin W → Bool) : 0 ≤ Zratio p K S x :=
  div_nonneg (pbin_nonneg p _ (fun j _ => hp j) _) (pbin_nonneg p _ (fun j _ => hp j) _)

theorem Zratio_empty {p : Fin W → ℝ} (hpos : 0 < pbin p univ (K : ℤ)) (x : Fin W → Bool) :
    Zratio p K ∅ x = 1 := by
  unfold Zratio
  rw [onesIn_empty, compl_empty]
  simp [hpos.ne']

theorem Zratio_congr {p : Fin W → ℝ} {S : Finset (Fin W)} {x y : Fin W → Bool}
    (h : ∀ j ∈ S, y j = x j) : Zratio p K S y = Zratio p K S x := by
  unfold Zratio
  rw [onesIn_congr h]

section Cont

variable {lam : ℝ} {p : Fin W → ℝ} (T : BatchAlg (Fin W) Bool O d)

theorem contProb_nonneg (hlam : 0 ≤ lam) (hp : ∀ j, 0 ≤ p j ∧ p j ≤ 1) (r : ℕ)
    (x : Fin W → Bool) : 0 ≤ contProb lam p K T r x :=
  le_min zero_le_one (mul_nonneg hlam (Zratio_nonneg hp _ _))

theorem contProb_le_one (r : ℕ) (x : Fin W → Bool) : contProb lam p K T r x ≤ 1 :=
  min_le_left _ _

theorem contProb_le (r : ℕ) (x : Fin W → Bool) :
    contProb lam p K T r x ≤ lam * Zratio p K (T.askedBefore r x) x :=
  min_le_right _ _

theorem survTo_nonneg (hlam : 0 ≤ lam) (hp : ∀ j, 0 ≤ p j ∧ p j ≤ 1) (k : ℕ)
    (x : Fin W → Bool) : 0 ≤ survTo lam p K T k x :=
  prod_nonneg fun r _ => contProb_nonneg T hlam hp r x

theorem survTo_le_one (hlam : 0 ≤ lam) (hp : ∀ j, 0 ≤ p j ∧ p j ≤ 1) (k : ℕ)
    (x : Fin W → Bool) : survTo lam p K T k x ≤ 1 :=
  prod_le_one₀ (fun r _ => contProb_nonneg T hlam hp r x) fun r _ => contProb_le_one T r x

theorem survTo_succ (k : ℕ) (x : Fin W → Bool) :
    survTo lam p K T (k + 1) x = survTo lam p K T k x * contProb lam p K T k x :=
  prod_range_succ _ _

theorem survTo_anti (hlam : 0 ≤ lam) (hp : ∀ j, 0 ≤ p j ∧ p j ≤ 1) {k k' : ℕ} (h : k ≤ k')
    (x : Fin W → Bool) : survTo lam p K T k' x ≤ survTo lam p K T k x := by
  induction k', h using Nat.le_induction with
  | base => exact le_rfl
  | succ k' _ ih =>
    rw [survTo_succ]
    exact (mul_le_of_le_one_right (survTo_nonneg T hlam hp k' x) (contProb_le_one T k' x)).trans ih

/-- The first coin always succeeds: `Z = 1` before the first batch and `λ ≥ 1`. -/
theorem survTo_one (hlam : 1 ≤ lam) (hpos : 0 < pbin p univ (K : ℤ)) (x : Fin W → Bool) :
    survTo lam p K T 1 x = 1 := by
  unfold survTo contProb
  rw [prod_range_one, T.askedBefore_zero, Zratio_empty hpos, mul_one, min_eq_left hlam]

/-- The survival probability to batch `r + 1` is at most `λ Z` of the history before `r`. -/
theorem survTo_succ_le (hlam : 0 ≤ lam) (hp : ∀ j, 0 ≤ p j ∧ p j ≤ 1) (r : ℕ)
    (x : Fin W → Bool) :
    survTo lam p K T (r + 1) x ≤ lam * Zratio p K (T.askedBefore r x) x := by
  rw [survTo_succ]
  calc survTo lam p K T r x * contProb lam p K T r x
      ≤ 1 * contProb lam p K T r x :=
        mul_le_mul_of_nonneg_right (survTo_le_one T hlam hp r x) (contProb_nonneg T hlam hp r x)
    _ = contProb lam p K T r x := one_mul _
    _ ≤ _ := contProb_le T r x

theorem contProb_congr {r : ℕ} {x y : Fin W → Bool} (h : ∀ j ∈ T.askedBefore r x, y j = x j) :
    contProb lam p K T r y = contProb lam p K T r x := by
  unfold contProb
  rw [T.askedBefore_congr h, Zratio_congr h]

theorem survTo_congr {r : ℕ} {x y : Fin W → Bool} (h : ∀ j ∈ T.askedBefore r x, y j = x j) :
    survTo lam p K T (r + 1) y = survTo lam p K T (r + 1) x := by
  unfold survTo
  refine prod_congr rfl fun r' hr' => ?_
  have hr : r' ≤ r := Nat.lt_succ_iff.1 (mem_range.1 hr')
  refine contProb_congr T fun j hj => h j ?_
  unfold BatchAlg.askedBefore at hj ⊢
  exact biUnion_subset_biUnion_of_subset_left _ (range_mono hr) hj

end Cont

theorem sliceLaw_nonneg {p : Fin W → ℝ} (hp : ∀ j, 0 ≤ p j ∧ p j ≤ 1) (x : Fin W → Bool) :
    0 ≤ sliceLaw p K x := by
  unfold sliceLaw
  split_ifs
  · exact div_nonneg ((isLaw_bernLaw p hp).1 x) (pbin_nonneg p _ (fun j _ => hp j) _)
  · exact le_rfl

theorem sliceLaw_eq (p : Fin W → ℝ) (x : Fin W → Bool) :
    sliceLaw p K x = (if wt x = K then bernLaw p x else 0) / pbin p univ (K : ℤ) := by
  unfold sliceLaw
  split_ifs <;> simp

theorem isLaw_sliceLaw {p : Fin W → ℝ} (hp : ∀ j, 0 ≤ p j ∧ p j ≤ 1)
    (hpos : 0 < pbin p univ (K : ℤ)) : IsLaw (sliceLaw p K) := by
  refine ⟨sliceLaw_nonneg hp, ?_⟩
  rw [sum_congr rfl fun x _ => sliceLaw_eq p x, ← sum_div, bernLaw_wt, div_self hpos.ne']

theorem absCont_sliceLaw {p : Fin W → ℝ} (hpos : 0 < pbin p univ (K : ℤ)) :
    AbsCont (sliceLaw p K) (bernLaw p) := by
  intro x hx
  unfold sliceLaw at hx
  split_ifs at hx
  · exact (div_pos_iff_of_pos_right hpos).1 hx
  · exact absurd hx (lt_irrefl _)

/-- Averages over the slice law only see inputs of weight `K`. -/
theorem sliceLaw_sum_le {p : Fin W → ℝ} (hp : ∀ j, 0 ≤ p j ∧ p j ≤ 1)
    (hpos : 0 < pbin p univ (K : ℤ)) (g : (Fin W → Bool) → ℝ) {Tc : ℝ}
    (hg : ∀ x, wt x = K → g x ≤ Tc) : ∑ x, sliceLaw p K x * g x ≤ Tc := by
  calc ∑ x, sliceLaw p K x * g x ≤ ∑ x, sliceLaw p K x * Tc := by
        refine sum_le_sum fun x _ => ?_
        by_cases hw : wt x = K
        · exact mul_le_mul_of_nonneg_left (hg x hw) (sliceLaw_nonneg hp x)
        · have h0 : sliceLaw p K x = 0 := by unfold sliceLaw; simp [hw]
          rw [h0, zero_mul, zero_mul]
    _ = Tc := by rw [← sum_mul, (isLaw_sliceLaw hp hpos).2, one_mul]

/-! ## B. Change of measure -/

theorem sum_eq_sum_of_fiber {Ω κ : Type*} [Fintype Ω] [DecidableEq κ] (k : Ω → κ)
    (f g : Ω → ℝ)
    (h : ∀ x0, (∑ x, if k x = k x0 then f x else 0) = ∑ x, if k x = k x0 then g x else 0) :
    ∑ x, f x = ∑ x, g x := by
  rw [← sum_fiberwise_of_maps_to (g := k) (t := univ.image k)
      (fun x _ => mem_image_of_mem k (mem_univ x)) f,
    ← sum_fiberwise_of_maps_to (g := k) (t := univ.image k)
      (fun x _ => mem_image_of_mem k (mem_univ x)) g]
  refine sum_congr rfl fun t ht => ?_
  obtain ⟨x0, -, rfl⟩ := mem_image.1 ht
  rw [sum_filter, sum_filter]
  exact h x0

/-- The same `Z` is the likelihood ratio of the slice history law to the product history
law: for every function `φ` of the history before batch `r`, the product expectation of
`Z φ` is the slice expectation of `φ`. -/
theorem change_of_measure {p : Fin W → ℝ} (T : BatchAlg (Fin W) Bool O d) (r : ℕ)
    (φ : (Fin W → Bool) → ℝ)
    (hφ : ∀ x y, (∀ j ∈ T.askedBefore r x, y j = x j) → φ y = φ x) :
    ∑ x, bernLaw p x * (Zratio p K (T.askedBefore r x) x * φ x)
      = ∑ x, sliceLaw p K x * φ x := by
  refine sum_eq_sum_of_fiber (fun x : Fin W → Bool =>
    (T.askedBefore r x, fun j => if j ∈ T.askedBefore r x then x j else false)) _ _ fun x0 => ?_
  have hk : ∀ x : Fin W → Bool,
      ((T.askedBefore r x, fun j => if j ∈ T.askedBefore r x then x j else false)
        = (T.askedBefore r x0, fun j => if j ∈ T.askedBefore r x0 then x0 j else false))
      ↔ ∀ j ∈ T.askedBefore r x0, x j = x0 j := by
    intro x
    constructor
    · intro h j hj
      have h1 : T.askedBefore r x = T.askedBefore r x0 := congrArg Prod.fst h
      have h2 := congrFun (congrArg Prod.snd h) j
      simpa [h1, hj] using h2
    · intro h
      have h1 : T.askedBefore r x = T.askedBefore r x0 := T.askedBefore_congr h
      refine Prod.ext h1 (funext fun j => ?_)
      by_cases hj : j ∈ T.askedBefore r x0
      · simp [h1, hj, h j hj]
      · simp [h1, hj]
  have h1 : ∀ x : Fin W → Bool,
      (if ((T.askedBefore r x, fun j => if j ∈ T.askedBefore r x then x j else false)
          = (T.askedBefore r x0, fun j => if j ∈ T.askedBefore r x0 then x0 j else false))
        then bernLaw p x * (Zratio p K (T.askedBefore r x) x * φ x) else 0)
      = (if ∀ j ∈ T.askedBefore r x0, x j = x0 j then bernLaw p x else 0)
          * (Zratio p K (T.askedBefore r x0) x0 * φ x0) := by
    intro x
    by_cases h : ∀ j ∈ T.askedBefore r x0, x j = x0 j
    · rw [ite_eq_left_of_eq_true _ _ (eq_true ((hk x).2 h)), ite_eq_left_of_eq_true _ _ (eq_true h),
        T.askedBefore_congr h, Zratio_congr h, hφ x0 x h]
    · rw [ite_eq_right_of_eq_false _ _ (eq_false fun h' => h ((hk x).1 h')),
        ite_eq_right_of_eq_false _ _ (eq_false h), zero_mul]
  have h2 : ∀ x : Fin W → Bool,
      (if ((T.askedBefore r x, fun j => if j ∈ T.askedBefore r x then x j else false)
          = (T.askedBefore r x0, fun j => if j ∈ T.askedBefore r x0 then x0 j else false))
        then sliceLaw p K x * φ x else 0)
      = (if (∀ j ∈ T.askedBefore r x0, x j = x0 j) ∧ wt x = K then bernLaw p x else 0)
          * (φ x0 / pbin p univ (K : ℤ)) := by
    intro x
    by_cases h : ∀ j ∈ T.askedBefore r x0, x j = x0 j
    · rw [ite_eq_left_of_eq_true _ _ (eq_true ((hk x).2 h)), hφ x0 x h, sliceLaw_eq]
      by_cases hw : wt x = K
      · rw [ite_eq_left_of_eq_true _ _ (eq_true hw), ite_eq_left_of_eq_true _ _ (eq_true ⟨h, hw⟩)]
        ring
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hw),
          ite_eq_right_of_eq_false _ _ (eq_false fun h' => hw h'.2)]
        ring
    · rw [ite_eq_right_of_eq_false _ _ (eq_false fun h' => h ((hk x).1 h')),
        ite_eq_right_of_eq_false _ _ (eq_false fun h' => h h'.1), zero_mul]
  rw [sum_congr rfl fun x _ => h1 x, sum_congr rfl fun x _ => h2 x, ← sum_mul, ← sum_mul,
    cyl_bernLaw, bernLaw_cyl_wt]
  unfold Zratio onesIn
  ring

/-! ## C. The pruned algorithm as a mixture of deterministic trees -/

section Coins

/-- Success probability of the coin `(r, S, c)`: batch, exposed set, observed ones. -/
noncomputable def coinP (lam : ℝ) (p : Fin W → ℝ) (K : ℕ)
    (i : Fin d × Finset (Fin W) × Fin (W + 1)) : ℝ :=
  min 1 (lam * (pbin p i.2.1ᶜ ((K : ℤ) - ((i.2.2.val : ℕ) : ℤ)) / pbin p univ (K : ℤ)))

theorem coinP_nonneg {lam : ℝ} {p : Fin W → ℝ} (hlam : 0 ≤ lam)
    (hp : ∀ j, 0 ≤ p j ∧ p j ≤ 1) (i : Fin d × Finset (Fin W) × Fin (W + 1)) :
    0 ≤ coinP lam p K i :=
  le_min zero_le_one (mul_nonneg hlam
    (div_nonneg (pbin_nonneg p _ (fun j _ => hp j) _) (pbin_nonneg p _ (fun j _ => hp j) _)))

theorem coinP_le_one (lam : ℝ) (p : Fin W → ℝ) (i : Fin d × Finset (Fin W) × Fin (W + 1)) :
    coinP lam p K i ≤ 1 := min_le_left _ _

/-- The coin consulted before batch `r` on input `x`. -/
def coinIdx (T : BatchAlg (Fin W) Bool O d) (r : Fin d) (x : Fin W → Bool) :
    Fin d × Finset (Fin W) × Fin (W + 1) :=
  (r, T.askedBefore r x, ⟨onesIn (T.askedBefore r x) x, Nat.lt_succ_of_le (onesIn_le _ _)⟩)

theorem coinP_coinIdx (lam : ℝ) (p : Fin W → ℝ) (T : BatchAlg (Fin W) Bool O d) (r : Fin d)
    (x : Fin W → Bool) : coinP lam p K (coinIdx T r x) = contProb lam p K T r x := rfl

theorem coinIdx_congr (T : BatchAlg (Fin W) Bool O d) {r : Fin d} {x y : Fin W → Bool}
    (h : ∀ j ∈ T.askedBefore r x, y j = x j) : coinIdx T r y = coinIdx T r x := by
  unfold coinIdx
  refine Prod.ext rfl (Prod.ext (T.askedBefore_congr h) (Fin.ext ?_))
  simp only [T.askedBefore_congr h, onesIn_congr h]

/-- The first `k` coins on the path of `x` all succeed. -/
def preAlive (T : BatchAlg (Fin W) Bool O d)
    (c : Fin d × Finset (Fin W) × Fin (W + 1) → Bool) (k : ℕ) (x : Fin W → Bool) : Prop :=
  ∀ r : Fin d, r.val < k → c (coinIdx T r x) = true

instance (T : BatchAlg (Fin W) Bool O d) (c : Fin d × Finset (Fin W) × Fin (W + 1) → Bool)
    (k : ℕ) (x : Fin W → Bool) : Decidable (preAlive T c k x) :=
  inferInstanceAs (Decidable (∀ r : Fin d, r.val < k → c (coinIdx T r x) = true))

variable (T : BatchAlg (Fin W) Bool O d) (c : Fin d × Finset (Fin W) × Fin (W + 1) → Bool)

theorem preAlive_mono {k k' : ℕ} (h : k ≤ k') {x : Fin W → Bool} (ha : preAlive T c k' x) :
    preAlive T c k x := fun r hr => ha r (lt_of_lt_of_le hr h)

theorem preAlive_zero (x : Fin W → Bool) : preAlive T c 0 x :=
  fun _ hr => absurd hr (Nat.not_lt_zero _)

theorem preAlive_succ (k : ℕ) (x : Fin W → Bool) :
    preAlive T c (k + 1) x
      ↔ preAlive T c k x ∧ ∀ h : k < d, c (coinIdx T ⟨k, h⟩ x) = true := by
  constructor
  · intro ha
    exact ⟨preAlive_mono T c (Nat.le_succ k) ha, fun h => ha ⟨k, h⟩ (Nat.lt_succ_self k)⟩
  · rintro ⟨h1, h2⟩ ⟨r, hrd⟩ hr
    rcases Nat.lt_succ_iff_lt_or_eq.1 hr with h | h
    · exact h1 ⟨r, hrd⟩ h
    · subst h
      exact h2 hrd

/-- While the run is alive, the answers to the pruned requests determine the history. -/
theorem preAlive_agree {x y : Fin W → Bool} : ∀ k : ℕ,
    (∀ r' < k, ∀ j ∈ (if preAlive T c (r' + 1) x then T.query r' x else ∅), y j = x j) →
    preAlive T c k x → ∀ j ∈ T.askedBefore k x, y j = x j := by
  intro k
  induction k with
  | zero =>
    intro _ _ j hj
    rw [T.askedBefore_zero] at hj
    exact absurd hj (notMem_empty j)
  | succ k ih =>
    intro hyp ha j hj
    rw [T.askedBefore_succ] at hj
    rcases mem_union.1 hj with hj | hj
    · exact ih (fun r' hr' => hyp r' (Nat.lt_succ_of_lt hr'))
        (preAlive_mono T c (Nat.le_succ k) ha) j hj
    · refine hyp k (Nat.lt_succ_self k) j ?_
      rw [ite_eq_left_of_eq_true _ _ (eq_true ha)]
      exact hj

theorem preAlive_iff {x y : Fin W → Bool} (k : ℕ)
    (hyp : ∀ r' < k, ∀ j ∈ (if preAlive T c (r' + 1) x then T.query r' x else ∅), y j = x j) :
    ∀ m ≤ k + 1, (preAlive T c m y ↔ preAlive T c m x) := by
  intro m
  induction m with
  | zero => exact fun _ => iff_of_true (preAlive_zero T c y) (preAlive_zero T c x)
  | succ m ih =>
    intro hm
    have hmk : m ≤ k := Nat.le_of_succ_le_succ hm
    rw [preAlive_succ, preAlive_succ, ih (Nat.le_succ_of_le hmk)]
    refine and_congr_right fun ha => forall_congr' fun h => ?_
    have hag : ∀ j ∈ T.askedBefore m x, y j = x j :=
      preAlive_agree T c m (fun r' hr' => hyp r' (lt_of_lt_of_le hr' hmk)) ha
    rw [coinIdx_congr T (r := ⟨m, h⟩) hag]

end Coins

/-- The tree of the pruned algorithm with coins `c` fixed in advance: batch `r` of `T` is
run while the coins `0, …, r` on the path succeed, afterwards nothing is requested; the
output is that of `T` if all `d` coins succeed and blank otherwise. -/
def prunedTree (T : BatchAlg (Fin W) Bool (Option (Fin W)) d)
    (c : Fin d × Finset (Fin W) × Fin (W + 1) → Bool) :
    BatchAlg (Fin W) Bool (Option (Fin W)) d where
  query r x := if preAlive T c (r + 1) x then T.query r x else ∅
  out x := if preAlive T c d x then T.out x else none
  query_consistent := by
    intro r x y hyp
    have hiff := preAlive_iff T c r hyp (r + 1) le_rfl
    by_cases ha : preAlive T c (r + 1) x
    · rw [ite_eq_left_of_eq_true _ _ (eq_true ha), ite_eq_left_of_eq_true _ _ (eq_true (hiff.2 ha))]
      exact T.query_congr
        (preAlive_agree T c r hyp (preAlive_mono T c (Nat.le_succ r) ha))
    · rw [ite_eq_right_of_eq_false _ _ (eq_false ha),
        ite_eq_right_of_eq_false _ _ (eq_false fun h => ha (hiff.1 h))]
  out_consistent := by
    intro x y hyp
    have hiff := preAlive_iff T c d hyp d (Nat.le_succ d)
    by_cases ha : preAlive T c d x
    · rw [ite_eq_left_of_eq_true _ _ (eq_true ha), ite_eq_left_of_eq_true _ _ (eq_true (hiff.2 ha))]
      have hag := preAlive_agree T c d hyp ha
      exact T.out_consistent x y fun r' hr' j hj =>
        hag j (T.query_subset_askedBefore hr' x hj)
    · rw [ite_eq_right_of_eq_false _ _ (eq_false ha),
        ite_eq_right_of_eq_false _ _ (eq_false fun h => ha (hiff.1 h))]

section PrunedTree

variable (T : BatchAlg (Fin W) Bool (Option (Fin W)) d)
  (c : Fin d × Finset (Fin W) × Fin (W + 1) → Bool)

theorem prunedTree_query (r : ℕ) (x : Fin W → Bool) :
    (prunedTree T c).query r x = if preAlive T c (r + 1) x then T.query r x else ∅ := rfl

theorem prunedTree_out (x : Fin W → Bool) :
    (prunedTree T c).out x = if preAlive T c d x then T.out x else none := rfl

theorem prunedTree_query_subset (r : ℕ) (x : Fin W → Bool) :
    (prunedTree T c).query r x ⊆ T.query r x := by
  rw [prunedTree_query]
  split_ifs
  · exact Subset.refl _
  · exact empty_subset _

theorem prunedTree_askedBefore {k : ℕ} {x : Fin W → Bool} (ha : preAlive T c k x) :
    (prunedTree T c).askedBefore k x = T.askedBefore k x := by
  unfold BatchAlg.askedBefore
  refine biUnion_congr rfl fun r hr => ?_
  rw [prunedTree_query, ite_eq_left_of_eq_true _ _
    (eq_true (preAlive_mono T c (Nat.succ_le_of_lt (mem_range.1 hr)) ha))]

theorem mem_prunedTree_firstAt (r : ℕ) (x : Fin W → Bool) (j : Fin W) :
    j ∈ (prunedTree T c).firstAt r x ↔ preAlive T c (r + 1) x ∧ j ∈ T.firstAt r x := by
  unfold BatchAlg.firstAt
  by_cases ha : preAlive T c (r + 1) x
  · rw [prunedTree_askedBefore T c (preAlive_mono T c (Nat.le_succ r) ha), prunedTree_query,
      ite_eq_left_of_eq_true _ _ (eq_true ha)]
    exact (and_iff_right ha).symm
  · rw [prunedTree_query, ite_eq_right_of_eq_false _ _ (eq_false ha)]
    simp [ha]

theorem prunedTree_out_eq_some (x : Fin W → Bool) (j : Fin W) :
    (prunedTree T c).out x = some j ↔ preAlive T c d x ∧ T.out x = some j := by
  rw [prunedTree_out]
  by_cases ha : preAlive T c d x
  · rw [ite_eq_left_of_eq_true _ _ (eq_true ha)]
    exact (and_iff_right ha).symm
  · rw [ite_eq_right_of_eq_false _ _ (eq_false ha)]
    simp [ha]

end PrunedTree

/-! ### Independent coins -/

theorem bern_nonneg {π : ℝ} (h0 : 0 ≤ π) (h1 : π ≤ 1) (b : Bool) : 0 ≤ bern π b := by
  cases b
  · simpa [bern] using h1
  · simpa [bern] using h0

/-- For independent coins, the probability that all coins of a set `J` succeed is the
product of their success probabilities. -/
theorem coin_sum {I : Type*} [Fintype I] [DecidableEq I] (π : I → ℝ) (J : Finset I) :
    ∑ c : I → Bool, (∏ i, bern (π i) (c i)) * (if ∀ i ∈ J, c i = true then 1 else 0)
      = ∏ i ∈ J, π i := by
  have h : ∀ c : I → Bool,
      (∏ i, bern (π i) (c i)) * (if ∀ i ∈ J, c i = true then (1 : ℝ) else 0)
      = ∏ i, (bern (π i) (c i) * if i ∈ J then (if c i = true then (1 : ℝ) else 0) else 1) := by
    intro c
    rw [prod_mul_distrib, prod_ite_mem, univ_inter, prod_ite_zero, prod_const_one]
    congr
  have h' : ∀ i : I,
      ∑ b : Bool, (bern (π i) b * if i ∈ J then (if b = true then (1 : ℝ) else 0) else 1)
      = if i ∈ J then π i else 1 := by
    intro i
    rw [Fintype.sum_bool]
    by_cases hi : i ∈ J <;> simp [bern, hi]
  rw [sum_congr rfl fun c _ => h c,
    ← Fintype.prod_sum
      (fun i b => bern (π i) b * if i ∈ J then (if b = true then (1 : ℝ) else 0) else 1),
    prod_congr rfl fun i _ => h' i, prod_ite_mem, univ_inter]

theorem coin_sum_one {I : Type*} [Fintype I] [DecidableEq I] (π : I → ℝ) :
    ∑ c : I → Bool, ∏ i, bern (π i) (c i) = 1 := by
  have h := coin_sum π ∅
  simpa using h

theorem prod_fin_filter_lt (f : ℕ → ℝ) {k : ℕ} (hk : k ≤ d) :
    ∏ r ∈ (univ : Finset (Fin d)).filter (fun r => r.val < k), f r.val
      = ∏ r ∈ range k, f r := by
  rw [prod_filter, Fin.prod_univ_eq_prod_range (fun i => if i < k then f i else 1) d,
    ← prod_filter]
  refine prod_congr ?_ fun _ _ => rfl
  ext i
  simp only [mem_filter, mem_range]
  omega

/-- The probability that the first `k` coins on the path of `x` succeed is `survTo k x`. -/
theorem surv_coin (lam : ℝ) (p : Fin W → ℝ) (T : BatchAlg (Fin W) Bool O d) {k : ℕ}
    (hk : k ≤ d) (x : Fin W → Bool) :
    ∑ c : Fin d × Finset (Fin W) × Fin (W + 1) → Bool,
        (∏ i, bern (coinP lam p K i) (c i)) * (if preAlive T c k x then 1 else 0)
      = survTo lam p K T k x := by
  have hJ : ∀ c : Fin d × Finset (Fin W) × Fin (W + 1) → Bool,
      preAlive T c k x ↔
        ∀ i ∈ ((univ : Finset (Fin d)).filter (fun r => r.val < k)).image
          (fun r => coinIdx T r x), c i = true := by
    intro c
    simp only [preAlive, mem_image, mem_filter, mem_univ, true_and, forall_exists_index, and_imp,
      forall_apply_eq_imp_iff₂]
  rw [sum_congr rfl fun c _ => by rw [if_congr (hJ c) rfl rfl], coin_sum,
    prod_image (fun r _ r' _ h => congrArg Prod.fst h)]
  simp only [coinP_coinIdx]
  exact prod_fin_filter_lt (fun r => contProb lam p K T r x) hk

/-! ### The realised pruned algorithm -/

variable {σ : Type*} [Fintype σ]

/-- The pruned algorithm as an input-independent mixture of deterministic trees: the seed
is a seed of `𝒜` together with one independent coin for every (batch, exposed set, observed
number of ones). -/
noncomputable def prunedAlg (𝒜 : RandAlg σ (Fin W) Bool (Option (Fin W)) d) (lam : ℝ)
    (p : Fin W → ℝ) (K : ℕ) (hlam : 0 ≤ lam) (hp : ∀ j, 0 ≤ p j ∧ p j ≤ 1) :
    RandAlg (σ × (Fin d × Finset (Fin W) × Fin (W + 1) → Bool)) (Fin W) Bool
      (Option (Fin W)) d where
  q s := 𝒜.q s.1 * ∏ i, bern (coinP lam p K i) (s.2 i)
  q_nonneg s := mul_nonneg (𝒜.q_nonneg _)
    (prod_nonneg fun i _ => bern_nonneg (coinP_nonneg hlam hp i) (coinP_le_one lam p i) _)
  q_sum := by
    rw [Fintype.sum_prod_type]
    simp only [← mul_sum, coin_sum_one, mul_one]
    exact 𝒜.q_sum
  tree s := prunedTree (𝒜.tree s.1) s.2

section PrunedAlg

variable (𝒜 : RandAlg σ (Fin W) Bool (Option (Fin W)) d) {lam : ℝ} {p : Fin W → ℝ}
  (hlam : 0 ≤ lam) (hp : ∀ j, 0 ≤ p j ∧ p j ≤ 1)

/-- Summation over the advance coins of an event of the form "alive to batch `k` and an
event `G` of the original seed". -/
theorem prunedAlg_sum {k : ℕ} (hk : k ≤ d) (x : Fin W → Bool) (G : σ → Prop)
    [DecidablePred G] (E : σ × (Fin d × Finset (Fin W) × Fin (W + 1) → Bool) → Prop)
    [DecidablePred E] (hE : ∀ s c, E (s, c) ↔ preAlive (𝒜.tree s) c k x ∧ G s) :
    (∑ s', if E s' then (prunedAlg 𝒜 lam p K hlam hp).q s' else 0)
      = ∑ s, 𝒜.q s * if G s then survTo lam p K (𝒜.tree s) k x else 0 := by
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun s _ => ?_
  have hterm : ∀ c : Fin d × Finset (Fin W) × Fin (W + 1) → Bool,
      (if E (s, c) then (prunedAlg 𝒜 lam p K hlam hp).q (s, c) else 0)
      = 𝒜.q s * (if G s then
          ((∏ i, bern (coinP lam p K i) (c i)) * if preAlive (𝒜.tree s) c k x then 1 else 0)
          else 0) := by
    intro c
    have hq : (prunedAlg 𝒜 lam p K hlam hp).q (s, c)
        = 𝒜.q s * ∏ i, bern (coinP lam p K i) (c i) := rfl
    rw [hq]
    by_cases hG : G s
    · by_cases ha : preAlive (𝒜.tree s) c k x
      · rw [ite_eq_left_of_eq_true _ _ (eq_true ((hE s c).2 ⟨ha, hG⟩)),
          ite_eq_left_of_eq_true _ _ (eq_true hG), ite_eq_left_of_eq_true _ _ (eq_true ha), mul_one]
      · rw [ite_eq_right_of_eq_false _ _ (eq_false fun h => ha ((hE s c).1 h).1),
          ite_eq_left_of_eq_true _ _ (eq_true hG), ite_eq_right_of_eq_false _ _ (eq_false ha), mul_zero,
          mul_zero]
    · rw [ite_eq_right_of_eq_false _ _ (eq_false fun h => hG ((hE s c).1 h).2),
        ite_eq_right_of_eq_false _ _ (eq_false hG), mul_zero]
  rw [sum_congr rfl fun c _ => hterm c, ← mul_sum]
  congr 1
  by_cases hG : G s
  · simp only [hG, ite_true]
    exact surv_coin lam p (𝒜.tree s) hk x
  · simp [hG]

theorem prunedAlg_firstProb {r : ℕ} (hr : r < d) (j : Fin W) (x : Fin W → Bool) :
    (prunedAlg 𝒜 lam p K hlam hp).firstProb j r x = prunedFirst 𝒜 lam p K j r x := by
  unfold RandAlg.firstProb prunedFirst
  exact prunedAlg_sum 𝒜 hlam hp (Nat.succ_le_of_lt hr) x
    (fun s => j ∈ (𝒜.tree s).firstAt r x) _
    (fun s c => mem_prunedTree_firstAt (𝒜.tree s) c r x j)

theorem prunedAlg_askedBefore {k : ℕ} (hk : k ≤ d) (j : Fin W) (x : Fin W → Bool) :
    (∑ s', if j ∈ ((prunedAlg 𝒜 lam p K hlam hp).tree s').askedBefore k x
        then (prunedAlg 𝒜 lam p K hlam hp).q s' else 0)
      = prunedLoad 𝒜 lam p K j k x := by
  unfold prunedLoad
  rw [sum_congr rfl fun s' _ => BatchAlg.ite_mem_askedBefore _ k x j _, sum_comm]
  refine sum_congr rfl fun r hr => ?_
  exact prunedAlg_firstProb 𝒜 hlam hp (lt_of_lt_of_le (mem_range.1 hr) hk) j x

theorem prunedAlg_outProb (j : Fin W) (x : Fin W → Bool) :
    (prunedAlg 𝒜 lam p K hlam hp).outProb (some j) x = prunedOut 𝒜 lam p K j x := by
  unfold RandAlg.outProb prunedOut
  exact prunedAlg_sum 𝒜 hlam hp le_rfl x
    (fun s => (𝒜.tree s).out x = some j) _
    (fun s c => prunedTree_out_eq_some (𝒜.tree s) c x j)

theorem prunedAlg_query_subset (s : σ) (c : Fin d × Finset (Fin W) × Fin (W + 1) → Bool)
    (r : ℕ) (x : Fin W → Bool) :
    ((prunedAlg 𝒜 lam p K hlam hp).tree (s, c)).query r x ⊆ (𝒜.tree s).query r x :=
  prunedTree_query_subset (𝒜.tree s) c r x

end PrunedAlg

/-! ## D. Cost and mass bounds -/

section Bounds

variable {O' : Type*} (𝒜 : RandAlg σ (Fin W) Bool O' d) {lam : ℝ} {p : Fin W → ℝ}

theorem prunedFirst_nonneg (hlam : 0 ≤ lam) (hp : ∀ j, 0 ≤ p j ∧ p j ≤ 1) (j : Fin W) (r : ℕ)
    (x : Fin W → Bool) : 0 ≤ prunedFirst 𝒜 lam p K j r x := by
  unfold prunedFirst
  refine sum_nonneg fun s _ => mul_nonneg (𝒜.q_nonneg s) ?_
  split_ifs
  · exact survTo_nonneg _ hlam hp _ x
  · exact le_rfl

theorem prunedLoad_nonneg (hlam : 0 ≤ lam) (hp : ∀ j, 0 ≤ p j ∧ p j ≤ 1) (j : Fin W) (k : ℕ)
    (x : Fin W → Bool) : 0 ≤ prunedLoad 𝒜 lam p K j k x :=
  sum_nonneg fun r _ => prunedFirst_nonneg 𝒜 hlam hp j r x

theorem prunedLoad_mono (hlam : 0 ≤ lam) (hp : ∀ j, 0 ≤ p j ∧ p j ≤ 1) (j : Fin W)
    {k k' : ℕ} (h : k ≤ k') (x : Fin W → Bool) :
    prunedLoad 𝒜 lam p K j k x ≤ prunedLoad 𝒜 lam p K j k' x :=
  sum_le_sum_of_subset_of_nonneg (range_mono h) fun r _ _ => prunedFirst_nonneg 𝒜 hlam hp j r x

theorem prunedMiss_nonneg (hlam : 0 ≤ lam) (hp : ∀ j, 0 ≤ p j ∧ p j ≤ 1) (x : Fin W → Bool) :
    0 ≤ prunedMiss 𝒜 lam p K x :=
  sum_nonneg fun s _ =>
    mul_nonneg (𝒜.q_nonneg s) (sub_nonneg.2 (survTo_le_one _ hlam hp d x))

/-- The first batch of the pruned algorithm does not depend on the input. -/
theorem prunedLoad_one_const (j : Fin W) (x x' : Fin W → Bool) :
    prunedLoad 𝒜 lam p K j 1 x = prunedLoad 𝒜 lam p K j 1 x' := by
  unfold prunedLoad prunedFirst
  rw [sum_range_one, sum_range_one]
  refine sum_congr rfl fun s _ => ?_
  have hq : (𝒜.tree s).firstAt 0 x = (𝒜.tree s).firstAt 0 x' := by
    unfold BatchAlg.firstAt
    rw [BatchAlg.askedBefore_zero, BatchAlg.askedBefore_zero,
      (𝒜.tree s).query_consistent 0 x' x fun r' hr' => absurd hr' (Nat.not_lt_zero _)]
  have hs : survTo lam p K (𝒜.tree s) (0 + 1) x = survTo lam p K (𝒜.tree s) (0 + 1) x' := by
    unfold survTo contProb Zratio
    simp [BatchAlg.askedBefore_zero, onesIn_empty]
  rw [hq, hs]

/-- Total pruned load on an input, as a sum over seeds and batches. -/
theorem sum_prunedLoad (k : ℕ) (x : Fin W → Bool) :
    ∑ j, prunedLoad 𝒜 lam p K j k x
      = ∑ s, 𝒜.q s * ∑ r ∈ range k,
          (((𝒜.tree s).firstAt r x).card : ℝ) * survTo lam p K (𝒜.tree s) (r + 1) x := by
  unfold prunedLoad prunedFirst
  have key : ∀ r : ℕ,
      ∑ j, ∑ s, 𝒜.q s * (if j ∈ (𝒜.tree s).firstAt r x
          then survTo lam p K (𝒜.tree s) (r + 1) x else 0)
        = ∑ s, 𝒜.q s * ((((𝒜.tree s).firstAt r x).card : ℝ)
            * survTo lam p K (𝒜.tree s) (r + 1) x) := by
    intro r
    rw [sum_comm]
    refine sum_congr rfl fun s _ => ?_
    rw [← mul_sum, sum_ite_mem, univ_inter, sum_const, nsmul_eq_mul]
  rw [sum_comm, sum_congr rfl fun r _ => key r, sum_comm]
  exact sum_congr rfl fun s _ => by rw [mul_sum]

theorem sum_prunedLoad_le_expCost (hlam : 0 ≤ lam) (hp : ∀ j, 0 ≤ p j ∧ p j ≤ 1)
    (x : Fin W → Bool) : ∑ j, prunedLoad 𝒜 lam p K j d x ≤ 𝒜.expCost x := by
  rw [sum_prunedLoad]
  unfold RandAlg.expCost
  refine sum_le_sum fun s _ => mul_le_mul_of_nonneg_left ?_ (𝒜.q_nonneg s)
  rw [BatchAlg.cost_eq, Nat.cast_sum]
  refine sum_le_sum fun r _ => ?_
  exact mul_le_of_le_one_right (Nat.cast_nonneg _) (survTo_le_one _ hlam hp _ x)

theorem meanLoad_nonneg (hlam : 0 ≤ lam) (hp : ∀ j, 0 ≤ p j ∧ p j ≤ 1) (j : Fin W) :
    0 ≤ meanLoad 𝒜 lam p K j :=
  sum_nonneg fun x _ =>
    mul_nonneg ((isLaw_bernLaw p hp).1 x) (prunedLoad_nonneg 𝒜 hlam hp j d x)

theorem sliceLoad_nonneg (hlam : 0 ≤ lam) (hp : ∀ j, 0 ≤ p j ∧ p j ≤ 1) (j : Fin W) :
    0 ≤ sliceLoad 𝒜 lam p K j :=
  sum_nonneg fun x _ => mul_nonneg (sliceLaw_nonneg hp x) (prunedLoad_nonneg 𝒜 hlam hp j d x)

/-- The first batch is charged in full to the mean load. -/
theorem prunedLoad_one_le_meanLoad (hlam : 0 ≤ lam) (hp : ∀ j, 0 ≤ p j ∧ p j ≤ 1)
    (hd : 1 ≤ d) (j : Fin W) (x : Fin W → Bool) :
    prunedLoad 𝒜 lam p K j 1 x ≤ meanLoad 𝒜 lam p K j := by
  unfold meanLoad
  calc prunedLoad 𝒜 lam p K j 1 x
      = ∑ y, bernLaw p y * prunedLoad 𝒜 lam p K j 1 x := by
        rw [← sum_mul, (isLaw_bernLaw p hp).2, one_mul]
    _ ≤ ∑ y, bernLaw p y * prunedLoad 𝒜 lam p K j d y := by
        refine sum_le_sum fun y _ => mul_le_mul_of_nonneg_left ?_ ((isLaw_bernLaw p hp).1 y)
        rw [prunedLoad_one_const 𝒜 j x y]
        exact prunedLoad_mono 𝒜 hlam hp j hd y

/-- Per tree: the product expectation of the pruned cost is at most `λ` times the slice
expectation of the original cost. -/
theorem tree_pruned_cost_le (T : BatchAlg (Fin W) Bool O' d) (hlam : 0 ≤ lam)
    (hp : ∀ j, 0 ≤ p j ∧ p j ≤ 1) :
    ∑ x, bernLaw p x * ∑ r ∈ range d,
        (((T.firstAt r x).card : ℝ) * survTo lam p K T (r + 1) x)
      ≤ lam * ∑ x, sliceLaw p K x * (T.cost x : ℝ) := by
  have hcm : ∀ r : ℕ, ∑ x, bernLaw p x * (Zratio p K (T.askedBefore r x) x
      * ((T.firstAt r x).card : ℝ)) = ∑ x, sliceLaw p K x * ((T.firstAt r x).card : ℝ) :=
    fun r => change_of_measure T r (fun x => ((T.firstAt r x).card : ℝ))
      fun x y h => by rw [T.firstAt_congr h]
  calc ∑ x, bernLaw p x * ∑ r ∈ range d,
        (((T.firstAt r x).card : ℝ) * survTo lam p K T (r + 1) x)
      ≤ ∑ x, bernLaw p x * ∑ r ∈ range d,
          (lam * (Zratio p K (T.askedBefore r x) x * ((T.firstAt r x).card : ℝ))) := by
        refine sum_le_sum fun x _ => mul_le_mul_of_nonneg_left ?_ ((isLaw_bernLaw p hp).1 x)
        refine sum_le_sum fun r _ => ?_
        calc ((T.firstAt r x).card : ℝ) * survTo lam p K T (r + 1) x
            ≤ ((T.firstAt r x).card : ℝ) * (lam * Zratio p K (T.askedBefore r x) x) :=
              mul_le_mul_of_nonneg_left (survTo_succ_le T hlam hp r x) (Nat.cast_nonneg _)
          _ = _ := by ring
    _ = lam * ∑ r ∈ range d, ∑ x, bernLaw p x * (Zratio p K (T.askedBefore r x) x
          * ((T.firstAt r x).card : ℝ)) := by
        simp only [mul_sum]
        rw [sum_comm]
        refine sum_congr rfl fun r _ => sum_congr rfl fun x _ => ?_
        ring
    _ = lam * ∑ x, sliceLaw p K x * (T.cost x : ℝ) := by
        congr 1
        rw [sum_congr rfl fun r _ => hcm r, sum_comm]
        refine sum_congr rfl fun x _ => ?_
        rw [← mul_sum, T.cost_eq, Nat.cast_sum]

/-- The product expectation of the pruned cost is at most `λ T`. -/
theorem sum_meanLoad_le (hlam : 0 ≤ lam) (hp : ∀ j, 0 ≤ p j ∧ p j ≤ 1)
    (hpos : 0 < pbin p univ (K : ℤ)) {Tc : ℝ} (hT : ∀ x, wt x = K → 𝒜.expCost x ≤ Tc) :
    ∑ j, meanLoad 𝒜 lam p K j ≤ lam * Tc := by
  unfold meanLoad
  rw [sum_comm]
  calc ∑ x, ∑ j, bernLaw p x * prunedLoad 𝒜 lam p K j d x
      = ∑ s, 𝒜.q s * ∑ x, bernLaw p x * ∑ r ∈ range d,
          ((((𝒜.tree s).firstAt r x).card : ℝ) * survTo lam p K (𝒜.tree s) (r + 1) x) := by
        simp only [← mul_sum, sum_prunedLoad]
        simp only [mul_sum]
        rw [sum_comm]
        refine sum_congr rfl fun s _ => sum_congr rfl fun x _ => ?_
        simp only [← mul_sum]
        ring
    _ ≤ ∑ s, 𝒜.q s * (lam * ∑ x, sliceLaw p K x * ((𝒜.tree s).cost x : ℝ)) :=
        sum_le_sum fun s _ =>
          mul_le_mul_of_nonneg_left (tree_pruned_cost_le (𝒜.tree s) hlam hp) (𝒜.q_nonneg s)
    _ = lam * ∑ x, sliceLaw p K x * 𝒜.expCost x := by
        unfold RandAlg.expCost
        simp only [mul_sum]
        rw [sum_comm]
        refine sum_congr rfl fun x _ => sum_congr rfl fun s _ => ?_
        ring
    _ ≤ lam * Tc :=
        mul_le_mul_of_nonneg_left (sliceLaw_sum_le hp hpos _ hT) hlam

/-- Under the slice law the expected pruned cost is at most `T`. -/
theorem sum_sliceLoad_le (hlam : 0 ≤ lam) (hp : ∀ j, 0 ≤ p j ∧ p j ≤ 1)
    (hpos : 0 < pbin p univ (K : ℤ)) {Tc : ℝ} (hT : ∀ x, wt x = K → 𝒜.expCost x ≤ Tc) :
    ∑ j, sliceLoad 𝒜 lam p K j ≤ Tc := by
  unfold sliceLoad
  rw [sum_comm]
  simp only [← mul_sum]
  exact sliceLaw_sum_le hp hpos _ fun x hx =>
    (sum_prunedLoad_le_expCost 𝒜 hlam hp x).trans (hT x hx)

end Bounds

section OutBounds

variable (𝒜 : RandAlg σ (Fin W) Bool (Option (Fin W)) d) {lam : ℝ} {p : Fin W → ℝ}

theorem prunedOut_nonneg (hlam : 0 ≤ lam) (hp : ∀ j, 0 ≤ p j ∧ p j ≤ 1) (j : Fin W)
    (x : Fin W → Bool) : 0 ≤ prunedOut 𝒜 lam p K j x := by
  unfold prunedOut
  refine sum_nonneg fun s _ => mul_nonneg (𝒜.q_nonneg s) ?_
  split_ifs
  · exact survTo_nonneg _ hlam hp _ x
  · exact le_rfl

theorem meanOut_nonneg (hlam : 0 ≤ lam) (hp : ∀ j, 0 ≤ p j ∧ p j ≤ 1) (j : Fin W) :
    0 ≤ meanOut 𝒜 lam p K j :=
  sum_nonneg fun x _ =>
    mul_nonneg ((isLaw_bernLaw p hp).1 x) (prunedOut_nonneg 𝒜 hlam hp j x)

theorem sum_ite_eq_some_le (o : Option (Fin W)) {a : ℝ} (ha : 0 ≤ a) :
    (∑ j : Fin W, if o = some j then a else 0) ≤ a := by
  cases o with
  | none => simpa using ha
  | some i => simp

theorem sum_prunedOut_le (hlam : 0 ≤ lam) (hp : ∀ j, 0 ≤ p j ∧ p j ≤ 1) (x : Fin W → Bool) :
    ∑ j, prunedOut 𝒜 lam p K j x ≤ 1 := by
  unfold prunedOut
  rw [sum_comm]
  simp only [← mul_sum]
  calc ∑ s, 𝒜.q s * ∑ j, (if (𝒜.tree s).out x = some j
          then survTo lam p K (𝒜.tree s) d x else 0)
      ≤ ∑ s, 𝒜.q s * 1 := by
        refine sum_le_sum fun s _ => mul_le_mul_of_nonneg_left ?_ (𝒜.q_nonneg s)
        exact (sum_ite_eq_some_le _ (survTo_nonneg _ hlam hp d x)).trans
          (survTo_le_one _ hlam hp d x)
    _ = 1 := by simp only [mul_one, 𝒜.q_sum]

/-- The pruned output probabilities have total product mass at most one. -/
theorem sum_meanOut_le (hlam : 0 ≤ lam) (hp : ∀ j, 0 ≤ p j ∧ p j ≤ 1) :
    ∑ j, meanOut 𝒜 lam p K j ≤ 1 := by
  unfold meanOut
  rw [sum_comm]
  simp only [← mul_sum]
  calc ∑ x, bernLaw p x * ∑ j, prunedOut 𝒜 lam p K j x
      ≤ ∑ x, bernLaw p x * 1 :=
        sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (sum_prunedOut_le 𝒜 hlam hp x)
          ((isLaw_bernLaw p hp).1 x)
    _ = 1 := by simp only [mul_one, (isLaw_bernLaw p hp).2]

/-- Coupling: pruning loses at most the pruning probability from every output. -/
theorem prunedOut_ge (hlam : 0 ≤ lam) (hp : ∀ j, 0 ≤ p j ∧ p j ≤ 1) (j : Fin W)
    (x : Fin W → Bool) :
    𝒜.outProb (some j) x - prunedMiss 𝒜 lam p K x ≤ prunedOut 𝒜 lam p K j x := by
  unfold RandAlg.outProb prunedMiss prunedOut
  rw [← sum_sub_distrib]
  refine sum_le_sum fun s _ => ?_
  have h1 := survTo_le_one (𝒜.tree s) hlam hp d x (K := K)
  have hq := 𝒜.q_nonneg s
  split_ifs
  · linarith
  · nlinarith

end OutBounds

/-! ## E. Continuity in `p` and the balanced product -/

section Continuity

variable {X : Type*} [TopologicalSpace X] {P : X → Fin W → ℝ}

theorem continuous_bern_comp (hP : Continuous P) (j : Fin W) (b : Bool) :
    Continuous fun t => bern (P t j) b := by
  have hj : Continuous fun t => P t j := (continuous_apply j).comp hP
  cases b
  · simp only [bern, Bool.false_eq_true, ite_false]
    exact continuous_const.sub hj
  · simp only [bern, ite_true]
    exact hj

theorem continuous_bernLaw_comp (hP : Continuous P) (x : Fin W → Bool) :
    Continuous fun t => bernLaw (P t) x := by
  unfold bernLaw prodLaw
  exact continuous_finsetProd _ fun j _ => continuous_bern_comp hP j (x j)

theorem continuous_pbin_comp (hP : Continuous P) (s : Finset (Fin W)) (c : ℤ) :
    Continuous fun t => pbin (P t) s c := by
  unfold pbin
  refine continuous_finsetSum _ fun u _ => ?_
  by_cases h : (u.card : ℤ) = c
  · simp only [h, ite_true]
    exact (continuous_finsetProd _ fun j _ => (continuous_apply j).comp hP).mul
      (continuous_finsetProd _ fun j _ => continuous_const.sub ((continuous_apply j).comp hP))
  · simp only [h, ite_false]
    exact continuous_const

variable (hP : Continuous P) (hpos : ∀ t, pbin (P t) univ (K : ℤ) ≠ 0)
include hP hpos

theorem continuous_survTo_comp {lam : ℝ} (T : BatchAlg (Fin W) Bool O d) (k : ℕ)
    (x : Fin W → Bool) : Continuous fun t => survTo lam (P t) K T k x := by
  unfold survTo contProb Zratio
  exact continuous_finsetProd _ fun r _ => continuous_const.min
    (continuous_const.mul ((continuous_pbin_comp hP _ _).div (continuous_pbin_comp hP _ _) hpos))

theorem continuous_sliceLaw_comp (x : Fin W → Bool) :
    Continuous fun t => sliceLaw (P t) K x := by
  unfold sliceLaw
  by_cases h : wt x = K
  · simp only [h, ite_true]
    exact (continuous_bernLaw_comp hP x).div (continuous_pbin_comp hP _ _) hpos
  · simp only [h, ite_false]
    exact continuous_const

theorem continuous_prunedLoad_comp {O' : Type*} (𝒜 : RandAlg σ (Fin W) Bool O' d) (lam : ℝ)
    (j : Fin W) (k : ℕ) (x : Fin W → Bool) :
    Continuous fun t => prunedLoad 𝒜 lam (P t) K j k x := by
  unfold prunedLoad prunedFirst
  refine continuous_finsetSum _ fun r _ => continuous_finsetSum _ fun s _ =>
    continuous_const.mul ?_
  by_cases h : j ∈ (𝒜.tree s).firstAt r x
  · simp only [h, ite_true]
    exact continuous_survTo_comp hP hpos _ _ x
  · simp only [h, ite_false]
    exact continuous_const

theorem continuous_prunedOut_comp (𝒜 : RandAlg σ (Fin W) Bool (Option (Fin W)) d) (lam : ℝ)
    (j : Fin W) (x : Fin W → Bool) :
    Continuous fun t => prunedOut 𝒜 lam (P t) K j x := by
  unfold prunedOut
  refine continuous_finsetSum _ fun s _ => continuous_const.mul ?_
  by_cases h : (𝒜.tree s).out x = some j
  · simp only [h, ite_true]
    exact continuous_survTo_comp hP hpos _ _ x
  · simp only [h, ite_false]
    exact continuous_const

theorem continuous_meanLoad_comp {O' : Type*} (𝒜 : RandAlg σ (Fin W) Bool O' d) (lam : ℝ)
    (j : Fin W) : Continuous fun t => meanLoad 𝒜 lam (P t) K j := by
  unfold meanLoad
  exact continuous_finsetSum _ fun x _ =>
    (continuous_bernLaw_comp hP x).mul (continuous_prunedLoad_comp hP hpos 𝒜 lam j d x)

theorem continuous_sliceLoad_comp {O' : Type*} (𝒜 : RandAlg σ (Fin W) Bool O' d) (lam : ℝ)
    (j : Fin W) : Continuous fun t => sliceLoad 𝒜 lam (P t) K j := by
  unfold sliceLoad
  exact continuous_finsetSum _ fun x _ =>
    (continuous_sliceLaw_comp hP hpos x).mul (continuous_prunedLoad_comp hP hpos 𝒜 lam j d x)

theorem continuous_meanOut_comp (𝒜 : RandAlg σ (Fin W) Bool (Option (Fin W)) d) (lam : ℝ)
    (j : Fin W) : Continuous fun t => meanOut 𝒜 lam (P t) K j := by
  unfold meanOut
  exact continuous_finsetSum _ fun x _ =>
    (continuous_bernLaw_comp hP x).mul (continuous_prunedOut_comp hP hpos 𝒜 lam j x)

end Continuity

section Balanced

open SearchBalance

theorem hypersimplex_bounds (p : hypersimplex W K) : ∀ j, 0 ≤ p.val j ∧ p.val j ≤ 1 :=
  fun j => ⟨p.property.1.1 j, p.property.1.2 j⟩

theorem hypersimplex_sum (p : hypersimplex W K) : ∑ j, p.val j = K := p.property.2

theorem hypersimplex_pbin_pos (hKW : K ≤ W) (p : hypersimplex W K) :
    0 < pbin p.val univ (K : ℤ) :=
  pbin_univ_pos hKW (hypersimplex_bounds p) (hypersimplex_sum p)

theorem continuous_meanLoad {O' : Type*} (hKW : K ≤ W) (𝒜 : RandAlg σ (Fin W) Bool O' d)
    (lam : ℝ) (j : Fin W) :
    Continuous fun p : hypersimplex W K => meanLoad 𝒜 lam p.val K j :=
  continuous_meanLoad_comp continuous_subtype_val
    (fun p => (hypersimplex_pbin_pos hKW p).ne') 𝒜 lam j

theorem continuous_sliceLoad {O' : Type*} (hKW : K ≤ W) (𝒜 : RandAlg σ (Fin W) Bool O' d)
    (lam : ℝ) (j : Fin W) :
    Continuous fun p : hypersimplex W K => sliceLoad 𝒜 lam p.val K j :=
  continuous_sliceLoad_comp continuous_subtype_val
    (fun p => (hypersimplex_pbin_pos hKW p).ne') 𝒜 lam j

theorem continuous_meanOut (hKW : K ≤ W) (𝒜 : RandAlg σ (Fin W) Bool (Option (Fin W)) d)
    (lam : ℝ) (j : Fin W) :
    Continuous fun p : hypersimplex W K => meanOut 𝒜 lam p.val K j :=
  continuous_meanOut_comp continuous_subtype_val
    (fun p => (hypersimplex_pbin_pos hKW p).ne') 𝒜 lam j

/-- The balanced product: a product law on the hypersimplex at which, on every live
coordinate, the pruned mean load, the pruned slice load and the pruned output mass are
simultaneously small. -/
theorem exists_balanced (hfp : Brouwer W) (hK1 : 1 ≤ K) (hKW : K < W)
    (𝒜 : RandAlg σ (Fin W) Bool (Option (Fin W)) d)
    {lam ζ γ Tc : ℝ} (hlam : 1 ≤ lam) (hζ : 0 ≤ ζ) (hγ : 0 < γ) (hTc : 0 < Tc)
    (hT : ∀ x, wt x = K → 𝒜.expCost x ≤ Tc) :
    ∃ p : Fin W → ℝ, (∀ j, 0 ≤ p j ∧ p j ≤ 1) ∧ ∑ j, p j = K ∧ ∀ i, 0 < p i →
      meanLoad 𝒜 lam p K i ≤ (lam + ζ + γ) * Tc / ((W : ℝ) - K + 1) ∧
      ζ * sliceLoad 𝒜 lam p K i ≤ (lam + ζ + γ) * Tc / ((W : ℝ) - K + 1) ∧
      meanOut 𝒜 lam p K i ≤ (lam + ζ + γ) / (γ * ((W : ℝ) - K + 1)) := by
  have hlam0 : 0 ≤ lam := zero_le_one.trans hlam
  have hF : ∀ i, Continuous (fun p : hypersimplex W K =>
      meanLoad 𝒜 lam p.val K i + ζ * sliceLoad 𝒜 lam p.val K i
        + γ * Tc * meanOut 𝒜 lam p.val K i) := fun i =>
    ((continuous_meanLoad hKW.le 𝒜 lam i).add
      (continuous_const.mul (continuous_sliceLoad hKW.le 𝒜 lam i))).add
      (continuous_const.mul (continuous_meanOut hKW.le 𝒜 lam i))
  have h0 : ∀ (p : hypersimplex W K) (i : Fin W),
      0 ≤ meanLoad 𝒜 lam p.val K i + ζ * sliceLoad 𝒜 lam p.val K i
        + γ * Tc * meanOut 𝒜 lam p.val K i := fun p i =>
    add_nonneg (add_nonneg (meanLoad_nonneg 𝒜 hlam0 (hypersimplex_bounds p) i)
      (mul_nonneg hζ (sliceLoad_nonneg 𝒜 hlam0 (hypersimplex_bounds p) i)))
      (mul_nonneg (mul_pos hγ hTc).le (meanOut_nonneg 𝒜 hlam0 (hypersimplex_bounds p) i))
  have hB : ∀ p : hypersimplex W K,
      ∑ i, (meanLoad 𝒜 lam p.val K i + ζ * sliceLoad 𝒜 lam p.val K i
        + γ * Tc * meanOut 𝒜 lam p.val K i) ≤ (lam + ζ + γ) * Tc := by
    intro p
    have hb := hypersimplex_bounds p
    have hpos := hypersimplex_pbin_pos hKW.le p
    have h1 := sum_meanLoad_le 𝒜 hlam0 hb hpos hT
    have h2 := mul_le_mul_of_nonneg_left (sum_sliceLoad_le 𝒜 hlam0 hb hpos hT) hζ
    have h3 := mul_le_mul_of_nonneg_left (sum_meanOut_le (K := K) 𝒜 hlam0 hb) (mul_pos hγ hTc).le
    rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum]
    linarith
  obtain ⟨p, hp⟩ := balanced_product hfp hK1 hKW
    (fun p i => meanLoad 𝒜 lam p.val K i + ζ * sliceLoad 𝒜 lam p.val K i
        + γ * Tc * meanOut 𝒜 lam p.val K i) hF h0 hB
  have hb := hypersimplex_bounds p
  refine ⟨p.val, hb, hypersimplex_sum p, fun i hi => ?_⟩
  have hR : ((W - K + 1 : ℕ) : ℝ) = (W : ℝ) - K + 1 := by
    push_cast [Nat.cast_sub hKW.le]
    ring
  have hRpos : (0 : ℝ) < (W : ℝ) - K + 1 := by
    have : (K : ℝ) ≤ W := by exact_mod_cast hKW.le
    linarith
  have h := hp i hi
  rw [hR] at h
  have ha := meanLoad_nonneg (K := K) 𝒜 hlam0 hb i
  have hs := mul_nonneg hζ (sliceLoad_nonneg (K := K) 𝒜 hlam0 hb i)
  have hu := mul_nonneg (mul_pos hγ hTc).le (meanOut_nonneg (K := K) 𝒜 hlam0 hb i)
  refine ⟨by linarith, by linarith, ?_⟩
  have h3 : γ * Tc * meanOut 𝒜 lam p.val K i ≤ (lam + ζ + γ) * Tc / ((W : ℝ) - K + 1) := by
    linarith
  rw [le_div_iff₀ (mul_pos hγ hRpos)]
  rw [le_div_iff₀ hRpos] at h3
  refine le_of_mul_le_mul_right ?_ hTc
  linarith

end Balanced

end AdaptiveSearch
