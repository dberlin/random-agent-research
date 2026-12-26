module

public import CyclicPricing
public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Logic.Equiv.Fin.Basic

@[expose] public section

namespace GeodesicConsensus.DisjointPricing
open Finset Origins Filter Topology
open CyclicPricing hiding Light mandatory_cap mandatory_price
noncomputable section

variable {I : Type} [DecidableEq I] [Fintype I] {r H b t T : ℕ}

/-- The union is a light prefix, allowing arbitrary tie breaking. -/
structure Light (l : I → ℕ) (b H : ℕ) (A : Finset I) (S : Fin t → Finset I) : Prop where
  high : A.card = b
  inside : ∀ k, S k ⊆ A
  width : ∀ k, (S k).card = H
  separate : Pairwise (fun k k' => Disjoint (S k) (S k'))
  lightest : ∀ i ∈ univ.biUnion S, ∀ j ∉ univ.biUnion S, l i ≤ l j
  cost : Fintype.card I * (∑ k, ∑ i ∈ S k, l i) ≤ t * H * ∑ i, l i

/-- Sort once and take distinct ranks for all pairs (deletion, site).
Chebyshev's reverse inequality charges their union, not the heaviest block. -/
theorem disjoint_light_deletions (l : I → ℕ) (room : t * H ≤ b) (size : b ≤ Fintype.card I) :
    ∃ (A : Finset I) (S : Fin t → Finset I), Light l b H A S := by
  let p := (Fintype.equivFin I).symm
  let q := (Tuple.sort (l ∘ p)).trans p
  let e := fun a : Fin t × Fin H => q (Fin.castLE (room.trans size) (finProdFinEquiv a))
  have inj : Function.Injective e := by
    intro a c eq
    have same := congrArg Fin.val (q.injective eq)
    exact finProdFinEquiv.injective (Fin.ext same)
  let S := fun k : Fin t => univ.image fun a : Fin H => e (k, a)
  let U := univ.biUnion S
  have width (k) : (S k).card = H := by
    have h : Function.Injective (fun a : Fin H => e (k, a)) := fun _ _ eq =>
      congrArg Prod.snd (inj eq)
    unfold S
    rw [card_image_of_injective _ h, card_univ, Fintype.card_fin]
  have sep : Pairwise (fun k k' => Disjoint (S k) (S k')) := by
    intro k k' ne
    apply disjoint_left.mpr
    intro i hi hi'
    obtain ⟨a, _, rfl⟩ := mem_image.mp hi
    obtain ⟨a', _, eq⟩ := mem_image.mp hi'
    exact ne (congrArg Prod.fst (inj eq.symm))
  have disj : (↑(univ : Finset (Fin t)) : Set (Fin t)).PairwiseDisjoint S :=
    fun _ _ _ _ ne => sep ne
  have count : U.card = t * H := by rw [card_biUnion disj]; simp [width]
  have rank (i) : i ∈ U ↔ (q.symm i).val < t * H := by
    constructor
    · intro hi
      obtain ⟨k, _, hk⟩ := mem_biUnion.mp hi
      obtain ⟨a, _, rfl⟩ := mem_image.mp hk
      simp only [e, Equiv.symm_apply_apply, Fin.val_castLE]
      exact (finProdFinEquiv (k,a)).isLt
    · intro hi
      let a : Fin (t * H) := ⟨(q.symm i).val, hi⟩
      obtain ⟨⟨k, x⟩, eq⟩ := finProdFinEquiv.surjective a
      refine mem_biUnion.mpr ⟨k, mem_univ _, mem_image.mpr ⟨x, mem_univ _, ?_⟩⟩
      unfold e
      rw [eq]
      exact q.apply_symm_apply i
  have sorted (i) (hi : i ∈ U) (j) (hj : j ∉ U) : l i ≤ l j := by
    have le : q.symm i ≤ q.symm j := ((rank i).mp hi).le.trans (le_of_not_gt (mt (rank j).mpr hj))
    have h : l (q (q.symm i)) ≤ l (q (q.symm j)) := Tuple.monotone_sort (l ∘ p) le
    simpa only [Equiv.apply_symm_apply] using h
  obtain ⟨A, sub, _, ha⟩ := exists_subsuperset_card_eq (subset_univ U) (count.le.trans room)
    (by rwa [card_univ])
  refine ⟨A, S, ha, fun k i hi => sub (mem_biUnion.mpr ⟨k, mem_univ _, hi⟩), width, sep,
    sorted, ?_⟩
  have anti : Antivary (fun i => if i ∈ U then (1:ℕ) else 0) l := by
    intro i j lt
    by_cases hi : i ∈ U
    · simp [hi]; split <;> omega
    · have hj : j ∉ U := fun h => not_lt_of_ge (sorted j h i hi) lt
      simp [hi, hj]
  have cost := anti.card_mul_sum_le_sum_mul_sum
  simp only [ite_mul, one_mul, zero_mul, ← sum_filter, filter_mem_eq_inter, univ_inter,
    sum_const, smul_eq_mul, mul_one, Nat.cast_id] at cost
  rw [← sum_biUnion disj, ← count]
  exact cost

variable {J : Type} [Fintype J] {owner : J → Option I} {orig : Word I → Word J}
  {f : Word J → Bool} {R : Type} (rows : R → J → Option Bool)

/-- Choose the dictionary row separately at every low corner. At a physical
site at most one chosen row can disagree with the accepting corner. -/
theorem mandatory_cap (chart : Chart owner univ orig) (hr : 2 ≤ r) (hH : 3 ≤ H)
    (size : Fintype.card I = 2 * r + H - 2) (ht : 2 ≤ t) (room : t * H ≤ r + H - 1)
    (high : ∀ z, r + (H - 2) < ones z → f (orig z) = true)
    (forced : ∀ z, ones z < r → Mandatory rows (orig z)) :
    ∃ (x : Word I) (v : Fin t → R), ones x = r + H - 1 ∧ f (orig x) = true ∧
      (∀ j, vote rows v (orig x) j ≤ 1 / t) ∧
      (∑ j, vote rows v (orig x) j) ≤ (H : ℝ) * (bits owner univ).card / Fintype.card I := by
  obtain ⟨A, S, h⟩ := disjoint_light_deletions (length owner) room (by omega)
  have low (k) : ones (word (A \ S k)) < r := by
    rw [weight_word, card_sdiff_of_subset (h.inside k), h.high, h.width]; omega
  choose v hv using fun k => forced _ (low k)
  have err (k) (j) : error rows (v k) (orig (word A)) j ≤ bit (j ∈ bits owner (S k)) := by
    apply bit_mono
    intro bad
    apply (physical_change chart (h.inside k) j).mp
    intro same
    exact hv k j (by rw [← same]; exact bad)
  have tp : 0 < (t : ℝ) := by exact_mod_cast (by omega : 0 < t)
  refine ⟨word A, v, by rw [weight_word, h.high], high _ (by rw [weight_word, h.high]; omega),
    ?_, ?_⟩
  · intro j
    apply div_le_div_of_nonneg_right _ tp.le
    apply (sum_le_sum (s := univ) fun k _ => err k j).trans
    rw [bits_sum]
    norm_cast
    apply card_le_one.mpr
    intro k hk k' hk'
    simp only [mem_filter, mem_univ, true_and] at hk hk'
    by_contra ne
    exact disjoint_left.mp (bits_disjoint owner (h.separate ne)) hk hk'
  · have dp : 0 < (Fintype.card I : ℝ) := by exact_mod_cast (by omega : 0 < Fintype.card I)
    have bill (k) : (∑ j, error rows (v k) (orig (word A)) j) ≤
        ((∑ i ∈ S k, length owner i : ℕ) : ℝ) := by
      apply (sum_le_sum (s := univ) fun j _ => err k j).trans_eq
      rw [bits_sum, ← support_cost]
      congr 2
      ext j
      simp only [mem_filter, mem_univ, true_and]
    unfold vote
    rw [← sum_div, sum_comm, support_cost]
    apply (div_le_div_of_nonneg_right (sum_le_sum fun k _ => bill k) tp.le).trans
    rw [div_le_div_iff₀ tp dp, mul_comm _ (Fintype.card I : ℝ)]
    have cost : (Fintype.card I : ℝ) * (∑ k, ((∑ i ∈ S k, length owner i : ℕ) : ℝ)) ≤
        t * (H : ℝ) * (∑ i, length owner i : ℕ) := by exact_mod_cast h.cost
    exact cost.trans_eq (by ring)

/-- The disjoint form of the strict pointwise price (2), for any allowed
number of deletions. -/
theorem mandatory_price {h w ε price : ℝ}
    (chart : Chart owner univ orig) (hr : 2 ≤ r) (hH : 3 ≤ H)
    (size : Fintype.card I = 2 * r + H - 2) (ht : 2 ≤ t) (room : t * H ≤ r + H - 1)
    (high : ∀ z, r + (H - 2) < ones z → f (orig z) = true)
    (forced : ∀ z, ones z < r → Mandatory rows (orig z))
    (heavy : ∀ a, h + w ≤ ((univ.filter fun j => rows a j ≠ none).card : ℝ))
    (lp : 0 ≤ price) (cover : CoversVote rows f t (1 / t) price (h + ε*w)) :
    (1-ε)*w < price * ((H : ℝ) * (bits owner univ).card / Fintype.card I) := by
  obtain ⟨x, v, _, accept, cap, bill⟩ := mandatory_cap rows chart hr hH size ht room high forced
  have mean : h + w ≤ (∑ k, ((univ.filter fun j => rows (v k) j ≠ none).card : ℝ)) / t := by
    apply (le_div_iff₀ (Nat.cast_pos.mpr (by omega : 0 < t))).mpr
    simpa [mul_comm, add_mul] using sum_le_sum (s := univ) fun k _ => heavy (v k)
  by_contra! bad
  have reject := cover _ v cap (by linarith only [mean, bad, mul_le_mul_of_nonneg_left bill lp])
  simp [accept] at reject

/-- The number of disjoint rows available within the global tuple limit. -/
def capacity (T r H : ℕ) := min T ((r + H - 1) / H)

theorem capacity_room (T r H : ℕ) : capacity T r H * H ≤ r + H - 1 :=
  (Nat.mul_le_mul_right _ (min_le_right _ _)).trans (Nat.div_mul_le_self _ _)

theorem le_capacity {m : ℕ} (hT : m ≤ T) (pos : 0 < H) (ratio : m * H ≤ r) :
    m ≤ capacity T r H :=
  le_min hT ((Nat.le_div_iff_mul_le pos).mpr (by omega))

/-- With a common lower bound on the ratio, the same vanishing cap `1/m`
works even when each chart uses its own maximal number of rows. -/
theorem uniform_cap {m : ℕ} (hm : 2 ≤ m) (hT : m ≤ T) (ratio : m * H ≤ r)
    (chart : Chart owner univ orig) (hr : 2 ≤ r) (hH : 3 ≤ H)
    (size : Fintype.card I = 2 * r + H - 2)
    (high : ∀ z, r + (H - 2) < ones z → f (orig z) = true)
    (forced : ∀ z, ones z < r → Mandatory rows (orig z)) :
    ∃ (x : Word I) (v : Fin (capacity T r H) → R), ones x = r + H - 1 ∧ f (orig x) = true ∧
      (∀ j, vote rows v (orig x) j ≤ 1 / m) ∧
      (∑ j, vote rows v (orig x) j) ≤ (H : ℝ) * (bits owner univ).card / Fintype.card I := by
  have mt := le_capacity hT (by omega) ratio
  obtain ⟨x, v, hx, accept, cap, bill⟩ := mandatory_cap rows chart hr hH size (hm.trans mt)
    (capacity_room T r H) high forced
  exact ⟨x, v, hx, accept, fun j => (cap j).trans
    (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast mt)), bill⟩

theorem capacity_tendsto {T r H : ℕ → ℕ} (limit : Tendsto T atTop atTop)
    (ratio : Tendsto (fun n => r n / H n) atTop atTop) :
    Tendsto (fun n => capacity (T n) (r n) (H n)) atTop atTop := by
  refine tendsto_atTop.mpr fun m => ?_
  filter_upwards [limit.eventually_ge_atTop m, ratio.eventually_ge_atTop m] with n hn hr
  refine le_min hn (hr.trans ?_)
  by_cases hz : H n = 0
  · simp [hz]
  · exact Nat.div_le_div_right (by omega)

theorem cap_tendsto {T r H : ℕ → ℕ} (limit : Tendsto T atTop atTop)
    (ratio : Tendsto (fun n => r n / H n) atTop atTop) :
    Tendsto (fun n => 1 / (capacity (T n) (r n) (H n) : ℝ)) atTop (𝓝[>] 0) := by
  simp only [one_div]
  exact tendsto_inv_atTop_nhdsGT_zero.comp
    (tendsto_natCast_atTop_atTop.comp (capacity_tendsto limit ratio))

/-- Exact price before rounding, in bits. -/
def tilt (p : ℝ) : ℝ := (-Real.log ((2:ℝ) ^ (1-p) - 1) / Real.log 2) / p

lemma tilt_nonneg {p : ℝ} (hp : 0 < p) (small : p < 1) : 0 ≤ tilt p := by
  have lower := Real.one_lt_rpow (by norm_num : (1:ℝ) < 2) (sub_pos.mpr small)
  have upper := Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1:ℝ) < 2)
    (show 1 - p < 1 by linarith)
  rw [Real.rpow_one] at upper
  exact div_nonneg (div_nonneg (neg_nonneg.mpr (Real.log_nonpos (by linarith) (by linarith)))
    (Real.log_nonneg (by norm_num))) hp.le

/-- At small caps the slope of the numerator at zero gives two, without
assuming an asymptotic estimate on the price supplied to the cover. -/
theorem tilt_tendsto : Tendsto tilt (𝓝[>] 0) (𝓝 2) := by
  let F := fun p : ℝ => -Real.log ((2:ℝ) ^ (1-p) - 1) / Real.log 2
  have pow := ((hasDerivAt_id' (0:ℝ)).const_sub 1).const_rpow (by norm_num : (0:ℝ) < 2)
  have log := ((pow.sub_const 1).log (by norm_num)).neg.div_const (Real.log 2)
  have deriv : HasDerivAt F 2 0 := by
    convert log using 1
    norm_num
  have eq : tilt = slope F 0 := by
    funext p
    rw [slope_def_field, show F 0 = 0 by norm_num [F], sub_zero, sub_zero]
    rfl
  rw [eq]
  exact deriv.tendsto_slope.mono_left (nhdsGT_le_nhdsNE 0)

theorem price_tendsto {T r H : ℕ → ℕ} (limit : Tendsto T atTop atTop)
    (ratio : Tendsto (fun n => r n / H n) atTop atTop) :
    Tendsto (fun n => tilt (1 / (capacity (T n) (r n) (H n) : ℝ))) atTop (𝓝 2) :=
  tilt_tendsto.comp (cap_tendsto limit ratio)

/-- A chart with physical footprint `B`. The logical index type can change
between charts, as can both the embedding and all low-corner witnesses. -/
def ForcedBand (f : Word J → Bool) (r H d : ℕ) (B : Finset J) : Prop :=
  2 ≤ r ∧ 3 ≤ H ∧ H ≤ r + 1 ∧ d = 2 * r + H - 2 ∧
  ∃ (I : Type) (_ : DecidableEq I) (_ : Fintype I) (owner : J → Option I)
    (orig : Word I → Word J), Fintype.card I = d ∧ bits owner univ = B ∧
    Chart owner univ orig ∧ (∀ z, r + (H - 2) < ones z → f (orig z) = true) ∧
    (∀ z, ones z < r → Mandatory rows (orig z))

/-- A single test, simultaneous over all disjoint families with `r/H ≥ m`. -/
def Budget (f : Word J → Bool) (m : ℕ) (w C : ℝ) : Prop :=
  ∀ {K : Type} [Fintype K] (r H d : K → ℕ) (B : K → Finset J),
    (∀ k, ForcedBand rows f (r k) (H k) (d k) (B k)) →
    (∀ k, m * H k ≤ r k) → Pairwise (fun k k' => Disjoint (B k) (B k')) →
    (∑ k, (d k : ℝ) / H k) ≤ C * Fintype.card J / w

variable {m : ℕ} {h w C ε η δ : ℝ}

private lemma budget_of_price (wp : 0 < w) (cp : 0 ≤ C)
    (single : ∀ r H d B, ForcedBand rows f r H d B → m * H ≤ r →
      w < C * ((H : ℝ) * B.card / d)) : Budget rows f m w C := by
  classical
  intro K _ r H d B bands ratio disj
  have room : (∑ k, (B k).card) ≤ Fintype.card J := by
    rw [← card_biUnion (s := univ) (t := B) (fun _ _ _ _ ne => disj ne)]
    exact card_le_univ _
  have point (k) : (d k : ℝ) / H k ≤ C * (B k).card / w := by
    obtain ⟨hr, hH, _, hd, _⟩ := bands k
    have hp : 0 < (H k : ℝ) := by exact_mod_cast (by omega : 0 < H k)
    have dp : 0 < (d k : ℝ) := by exact_mod_cast (by omega : 0 < d k)
    have price := single _ _ _ _ (bands k) (ratio k)
    rw [← mul_div_assoc, lt_div_iff₀ dp] at price
    rw [div_le_div_iff₀ hp wp]
    linarith only [price]
  apply (sum_le_sum (s := univ) fun k _ => point k).trans
  rw [← sum_div, ← mul_sum]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (by exact_mod_cast room) cp) wp.le

/-- No ratio restriction: use the four-slice construction even on charts
which would also admit disjoint deletions. -/
theorem cyclic_family {price : ℝ} (wp : 0 < w) (slack : ε < 1) (lp : 0 ≤ price)
    (heavy : ∀ a, h + w ≤ ((univ.filter fun j => rows a j ≠ none).card : ℝ))
    (cover : CoversVote rows f 4 (3/4) price (h + ε*w)) :
    Budget rows f 0 w (price / (1-ε)) := by
  refine budget_of_price rows wp (div_nonneg lp (sub_nonneg.mpr slack.le)) ?_
  rintro r H d B ⟨hr, hH, fit, size, I, dec, fin, owner, orig, rfl, rfl, chart, high, forced⟩ _
  rw [div_mul_eq_mul_div, lt_div_iff₀ (sub_pos.mpr slack), mul_comm w]
  exact CyclicPricing.mandatory_price rows chart hr hH fit size high forced heavy lp cover

/-- Only the `j = 1` entries of the vote table are needed. `η` is the
permitted upward rounding error, not a price supplied by a chart. -/
def Menu (f : Word J → Bool) (T : ℕ) (η threshold : ℝ) : Prop :=
  ∀ t : ℕ, 2 ≤ t → t ≤ T → ∃ price, tilt (1 / t) ≤ price ∧ price ≤ tilt (1 / t) + η ∧
    CoversVote rows f t (1 / t) price threshold

/-- The threshold is independent of all dimensions and dictionary sizes.
Both the price error and the loss in the vote threshold are included. -/
theorem sharp_cutoff (hd : 0 < δ) :
    ∃ M : ℕ, 2 ≤ M ∧ ∀ t : ℕ, M ≤ t → ∀ ε η : ℝ, ε ≤ 1 / M → η ≤ 1 / M →
      tilt (1 / t) + η ≤ (2 + δ) * (1 - ε) := by
  have small : Tendsto (fun t : ℕ => 1 / (t : ℝ)) atTop (𝓝[>] 0) := by
    simp only [one_div]
    exact tendsto_inv_atTop_nhdsGT_zero.comp tendsto_natCast_atTop_atTop
  obtain ⟨m, hm⟩ := eventually_atTop.1 ((tilt_tendsto.comp small).eventually_lt_const
    (show 2 < 2 + δ/2 by linarith))
  have vanishes : Tendsto (fun t : ℕ => (3+δ) * (1 / (t : ℝ))) atTop (𝓝 0) := by
    simpa using (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (3+δ)
  obtain ⟨M, hM, two, large⟩ := ((vanishes.eventually_lt_const (half_pos hd)).and
    ((eventually_ge_atTop 2).and (eventually_ge_atTop m))).exists
  refine ⟨M, two, ?_⟩
  intro t ht ε η he ha
  have upper : tilt (1 / t) < 2 + δ/2 := hm t (large.trans ht)
  linarith only [upper, hM, ha, mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ 2+δ)]

/-- Uniform sharp price. Given any positive excess over two, the same
cutoff works before choosing the predicate, the alphabet or the family. -/
theorem sharp_family (hd : 0 < δ) :
    ∃ M : ℕ, 2 ≤ M ∧ ∀ {J R : Type} [Fintype J] (rows : R → J → Option Bool)
      (f : Word J → Bool) (T : ℕ) (h w ε η : ℝ), M ≤ T → 0 < w → ε ≤ 1 / M → η ≤ 1 / M →
      (∀ a, h + w ≤ ((univ.filter fun j => rows a j ≠ none).card : ℝ)) →
      Menu rows f T η (h + ε*w) → Budget rows f M w (2 + δ) := by
  obtain ⟨M, two, bound⟩ := sharp_cutoff hd
  refine ⟨M, two, ?_⟩
  intro J R _ rows f T h w ε η hT wp he ha heavy menu
  refine budget_of_price rows wp (by positivity) ?_
  rintro r H d B ⟨hr, hH, _, size, I, dec, fin, owner, orig, rfl, rfl, chart, high, forced⟩ ratio
  let t := capacity T r H
  have mt : M ≤ t := le_capacity hT (by omega) ratio
  have ht := two.trans mt
  obtain ⟨price, low, up, cover⟩ := menu t ht (min_le_left _ _)
  have tp : 1 < (t : ℝ) := by exact_mod_cast (by omega : 1 < t)
  have lp := (tilt_nonneg (by positivity) ((div_lt_one (by positivity : 0 < (t:ℝ))).mpr tp)).trans low
  have strict := mandatory_price rows chart hr hH size ht (capacity_room T r H) high forced
    heavy lp cover
  have eps : ε < 1 := he.trans_lt ((div_lt_one (by positivity : 0 < (M:ℝ))).mpr
    (by exact_mod_cast (by omega : 1 < M)))
  apply lt_of_mul_lt_mul_left _ (sub_nonneg.mpr eps.le)
  refine strict.trans_le ((mul_le_mul_of_nonneg_right (up.trans (bound t mt ε η he ha))
    (by positivity)).trans_eq ?_)
  ring

/-- At `H = 3`, normalized coefficient `2 + δ/3` gives the dimension
coefficient `6 + δ`. The hypothesis on the radii is just `r ≥ 3*m`. -/
theorem Budget.six (budget : Budget rows f m w (2 + δ/3)) {K : Type} [Fintype K]
    (r d : K → ℕ) (B : K → Finset J)
    (bands : ∀ k, ForcedBand rows f (r k) 3 (d k) (B k)) (large : ∀ k, m * 3 ≤ r k)
    (disj : Pairwise (fun k k' => Disjoint (B k) (B k'))) :
    (∑ k, (d k : ℝ)) ≤ (6 + δ) * Fintype.card J / w := by
  have bound := budget r (fun _ => 3) d B bands large disj
  rw [← sum_div] at bound
  norm_num only [Nat.cast_ofNat] at bound
  exact ((div_le_iff₀ (by norm_num : (0:ℝ) < 3)).mp bound).trans_eq (by ring)

end

#print axioms disjoint_light_deletions
#print axioms uniform_cap
#print axioms mandatory_price
#print axioms cap_tendsto
#print axioms price_tendsto
#print axioms cyclic_family
#check sharp_family
#print axioms sharp_family
#check Budget.six
#print axioms Budget.six

end GeodesicConsensus.DisjointPricing
