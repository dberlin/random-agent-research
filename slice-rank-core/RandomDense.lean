module

public import RandomDenseExposure

@[expose] public section
noncomputable section
namespace SliceCore.LevelMatch
open Finset Classical Filter Topology

variable {r n K : ℕ} {δ : ℝ}

/-- A single labelled matching that the selection meets except possibly once. -/
def onePass (S : Fin r → Box n) : Finset (Matching r n) :=
  univ.filter fun p => #(misses p S) ≤ 1

/-- Some selection with at least `δ n` omissions on every axis meets every
matching except possibly once per matching. -/
def denseFailures (r n K : ℕ) (δ : ℝ) : Finset (Fin K → Matching r n) :=
  univ.filter fun p => ∃ S : Fin r → Box n,
    (∀ i, δ * n ≤ ((n - #(S i) : ℕ) : ℝ)) ∧ ∀ k, #(misses (p k) S) ≤ 1

/-- At least one of the tuple-indexed draws lies in `bad`. -/
def tupleFailures (ι : Type) [Fintype ι] {α : Type} [Fintype α] (bad : Finset α) :
    Finset (ι → α) := univ.filter fun p => ∃ i, p i ∈ bad

/-- Two disjoint blocks of `⌊d n⌋` labels suffice: at most one miss forces
one whole block to have no misses. This avoids any independence assumption
between successive exposures in the same matching. -/
theorem dense_onePass_bound {d : ℝ} (hd : 0 < d) (hd' : 2*d ≤ 1)
    (S : Fin r → Box n) (hS : ∀ i, 2*d*n ≤ ((n - #(S i) : ℕ) : ℝ)) :
    (#(onePass S) : ℝ) / Fintype.card (Matching r n) ≤
      2 * Real.exp (d^r) * Real.exp (-(d^r)*d)^n := by
  let t := ⌊d*n⌋₊
  have ht : (t : ℝ) ≤ d*n := Nat.floor_le (by positivity)
  have ht' : 2*t ≤ n := by
    have : (2 : ℝ)*t ≤ n := by
      linarith [mul_le_mul_of_nonneg_right hd' (Nat.cast_nonneg (α := ℝ) n)]
    exact_mod_cast this
  obtain ⟨A,_,ha⟩ := exists_subset_card_eq (s := (univ : Box n)) (n := t) (by
    simp only [card_univ,Fintype.card_fin]; omega)
  obtain ⟨B,hB,hb⟩ := exists_subset_card_eq (s := (univ \ A)) (n := t) (by
    rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin,ha]; omega)
  have sub : onePass S ⊆ noMiss S A ∪ noMiss S B := by
    intro p hp
    by_cases h : ∀ a ∈ A, a ∉ misses p S
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,h⟩)
    push Not at h
    obtain ⟨a,ha',hm⟩ := h
    refine mem_union_right _ (mem_filter.mpr ⟨mem_univ _,fun b hb' hm' => ?_⟩)
    have he := card_le_one.mp (mem_filter.mp hp).2 a hm b hm'
    exact (mem_sdiff.mp (hB hb')).2 (he ▸ ha')
  have hcard : (#(onePass S) : ℝ) ≤ (#(noMiss S A) : ℝ) + #(noMiss S B) := by
    exact_mod_cast (card_le_card sub).trans (card_union_le _ _)
  have hblock (X : Box n) (hx : #X = t) :
      (#(noMiss S X) : ℝ) ≤ Real.exp (-(d^r))^t * Fintype.card (Matching r n) := by
    simpa only [hx] using dense_no_miss hd S hS X (by rwa [hx])
  have he : Real.exp (-(d^r))^t ≤ Real.exp (d^r) * Real.exp (-(d^r)*d)^n := by
    rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add,Real.exp_le_exp]
    have ht₁ : d*n < (t : ℝ) + 1 := Nat.lt_floor_add_one _
    linarith [mul_le_mul_of_nonneg_left ht₁.le (pow_pos hd r).le]
  apply (div_le_iff₀ (by positivity : (0 : ℝ) < Fintype.card (Matching r n))).mpr
  calc
    _ ≤ _ := hcard.trans (add_le_add (hblock A ha) (hblock B hb))
    _ = 2 * Real.exp (-(d^r))^t * Fintype.card (Matching r n) := by ring
    _ ≤ _ := by
      rw [mul_assoc 2 (Real.exp (d^r))]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he (by norm_num))
        (Nat.cast_nonneg _)

/-- Finite union bound for uniform counting probabilities. -/
private lemma uniform_union {ι α : Type} [Fintype α] [Nonempty α] [DecidableEq α]
    (s : Finset ι) (f : ι → Finset α) (U : Finset α) (hU : U ⊆ s.biUnion f)
    {b : ℝ} (h : ∀ i ∈ s, (#(f i) : ℝ) / Fintype.card α ≤ b) :
    (#U : ℝ) / Fintype.card α ≤ #s * b := by
  have hpos : (0 : ℝ) < Fintype.card α := by positivity
  apply (div_le_iff₀ hpos).mpr
  calc
    _ ≤ ∑ i ∈ s, (#(f i) : ℝ) := by exact_mod_cast (card_le_card hU).trans card_biUnion_le
    _ ≤ ∑ _i ∈ s, b * Fintype.card α :=
      sum_le_sum fun i hi => (div_le_iff₀ hpos).mp (h i hi)
    _ = _ := by rw [sum_const,nsmul_eq_mul,mul_assoc]

/-- Exponential decay for a single matching, uniformly in the selection. -/
theorem dense_onePass_exponential (r : ℕ) (hδ : 0 < δ) :
    ∃ C ρ : ℝ, 0 < C ∧ 0 < ρ ∧ ρ < 1 ∧ ∀ (n : ℕ) (S : Fin r → Box n),
      (∀ i, δ*n ≤ ((n - #(S i) : ℕ) : ℝ)) →
      (#(onePass S) : ℝ) / Fintype.card (Matching r n) ≤ C * ρ^n := by
  let d := min δ 1 / 2
  have hd : 0 < d := by unfold d; positivity
  have hd' : 2*d ≤ 1 := by unfold d; linarith [min_le_right δ 1]
  have hdδ : 2*d ≤ δ := by unfold d; linarith [min_le_left δ 1]
  let C := 2 * Real.exp (d^r)
  let ρ := Real.exp (-(d^r)*d)
  have hC : 0 < C := by unfold C; positivity
  have hρ : 0 < ρ := Real.exp_pos _
  refine ⟨C,ρ,hC,hρ,Real.exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos
    (neg_neg_of_pos (pow_pos hd r)) hd),fun n S hS => ?_⟩
  exact dense_onePass_bound hd hd' S fun i =>
    (mul_le_mul_of_nonneg_right hdδ (Nat.cast_nonneg n)).trans (hS i)

/-- Independence raises the one-matching bound to the `K`th power; it
suffices to count the `2^(rn)` selections on the one tuple in question. -/
theorem denseFailures_bound (r : ℕ) (hδ : 0 < δ) :
    ∃ C ρ : ℝ, 0 < C ∧ 0 < ρ ∧ ρ < 1 ∧ ∀ n K : ℕ,
      (#(denseFailures r n K δ) : ℝ) / Fintype.card (Fin K → Matching r n) ≤
        C^K * (2^r * ρ^K)^n := by
  obtain ⟨C,ρ,hC,hρ,hρ',h⟩ := dense_onePass_exponential r hδ
  refine ⟨C,ρ,hC,hρ,hρ',fun n K => ?_⟩
  let s := univ.filter fun S : Fin r → Box n => ∀ i, δ*n ≤ ((n - #(S i) : ℕ) : ℝ)
  let f (S : Fin r → Box n) := Fintype.piFinset fun _k : Fin K => onePass S
  have sub : denseFailures r n K δ ⊆ s.biUnion f := by
    intro p hp
    obtain ⟨S,hS,hp'⟩ := (mem_filter.mp hp).2
    exact mem_biUnion.mpr ⟨S,mem_filter.mpr ⟨mem_univ _,hS⟩,
      Fintype.mem_piFinset.mpr (fun k => mem_filter.mpr ⟨mem_univ _,hp' k⟩)⟩
  have fixed (S) (hs : S ∈ s) : (#(f S) : ℝ) / Fintype.card (Fin K → Matching r n) ≤
      (C * ρ^n)^K := by
    unfold f
    rw [Fintype.card_piFinset_const,Fintype.card_pi_const,Nat.cast_pow,Nat.cast_pow,← div_pow]
    exact pow_le_pow_left₀ (by positivity) (h n S (mem_filter.mp hs).2) K
  have hs : (#s : ℝ) ≤ ((2 : ℝ)^n)^r := by
    have h := card_le_univ s
    rw [Fintype.card_pi_const,Fintype.card_finset,Fintype.card_fin] at h
    exact_mod_cast h
  apply (uniform_union s f _ sub fixed).trans
  apply (mul_le_mul_of_nonneg_right hs (by positivity : 0 ≤ (C * ρ^n)^K)).trans
  rw [mul_pow,mul_pow ((2 : ℝ)^r) (ρ^K),← pow_mul,← pow_mul,← pow_mul,← pow_mul,
    mul_comm n r,mul_comm n K]
  exact (mul_left_comm _ _ _).le

/-- For every sufficiently large *constant* number of matchings, the
probability of any dense counterexample tends to zero. -/
theorem denseFailures_tendsto (r : ℕ) (hδ : 0 < δ) :
    ∀ᶠ K : ℕ in atTop, Tendsto (fun n : ℕ =>
      (#(denseFailures r n K δ) : ℝ) / Fintype.card (Fin K → Matching r n)) atTop (𝓝 0) := by
  obtain ⟨C,ρ,hC,hρ,hρ',h⟩ := denseFailures_bound r hδ
  have hpow := (tendsto_pow_atTop_nhds_zero_of_lt_one hρ.le hρ').const_mul ((2 : ℝ)^r)
  rw [mul_zero] at hpow
  filter_upwards [hpow.eventually (gt_mem_nhds zero_lt_one)] with K hK
  have hlim := (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity :
    0 ≤ (2 : ℝ)^r * ρ^K) hK).const_mul (C^K)
  rw [mul_zero] at hlim
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
    (fun _ => by positivity) (fun n => h n K)

/-- Union over any fixed finite set of tuples, each with its own
independent uniform draw. The sample space may vary with `n`. -/
theorem tupleFailures_tendsto (ι : Type) [Fintype ι] {α : ℕ → Type}
    [∀ n, Fintype (α n)] [∀ n, Nonempty (α n)] (bad : ∀ n, Finset (α n))
    (h : Tendsto (fun n => (#(bad n) : ℝ) / Fintype.card (α n)) atTop (𝓝 0)) :
    Tendsto (fun n => (#(tupleFailures ι (bad n)) : ℝ) / Fintype.card (ι → α n))
      atTop (𝓝 0) := by
  have hlim := h.const_mul (Fintype.card ι : ℝ)
  rw [mul_zero] at hlim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
    (fun _ => by positivity) (fun n => ?_)
  let f (i : ι) := univ.filter fun p : ι → α n => p i ∈ bad n
  have sub : tupleFailures ι (bad n) ⊆ univ.biUnion f := by
    intro p hp
    obtain ⟨i,hi⟩ := (mem_filter.mp hp).2
    exact mem_biUnion.mpr ⟨i,mem_univ _,mem_filter.mpr ⟨mem_univ _,hi⟩⟩
  rw [← card_univ (α := ι)]
  refine uniform_union univ f _ sub (fun i _ => ?_)
  have count : #(f i ×ˢ (univ : Finset (α n))) ≤
      #(bad n ×ˢ (univ : Finset (ι → α n))) := by
    apply card_le_card_of_injOn (fun z => (z.1 i,Function.update z.1 i z.2))
    · intro z hz
      exact mem_product.mpr ⟨(mem_filter.mp (mem_product.mp hz).1).2,mem_univ _⟩
    · rintro ⟨p,x⟩ _ ⟨q,y⟩ _ he
      change (p i,Function.update p i x) = (q i,Function.update q i y) at he
      obtain ⟨hi,hu⟩ := Prod.mk.inj he
      have ex : x = y := by simpa using congrFun hu i
      have ep : p = q := by
        funext j
        by_cases hj : j = i
        · exact hj.symm ▸ hi
        · simpa [hj] using congrFun hu j
      rw [ex,ep]
  simp only [card_product,card_univ] at count
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  exact_mod_cast count

/-- In particular each positive group tuple may draw an independent list.
Every global selection restricts to one of the local selections tested. -/
theorem denseTupleFailures_tendsto (ι : Type) [Fintype ι] (r : ℕ) (hδ : 0 < δ) :
    ∀ᶠ K : ℕ in atTop, Tendsto (fun n : ℕ =>
      (#(tupleFailures ι (denseFailures r n K δ)) : ℝ) /
        Fintype.card (ι → Fin K → Matching r n)) atTop (𝓝 0) := by
  filter_upwards [denseFailures_tendsto r hδ] with K hK
  exact tupleFailures_tendsto ι (α := fun n => Fin K → Matching r n)
    (fun n => denseFailures r n K δ) hK
#check dense_onePass_bound
#print axioms dense_onePass_bound
#check dense_onePass_exponential
#print axioms dense_onePass_exponential
#check denseFailures_bound
#print axioms denseFailures_bound
#check denseFailures_tendsto
#print axioms denseFailures_tendsto
#check tupleFailures_tendsto
#print axioms tupleFailures_tendsto
#check denseTupleFailures_tendsto
#print axioms denseTupleFailures_tendsto
end SliceCore.LevelMatch
