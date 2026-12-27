module

public import Basic
public import SimDefs
public import RevealTheory
public import SimMoments

@[expose] public section

/-! # Theorem 2 (batch profile)

The sequentialisation of a batch algorithm as a reveal system, the simultaneous simulation
of several truncated copies, its global score, and the resulting bound
`𝓛 ≤ C · D(μ ∥ P)`. -/

namespace AdaptiveSearch

open Finset

/-! ## Batch algorithms as reveal systems -/

namespace BatchAlg

variable {ι A O : Type*} [DecidableEq ι] {d : ℕ}

/-- Batch of the first request of `j` on input `x`; `d` if `j` is never requested. -/
def batchOf (T : BatchAlg ι A O d) (j : ι) (x : ι → A) : ℕ :=
  Nat.find (p := fun r => d ≤ r ∨ j ∈ T.query r x) ⟨d, Or.inl le_rfl⟩

theorem le_batchOf_iff (T : BatchAlg ι A O d) (j : ι) (x : ι → A) (k : ℕ) :
    k ≤ T.batchOf j x ↔ ∀ m < k, m < d ∧ j ∉ T.query m x := by
  unfold batchOf
  rw [Nat.le_find_iff]
  exact forall₂_congr fun m _ => by rw [not_or, not_le]

theorem batchOf_le (T : BatchAlg ι A O d) (j : ι) (x : ι → A) : T.batchOf j x ≤ d :=
  Nat.find_min' _ (Or.inl le_rfl)

theorem batchOf_le_of_mem (T : BatchAlg ι A O d) {j : ι} {x : ι → A} {r : ℕ}
    (h : j ∈ T.query r x) : T.batchOf j x ≤ r :=
  Nat.find_min' _ (Or.inr h)

theorem mem_query_batchOf (T : BatchAlg ι A O d) {j : ι} {x : ι → A} (h : T.batchOf j x < d) :
    j ∈ T.query (T.batchOf j x) x := by
  have h1 := Nat.find_spec (p := fun r => d ≤ r ∨ j ∈ T.query r x) ⟨d, Or.inl le_rfl⟩
  rcases h1 with h1 | h1
  · exact absurd h (not_lt.mpr h1)
  · exact h1

theorem mem_askedBefore_iff (T : BatchAlg ι A O d) (j : ι) (x : ι → A) (r : ℕ) :
    j ∈ T.askedBefore r x ↔ ∃ m < r, j ∈ T.query m x := by
  simp [askedBefore]

theorem mem_asked_iff (T : BatchAlg ι A O d) (j : ι) (x : ι → A) :
    j ∈ T.asked x ↔ T.batchOf j x < d := by
  rw [← not_le, le_batchOf_iff, asked, mem_askedBefore_iff]
  constructor
  · rintro ⟨m, hm, hj⟩ h
    exact (h m hm).2 hj
  · intro h
    by_contra hcon
    exact h fun m hm => ⟨hm, fun hj => hcon ⟨m, hm, hj⟩⟩

theorem mem_firstAt_iff (T : BatchAlg ι A O d) (j : ι) (x : ι → A) {r : ℕ} (hr : r < d) :
    j ∈ T.firstAt r x ↔ T.batchOf j x = r := by
  rw [firstAt, mem_sdiff, mem_askedBefore_iff]
  constructor
  · rintro ⟨h1, h2⟩
    refine le_antisymm (T.batchOf_le_of_mem h1) ((T.le_batchOf_iff j x r).mpr fun m hm => ?_)
    exact ⟨hm.trans hr, fun hj => h2 ⟨m, hm, hj⟩⟩
  · intro h
    have h1 := T.mem_query_batchOf (j := j) (x := x) (by rw [h]; exact hr)
    rw [h] at h1
    refine ⟨h1, ?_⟩
    rintro ⟨m, hm, hj⟩
    have := T.batchOf_le_of_mem hj
    omega

/-- If `y` agrees with `x` on everything requested before batch `r`, the requests agree
through batch `r`. -/
theorem query_eq_of_agree (T : BatchAlg ι A O d) {x y : ι → A} {r : ℕ}
    (h : ∀ i, T.batchOf i x < r → y i = x i) : ∀ r' ≤ r, T.query r' y = T.query r' x := by
  intro r' hr'
  refine T.query_consistent r' x y fun m hm i hi => h i ?_
  have := T.batchOf_le_of_mem hi
  omega

theorem batchOf_min_eq (T : BatchAlg ι A O d) {x y : ι → A} {r : ℕ}
    (h : ∀ i, T.batchOf i x < r → y i = x i) (i : ι) :
    min (T.batchOf i y) (r + 1) = min (T.batchOf i x) (r + 1) := by
  have hq := T.query_eq_of_agree h
  have key : ∀ k ≤ r + 1, (k ≤ T.batchOf i y ↔ k ≤ T.batchOf i x) := by
    intro k hk
    rw [le_batchOf_iff, le_batchOf_iff]
    exact forall₂_congr fun m hm => by rw [hq m (by omega)]
  have h1 := (key (min (T.batchOf i y) (r + 1)) (min_le_right _ _)).mp (min_le_left _ _)
  have h2 := (key (min (T.batchOf i x) (r + 1)) (min_le_right _ _)).mpr (min_le_left _ _)
  omega

variable [Fintype ι] [LinearOrder ι]

/-- The sequentialisation of a batch algorithm: batches in order, and inside a batch the
first requests in increasing index order. -/
def toReveal (T : BatchAlg ι A O d) : Reveal ι A where
  S := T.asked
  pre j x := univ.filter fun i =>
    T.batchOf i x < T.batchOf j x ∨ (T.batchOf i x = T.batchOf j x ∧ i < j)
  pre_subset := by
    intro j x hj i hi
    rw [mem_asked_iff] at hj ⊢
    rw [mem_filter] at hi
    omega
  not_mem_pre := by
    intro j x hj
    rw [mem_filter] at hj
    rcases hj.2 with h | h
    · exact lt_irrefl _ h
    · exact lt_irrefl _ h.2
  total := by
    intro j j' x _ _ hne
    simp only [mem_filter, mem_univ, true_and]
    rcases lt_trichotomy (T.batchOf j x) (T.batchOf j' x) with h | h | h
    · exact Or.inl (Or.inl h)
    · rcases lt_or_gt_of_ne hne with h' | h'
      · exact Or.inl (Or.inr ⟨h, h'⟩)
      · exact Or.inr (Or.inr ⟨h.symm, h'⟩)
    · exact Or.inr (Or.inl h)
  trans := by
    intro j j' x _ hj' i hi
    simp only [mem_filter, mem_univ, true_and] at hj' hi ⊢
    rcases hj' with h1 | ⟨h1, h1'⟩ <;> rcases hi with h2 | ⟨h2, h2'⟩
    · exact Or.inl (h2.trans h1)
    · exact Or.inl (h2 ▸ h1)
    · exact Or.inl (h1 ▸ h2)
    · exact Or.inr ⟨h2.trans h1, h2'.trans h1'⟩
  consistent := by
    intro j x y hj h
    rw [mem_asked_iff] at hj
    have hm := T.batchOf_min_eq (x := x) (y := y) (r := T.batchOf j x) fun i hi =>
      h i (by simp only [mem_filter, mem_univ, true_and]; exact Or.inl hi)
    have hjy : T.batchOf j y = T.batchOf j x := by
      have := hm j
      omega
    refine ⟨by rw [mem_asked_iff, hjy]; exact hj, ?_⟩
    ext i
    simp only [mem_filter, mem_univ, true_and, hjy]
    have := hm i
    constructor
    · rintro (h1 | ⟨h1, h1'⟩)
      · exact Or.inl (by omega)
      · exact Or.inr ⟨by omega, h1'⟩
    · rintro (h1 | ⟨h1, h1'⟩)
      · exact Or.inl (by omega)
      · exact Or.inr ⟨by omega, h1'⟩
  S_consistent := by
    intro x y h
    have hm := T.batchOf_min_eq (x := x) (y := y) (r := d) fun i hi =>
      h i ((T.mem_asked_iff i x).mpr hi)
    ext i
    rw [mem_asked_iff, mem_asked_iff]
    have := hm i
    have := T.batchOf_le i x
    have := T.batchOf_le i y
    omega

theorem toReveal_S (T : BatchAlg ι A O d) : T.toReveal.S = T.asked := rfl

theorem mem_toReveal_pre (T : BatchAlg ι A O d) (i j : ι) (x : ι → A) :
    i ∈ T.toReveal.pre j x ↔
      T.batchOf i x < T.batchOf j x ∨ (T.batchOf i x = T.batchOf j x ∧ i < j) := by
  simp [toReveal]

end BatchAlg

/-! ## The union of truncated copies -/

section Union

variable {ι A O : Type*} [DecidableEq ι] {d : ℕ} {α : Type*} [Fintype α]

/-- Run the algorithms `T a` side by side, copy `a` for its first `N a` batches only. -/
def unionAlg (T : α → BatchAlg ι A O d) (N : α → ℕ) : BatchAlg ι A Unit d where
  query r x := univ.biUnion fun a => if r < N a then (T a).query r x else ∅
  out _ := ()
  query_consistent := by
    intro r x y h
    refine Finset.biUnion_congr rfl fun a _ => ?_
    by_cases hr : r < N a
    · rw [ite_eq_left hr, ite_eq_left hr]
      refine (T a).query_consistent r x y fun r' hr' j hj => h r' hr' j ?_
      rw [mem_biUnion]
      exact ⟨a, mem_univ a, by rw [ite_eq_left (hr'.trans hr)]; exact hj⟩
    · rw [ite_eq_right hr, ite_eq_right hr]
  out_consistent := fun _ _ _ => rfl

theorem mem_unionAlg_query (T : α → BatchAlg ι A O d) (N : α → ℕ) (r : ℕ) (x : ι → A) (i : ι) :
    i ∈ (unionAlg T N).query r x ↔ ∃ a, r < N a ∧ i ∈ (T a).query r x := by
  simp only [unionAlg, mem_biUnion, mem_univ, true_and]
  refine exists_congr fun a => ?_
  by_cases hr : r < N a <;> simp [hr]

/-- A copy that is still running has not asked earlier than the union. -/
theorem min_unionAlg_batchOf_le (T : α → BatchAlg ι A O d) (N : α → ℕ) (x : ι → A) (i : ι)
    (a : α) : min ((unionAlg T N).batchOf i x) (N a) ≤ (T a).batchOf i x := by
  rw [BatchAlg.le_batchOf_iff]
  intro m hm
  have h := ((unionAlg T N).le_batchOf_iff i x _).mp (min_le_left _ (N a)) m hm
  refine ⟨h.1, fun hi => h.2 ?_⟩
  rw [mem_unionAlg_query]
  exact ⟨a, lt_of_lt_of_le hm (min_le_right _ _), hi⟩

theorem le_unionAlg_batchOf (T : α → BatchAlg ι A O d) (N : α → ℕ) (x : ι → A) (i : ι) {k : ℕ}
    (hk : k ≤ d) (h : ∀ a, min k (N a) ≤ (T a).batchOf i x) :
    k ≤ (unionAlg T N).batchOf i x := by
  rw [BatchAlg.le_batchOf_iff]
  intro m hm
  refine ⟨lt_of_lt_of_le hm hk, fun hi => ?_⟩
  rw [mem_unionAlg_query] at hi
  obtain ⟨a, ha, hi⟩ := hi
  have h1 := (T a).batchOf_le_of_mem hi
  have h2 := h a
  omega

theorem unionAlg_asked (T : α → BatchAlg ι A O d) (N : α → ℕ) (hN : ∀ a, N a ≤ d) (x : ι → A) :
    (unionAlg T N).asked x = univ.biUnion fun a => (T a).askedBefore (N a) x := by
  ext i
  simp only [BatchAlg.asked, BatchAlg.mem_askedBefore_iff, mem_unionAlg_query, mem_biUnion,
    mem_univ, true_and]
  constructor
  · rintro ⟨m, -, a, ha, hi⟩
    exact ⟨a, m, ha, hi⟩
  · rintro ⟨a, m, ha, hi⟩
    exact ⟨m, lt_of_lt_of_le ha (hN a), a, ha, hi⟩

end Union

/-! ## The global score, abstractly -/

section SimAbstract

variable {σ : Type*} {d : ℕ}

/-- The global score at a point: the sum of the `H_{j r}` over the target batches `r`. -/
noncomputable def simG (m : ℕ) (δ : ℕ → ℝ) (ell : σ → ℕ) (h : σ → ℝ)
    (ω : Fin m → σ × Fin (d + 1)) : ℝ :=
  ∑ r ∈ range d, simH m δ r ell h ω

theorem simU_ne_zero {m : ℕ} {δ : ℕ → ℝ} {r ℓ N : ℕ} (h : simU m δ r ℓ N ≠ 0) :
    r ≤ ℓ ∨ N ≤ ℓ := by
  by_contra hcon
  apply h
  unfold simU
  rw [ite_eq_right (by omega), ite_eq_right (by omega)]

theorem simY_ne_zero {m : ℕ} {δ : ℕ → ℝ} {r ℓ N : ℕ} {h : ℝ} (hne : simY m δ r ℓ N h ≠ 0) :
    ℓ = r ∧ r < N := by
  by_contra hcon
  apply hne
  unfold simY
  rw [ite_eq_right hcon]

theorem simH_ne_zero {m : ℕ} {δ : ℕ → ℝ} {r : ℕ} {ell : σ → ℕ} {h : σ → ℝ}
    {ω : Fin m → σ × Fin (d + 1)} (hne : simH m δ r ell h ω ≠ 0) :
    (∀ a, r ≤ ell (ω a).1 ∨ ((ω a).2 : ℕ) ≤ ell (ω a).1) ∧
      ∃ a, ell (ω a).1 = r ∧ r < ((ω a).2 : ℕ) := by
  unfold simH at hne
  have h1 : (∏ a, simU m δ r (ell (ω a).1) (ω a).2) ≠ 0 := fun h0 => hne (by rw [h0]; simp)
  have h2 : (∑ a, simY m δ r (ell (ω a).1) (ω a).2 (h (ω a).1)) ≠ 0 :=
    fun h0 => hne (by rw [h0]; simp)
  refine ⟨fun a => simU_ne_zero (Finset.prod_ne_zero_iff.mp h1 a (mem_univ a)), ?_⟩
  obtain ⟨a, -, ha⟩ := Finset.exists_ne_zero_of_sum_ne_zero h2
  exact ⟨a, simY_ne_zero ha⟩

theorem simH_ne_zero_unique {m : ℕ} {δ : ℕ → ℝ} {r r' : ℕ} {ell : σ → ℕ} {h : σ → ℝ}
    {ω : Fin m → σ × Fin (d + 1)} (h1 : simH m δ r ell h ω ≠ 0)
    (h2 : simH m δ r' ell h ω ≠ 0) : r = r' := by
  obtain ⟨hU, a, ha⟩ := simH_ne_zero h1
  obtain ⟨hU', a', ha'⟩ := simH_ne_zero h2
  have := hU a'
  have := hU' a
  omega

theorem sum_sq_of_unique {s : Finset ℕ} {f : ℕ → ℝ}
    (h : ∀ r ∈ s, ∀ r' ∈ s, f r ≠ 0 → f r' ≠ 0 → r = r') :
    (∑ r ∈ s, f r) ^ 2 = ∑ r ∈ s, f r ^ 2 := by
  by_cases h0 : ∃ r ∈ s, f r ≠ 0
  · obtain ⟨r0, hr0, hf⟩ := h0
    have hz : ∀ r' ∈ s, r' ≠ r0 → f r' = 0 := by
      intro r' hr' hne
      by_contra hc
      exact hne (h r' hr' r0 hr0 hc hf)
    rw [Finset.sum_eq_single_of_mem r0 hr0 hz,
      Finset.sum_eq_single_of_mem r0 hr0 fun r' hr' hne => by rw [hz r' hr' hne]; norm_num]
  · push Not at h0
    rw [Finset.sum_eq_zero h0, Finset.sum_eq_zero fun r hr => by rw [h0 r hr]; norm_num]
    norm_num

theorem simG_sq (m : ℕ) (δ : ℕ → ℝ) (ell : σ → ℕ) (h : σ → ℝ) (ω : Fin m → σ × Fin (d + 1)) :
    simG m δ ell h ω ^ 2 = ∑ r ∈ range d, simH m δ r ell h ω ^ 2 :=
  sum_sq_of_unique fun _ _ _ _ h1 h2 => simH_ne_zero_unique h1 h2

theorem simG_zero (m : ℕ) (δ : ℕ → ℝ) (ell : σ → ℕ) (ω : Fin m → σ × Fin (d + 1)) :
    simG m δ ell (fun _ => 0) ω = 0 := by
  unfold simG
  refine Finset.sum_eq_zero fun r _ => ?_
  by_contra hne
  obtain ⟨-, a, ha⟩ := simH_ne_zero hne
  unfold simH at hne
  apply hne
  have : ∀ a : Fin m, simY m δ r (ell (ω a).1) (ω a).2 0 = 0 := by
    intro a
    unfold simY
    split_ifs <;> simp
  simp [this]

theorem simU_congr (m : ℕ) (δ : ℕ → ℝ) {r ℓ ℓ' N : ℕ} (h1 : min r N ≤ ℓ) (h2 : min r N ≤ ℓ')
    (h3 : ℓ' = min r N ↔ ℓ = min r N) : simU m δ r ℓ' N = simU m δ r ℓ N := by
  unfold simU
  rcases le_or_gt r N with hN | hN
  · rw [ite_eq_left (Or.inl (by omega)), ite_eq_left (Or.inl (by omega))]
  · by_cases hℓ : ℓ = N
    · have : ℓ' = ℓ := by omega
      rw [this]
    · rw [ite_eq_left (Or.inr (by omega)), ite_eq_left (Or.inr (by omega))]

theorem simY_congr (m : ℕ) (δ : ℕ → ℝ) {r ℓ ℓ' N : ℕ} {h h' : ℝ}
    (h3 : r < N → (ℓ' = r ↔ ℓ = r)) (hh : ℓ = r → r < N → h' = h) :
    simY m δ r ℓ' N h' = simY m δ r ℓ N h := by
  unfold simY
  by_cases c : ℓ = r ∧ r < N
  · rw [ite_eq_left c, ite_eq_left ⟨(h3 c.2).mpr c.1, c.2⟩, hh c.1 c.2]
  · rw [ite_eq_right c, ite_eq_right fun c' => c ⟨(h3 c'.2).mp c'.1, c'.2⟩]

theorem continuousOn_simY {f : ℝ → ℝ} {s : Set ℝ} (hf : ContinuousOn f s) (m : ℕ) (δ : ℕ → ℝ)
    (r ℓ N : ℕ) : ContinuousOn (fun t => simY m δ r ℓ N (f t)) s := by
  unfold simY
  by_cases c : ℓ = r ∧ r < N
  · simp only [c, and_self, ite_true]
    exact hf.div_const _
  · simp only [c, ite_false]
    exact continuousOn_const

theorem continuousOn_simG {f : σ → ℝ → ℝ} {s : Set ℝ} (hf : ∀ i, ContinuousOn (f i) s) (m : ℕ)
    (δ : ℕ → ℝ) (ell : σ → ℕ) (ω : Fin m → σ × Fin (d + 1)) :
    ContinuousOn (fun t => simG m δ ell (fun i => f i t) ω) s := by
  unfold simG simH
  exact continuousOn_finsetSum _ fun r _ => continuousOn_const.mul
    (continuousOn_finsetSum _ fun a _ => continuousOn_simY (hf _) m δ r _ _)

end SimAbstract

/-! ## The simultaneous simulation -/

section Simulation

variable {σ ι A O : Type*} [Fintype σ] [Fintype ι] [DecidableEq ι] [LinearOrder ι] {d : ℕ}

/-- The simultaneous simulation as a deterministic batch algorithm: copy `a` runs the tree of
its seed for `(ω a).2` batches. -/
def simAlg (𝒜 : RandAlg σ ι A O d) {m : ℕ} (ω : Fin m → σ × Fin (d + 1)) :
    BatchAlg ι A Unit d :=
  unionAlg (fun a => 𝒜.tree (ω a).1) fun a => ((ω a).2 : ℕ)

/-- The global simulation as a reveal system. -/
def simReveal (𝒜 : RandAlg σ ι A O d) {m : ℕ} (ω : Fin m → σ × Fin (d + 1)) : Reveal ι A :=
  (simAlg 𝒜 ω).toReveal

theorem simReveal_S (𝒜 : RandAlg σ ι A O d) {m : ℕ} (ω : Fin m → σ × Fin (d + 1))
    (x : ι → A) :
    (simReveal 𝒜 ω).S x = Finset.univ.biUnion fun a => (𝒜.tree (ω a).1).askedBefore (ω a).2 x :=
  unionAlg_asked _ _ (fun a => Nat.lt_succ_iff.mp (ω a).2.2) x

omit [Fintype ι] [LinearOrder ι] in
/-- `H_{j r}` vanishes unless `j` is first revealed globally in batch `r`. -/
theorem simAlg_batchOf_of_simH_ne_zero (𝒜 : RandAlg σ ι A O d) {m : ℕ} {δ : ℕ → ℝ}
    {ω : Fin m → σ × Fin (d + 1)} {j : ι} {x : ι → A} {r : ℕ} (hr : r < d) {h : σ → ℝ}
    (hne : simH m δ r (fun s => (𝒜.tree s).batchOf j x) h ω ≠ 0) :
    (simAlg 𝒜 ω).batchOf j x = r := by
  obtain ⟨hU, a, ha⟩ := simH_ne_zero hne
  have h1 := le_unionAlg_batchOf (fun a => 𝒜.tree (ω a).1) (fun a => ((ω a).2 : ℕ)) x j
    (k := r) hr.le fun a => by
      have := hU a
      omega
  have h2 := min_unionAlg_batchOf_le (fun a => 𝒜.tree (ω a).1) (fun a => ((ω a).2 : ℕ)) x j a
  unfold simAlg
  omega

omit [Fintype σ] [Fintype ι] [LinearOrder ι] in
/-- What one copy knows about `j` just before the global reveal of `j` in batch `r`. -/
theorem copy_agree {α : Type*} [Fintype α] (T : α → BatchAlg ι A O d) (N : α → ℕ)
    {x x' : ι → A} {j : ι} {r : ℕ} (hgb : (unionAlg T N).batchOf j x = r)
    (hagree : ∀ i, (unionAlg T N).batchOf i x < r → x' i = x i) (a : α) :
    min r (N a) ≤ (T a).batchOf j x ∧ min r (N a) ≤ (T a).batchOf j x' ∧
      ((T a).batchOf j x' = min r (N a) ↔ (T a).batchOf j x = min r (N a)) := by
  have h1 := min_unionAlg_batchOf_le T N x j a
  have hm := (T a).batchOf_min_eq (x := x) (y := x') (r := min r (N a)) (fun i hi =>
    hagree i (by
      have := min_unionAlg_batchOf_le T N x i a
      omega)) j
  omega

end Simulation

section GlobalScore

variable {σ ι A O : Type*} [Fintype σ] [Fintype ι] [DecidableEq ι] [LinearOrder ι]
  [Fintype A] [DecidableEq A] {d : ℕ}

/-- The global score of the simulation `ω` for the coordinate `j` on input `x`. -/
noncomputable def globalScore (𝒜 : RandAlg σ ι A O d) (μ : (ι → A) → ℝ) (P : ι → A → ℝ)
    (m : ℕ) (δ : ℕ → ℝ) (ω : Fin m → σ × Fin (d + 1)) (j : ι) (x : ι → A) (t : ℝ) (y : A) : ℝ :=
  simG m δ (fun s => (𝒜.tree s).batchOf j x)
    (fun s => (𝒜.tree s).toReveal.score μ P j x t y) ω

theorem globalScore_eq_zero (𝒜 : RandAlg σ ι A O d) (μ : (ι → A) → ℝ) (P : ι → A → ℝ)
    (m : ℕ) (δ : ℕ → ℝ) (ω : Fin m → σ × Fin (d + 1)) {j : ι} {x : ι → A}
    (hj : j ∉ (simReveal 𝒜 ω).S x) (t : ℝ) (y : A) : globalScore 𝒜 μ P m δ ω j x t y = 0 := by
  unfold globalScore simG
  refine Finset.sum_eq_zero fun r hr => ?_
  by_contra hne
  have h := simAlg_batchOf_of_simH_ne_zero 𝒜 (mem_range.mp hr) hne
  exact hj (((simAlg 𝒜 ω).mem_asked_iff j x).mpr (by rw [h]; exact mem_range.mp hr))

theorem continuousOn_globalScore (𝒜 : RandAlg σ ι A O d) {μ : (ι → A) → ℝ} {P : ι → A → ℝ}
    (hP : ∀ j, IsLaw (P j)) (hμ : IsLaw μ) {a b : ℝ} (ha : 0 < a) (m : ℕ) (δ : ℕ → ℝ)
    (ω : Fin m → σ × Fin (d + 1)) (j : ι) (x : ι → A) (y : A) :
    ContinuousOn (fun t => globalScore 𝒜 μ P m δ ω j x t y) (Set.Icc a b) :=
  continuousOn_simG (fun s => (𝒜.tree s).toReveal.continuousOn_score hP hμ ha j x y) m δ _ ω

/-- The global score is known before the reveal. -/
theorem predictable_globalScore (𝒜 : RandAlg σ ι A O d) (μ : (ι → A) → ℝ) (P : ι → A → ℝ)
    (m : ℕ) (δ : ℕ → ℝ) (ω : Fin m → σ × Fin (d + 1)) :
    (simReveal 𝒜 ω).Predictable (globalScore 𝒜 μ P m δ ω) := by
  intro j x x' hj h
  funext t y
  have hjd : (simAlg 𝒜 ω).batchOf j x < d := ((simAlg 𝒜 ω).mem_asked_iff j x).mp hj
  have hpre : ∀ i, i ∈ (simReveal 𝒜 ω).pre j x ↔
      (simAlg 𝒜 ω).batchOf i x < (simAlg 𝒜 ω).batchOf j x ∨
        ((simAlg 𝒜 ω).batchOf i x = (simAlg 𝒜 ω).batchOf j x ∧ i < j) :=
    fun i => (simAlg 𝒜 ω).mem_toReveal_pre i j x
  have hagree : ∀ i, (simAlg 𝒜 ω).batchOf i x < (simAlg 𝒜 ω).batchOf j x → x' i = x i :=
    fun i hi => h i ((hpre i).mpr (Or.inl hi))
  have hgb' : (simAlg 𝒜 ω).batchOf j x' = (simAlg 𝒜 ω).batchOf j x := by
    have := (simAlg 𝒜 ω).batchOf_min_eq hagree j
    omega
  unfold globalScore simG
  refine Finset.sum_congr rfl fun r hr => ?_
  have hrd := mem_range.mp hr
  by_cases hr0 : (simAlg 𝒜 ω).batchOf j x = r
  · rw [hr0] at hagree
    have hc := copy_agree (fun a => 𝒜.tree (ω a).1) (fun a => ((ω a).2 : ℕ)) hr0 hagree
    have hU : ∀ a ∈ (univ : Finset (Fin m)),
        simU m δ r ((𝒜.tree (ω a).1).batchOf j x') (ω a).2 =
          simU m δ r ((𝒜.tree (ω a).1).batchOf j x) (ω a).2 := by
      intro a _
      obtain ⟨c1, c2, c3⟩ := hc a
      exact simU_congr m δ c1 c2 c3
    have hY : ∀ a ∈ (univ : Finset (Fin m)),
        simY m δ r ((𝒜.tree (ω a).1).batchOf j x') (ω a).2
            ((𝒜.tree (ω a).1).toReveal.score μ P j x' t y) =
          simY m δ r ((𝒜.tree (ω a).1).batchOf j x) (ω a).2
            ((𝒜.tree (ω a).1).toReveal.score μ P j x t y) := by
      intro a _
      obtain ⟨c1, c2, c3⟩ := hc a
      refine simY_congr m δ (fun hN => by omega) fun hℓ hN => ?_
      refine congrFun (congrFun ((𝒜.tree (ω a).1).toReveal.predictable_score μ P j x x'
        (((𝒜.tree (ω a).1).mem_asked_iff j x).mpr (by rw [hℓ]; exact hrd)) fun i hi => ?_) t) y
      rw [BatchAlg.mem_toReveal_pre] at hi
      have hmin := min_unionAlg_batchOf_le (fun a => 𝒜.tree (ω a).1)
        (fun a => ((ω a).2 : ℕ)) x i a
      have hle : (simAlg 𝒜 ω).batchOf i x ≤ (𝒜.tree (ω a).1).batchOf i x := by
        unfold simAlg
        omega
      refine h i ((hpre i).mpr ?_)
      rw [hr0]
      rcases hi with h1 | ⟨h1, h2⟩
      · exact Or.inl (by omega)
      · by_cases hlt : (simAlg 𝒜 ω).batchOf i x < r
        · exact Or.inl hlt
        · exact Or.inr ⟨by omega, h2⟩
    simp only [simH]
    rw [Finset.prod_congr rfl hU, Finset.sum_congr rfl hY]
  · have e1 : simH m δ r (fun s => (𝒜.tree s).batchOf j x')
        (fun s => (𝒜.tree s).toReveal.score μ P j x' t y) ω = 0 := by
      by_contra hne
      exact hr0 (hgb' ▸ simAlg_batchOf_of_simH_ne_zero 𝒜 hrd hne)
    have e2 : simH m δ r (fun s => (𝒜.tree s).batchOf j x)
        (fun s => (𝒜.tree s).toReveal.score μ P j x t y) ω = 0 := by
      by_contra hne
      exact hr0 (simAlg_batchOf_of_simH_ne_zero 𝒜 hrd hne)
    rw [e1, e2]

end GlobalScore

/-! ## Mixing integrals -/

section Mix

variable {A : Type*} [Fintype A] {I K : Type*} [Fintype I] [Fintype K]

theorem mix_integral {a b : ℝ} (hab : a ≤ b) (c : I → ℝ) {F : I → ℝ → ℝ}
    (hF : ∀ i, ContinuousOn (F i) (Set.Icc a b)) :
    ∑ i, c i * ∫ t in a..b, F i t = ∫ t in a..b, ∑ i, c i * F i t := by
  rw [intervalIntegral.integral_finsetSum fun i _ =>
    ((hF i).intervalIntegrable_of_Icc hab).const_mul _]
  exact Finset.sum_congr rfl fun i _ => (intervalIntegral.integral_const_mul _ _).symm

theorem lin_mix_pointwise (c : I → ℝ) (g : I → A → ℝ) (p : A → ℝ) (y0 : A) (w : ℝ) :
    ∑ i, c i * (w * (g i y0 - ∑ y, p y * g i y)) =
      w * ((∑ i, c i * g i y0) - ∑ y, p y * ∑ i, c i * g i y) := by
  have e1 : ∀ i, c i * (w * (g i y0 - ∑ y, p y * g i y)) =
      w * (c i * g i y0) - w * ∑ y, p y * (c i * g i y) := by
    intro i
    have : c i * ∑ y, p y * g i y = ∑ y, p y * (c i * g i y) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun y _ => by ring
    rw [← this]
    ring
  rw [Finset.sum_congr rfl fun i _ => e1 i, Finset.sum_sub_distrib, ← Finset.mul_sum,
    ← Finset.mul_sum, Finset.sum_comm, ← mul_sub]
  simp only [Finset.mul_sum]

theorem quad_mix_pointwise (c : I → ℝ) (g : I → A → ℝ) (p : A → ℝ) (y0 : A) (w t : ℝ) :
    ∑ i, c i * (w * (g i y0 + t * ∑ y, p y * g i y)) =
      w * ((∑ i, c i * g i y0) + t * ∑ y, p y * ∑ i, c i * g i y) := by
  have e1 : ∀ i, c i * (w * (g i y0 + t * ∑ y, p y * g i y)) =
      w * (c i * g i y0) + w * (t * ∑ y, p y * (c i * g i y)) := by
    intro i
    have : c i * ∑ y, p y * g i y = ∑ y, p y * (c i * g i y) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun y _ => by ring
    rw [← this]
    ring
  rw [Finset.sum_congr rfl fun i _ => e1 i, Finset.sum_add_distrib, ← Finset.mul_sum,
    ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_comm, ← mul_add]
  simp only [Finset.mul_sum]

theorem continuousOn_linInt {a b : ℝ} (ha : 0 < a) {φ : ℝ → A → ℝ}
    (hφ : ∀ y, ContinuousOn (fun t => φ t y) (Set.Icc a b)) (p : A → ℝ) (y0 : A) :
    ContinuousOn (fun t => scoreWeight t * (φ t y0 - ∑ y, p y * φ t y)) (Set.Icc a b) :=
  (continuousOn_scoreWeight ha).mul ((hφ y0).sub
    (continuousOn_finsetSum _ fun y _ => continuousOn_const.mul (hφ y)))

theorem continuousOn_quadInt {a b : ℝ} (ha : 0 < a) {φ : ℝ → A → ℝ}
    (hφ : ∀ y, ContinuousOn (fun t => φ t y) (Set.Icc a b)) (p : A → ℝ) (y0 : A) :
    ContinuousOn (fun t => scoreWeight t * (φ t y0 ^ 2 + t * ∑ y, p y * φ t y ^ 2))
      (Set.Icc a b) :=
  (continuousOn_scoreWeight ha).mul (((hφ y0).pow 2).add (continuousOn_id.mul
    (continuousOn_finsetSum _ fun y _ => continuousOn_const.mul ((hφ y).pow 2))))

/-- Mixtures with the same pointwise mean have the same linear functional. -/
theorem lin_mix_eq {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (c : I → ℝ) (e : K → ℝ)
    {φ : I → ℝ → A → ℝ} {ψ : K → ℝ → A → ℝ}
    (hφ : ∀ i y, ContinuousOn (fun t => φ i t y) (Set.Icc a b))
    (hψ : ∀ k y, ContinuousOn (fun t => ψ k t y) (Set.Icc a b)) (p : A → ℝ) (y0 : A)
    (h : ∀ t ∈ Set.Icc a b, ∀ y, ∑ i, c i * φ i t y = ∑ k, e k * ψ k t y) :
    ∑ i, c i * ∫ t in a..b, scoreWeight t * (φ i t y0 - ∑ y, p y * φ i t y) =
      ∑ k, e k * ∫ t in a..b, scoreWeight t * (ψ k t y0 - ∑ y, p y * ψ k t y) := by
  rw [mix_integral hab c fun i => continuousOn_linInt ha (hφ i) p y0,
    mix_integral hab e fun k => continuousOn_linInt ha (hψ k) p y0]
  refine intervalIntegral.integral_congr fun t ht => ?_
  rw [Set.uIcc_of_le hab] at ht
  change ∑ i, c i * (scoreWeight t * (φ i t y0 - ∑ y, p y * φ i t y)) =
    ∑ k, e k * (scoreWeight t * (ψ k t y0 - ∑ y, p y * ψ k t y))
  rw [lin_mix_pointwise c (fun i => φ i t), lin_mix_pointwise e (fun k => ψ k t), h t ht y0]
  simp only [h t ht]

/-- A pointwise second-moment comparison of mixtures gives a comparison of quadratic costs. -/
theorem quad_mix_le {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (c : I → ℝ) (e : K → ℝ)
    {φ : I → ℝ → A → ℝ} {ψ : K → ℝ → A → ℝ}
    (hφ : ∀ i y, ContinuousOn (fun t => φ i t y) (Set.Icc a b))
    (hψ : ∀ k y, ContinuousOn (fun t => ψ k t y) (Set.Icc a b)) {p : A → ℝ}
    (hp : ∀ y, 0 ≤ p y) {y0 : A} (hy0 : 0 < p y0)
    (h : ∀ t ∈ Set.Icc a b, ∀ y, 0 < p y → ∑ i, c i * φ i t y ^ 2 ≤ ∑ k, e k * ψ k t y ^ 2) :
    ∑ i, c i * ∫ t in a..b, scoreWeight t * (φ i t y0 ^ 2 + t * ∑ y, p y * φ i t y ^ 2) ≤
      ∑ k, e k * ∫ t in a..b, scoreWeight t * (ψ k t y0 ^ 2 + t * ∑ y, p y * ψ k t y ^ 2) := by
  have c1 := fun i => continuousOn_quadInt ha (hφ i) p y0
  have c2 := fun k => continuousOn_quadInt ha (hψ k) p y0
  rw [mix_integral hab c c1, mix_integral hab e c2]
  refine intervalIntegral.integral_mono_on hab
    ((continuousOn_finsetSum _ fun i _ => continuousOn_const.mul (c1 i)).intervalIntegrable_of_Icc
      hab)
    ((continuousOn_finsetSum _ fun k _ => continuousOn_const.mul (c2 k)).intervalIntegrable_of_Icc
      hab) fun t ht => ?_
  have ht0 : 0 ≤ t := ha.le.trans ht.1
  change ∑ i, c i * (scoreWeight t * (φ i t y0 ^ 2 + t * ∑ y, p y * φ i t y ^ 2)) ≤
    ∑ k, e k * (scoreWeight t * (ψ k t y0 ^ 2 + t * ∑ y, p y * ψ k t y ^ 2))
  rw [quad_mix_pointwise c (fun i y => φ i t y ^ 2), quad_mix_pointwise e (fun k y => ψ k t y ^ 2)]
  refine mul_le_mul_of_nonneg_left (add_le_add (h t ht y0 hy0)
    (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun y _ => ?_) ht0)) (scoreWeight_nonneg ht0)
  rcases (hp y).eq_or_lt with h0 | h0
  · rw [← h0, zero_mul, zero_mul]
  · exact mul_le_mul_of_nonneg_left (h t ht y h0) h0.le

/-- Exchange a mixture with the sum over inputs and revealed coordinates. -/
theorem sum_mix_reveal {ι : Type*} [Fintype ι] [DecidableEq ι] (c : I → ℝ)
    (μ : (ι → A) → ℝ) (S : I → (ι → A) → Finset ι) (F : I → ι → (ι → A) → ℝ) :
    ∑ i, c i * ∑ x, μ x * ∑ j ∈ S i x, F i j x =
      ∑ x, μ x * ∑ j, ∑ i, (if j ∈ S i x then c i else 0) * F i j x := by
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  have e : ∑ j ∈ S i x, c i * (μ x * F i j x) =
      ∑ j, if j ∈ S i x then c i * (μ x * F i j x) else 0 := by
    rw [Finset.sum_ite_mem, Finset.univ_inter]
  rw [e]
  refine Finset.sum_congr rfl fun j _ => ?_
  split_ifs <;> ring

end Mix

/-! ## Moments of the global score -/

section Moments

variable {σ : Type*} [Fintype σ] {d : ℕ} {q : σ → ℝ} {m : ℕ} {δ : ℕ → ℝ}

theorem simG_first_moment (hq : ∀ s, 0 ≤ q s) (hq1 : ∑ s, q s = 1) (hm : 1 ≤ m)
    (hδ0 : ∀ ℓ, 0 ≤ δ ℓ) (hδ : ∀ ℓ, ℓ + 1 < d → 0 < δ ℓ) (ell : σ → ℕ) (h : σ → ℝ) :
    ∑ ω : Fin m → σ × Fin (d + 1), simWeight q m δ d ω * simG m δ ell h ω =
      ∑ s, (if ell s < d then q s else 0) * h s := by
  unfold simG
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm, Finset.sum_congr rfl fun r hr =>
    sim_first_moment q m δ hq hq1 hm hδ0 hδ (mem_range.mp hr) ell h, Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ => ?_
  simp only [mul_ite, mul_zero, Finset.sum_ite_eq, mem_range, ite_mul, zero_mul]

theorem simG_second_moment (hq : ∀ s, 0 ≤ q s) (hq1 : ∑ s, q s = 1) (hm : 1 ≤ m)
    (hδ0 : ∀ ℓ, 0 ≤ δ ℓ) (hδ : ∀ ℓ, ℓ + 1 < d → 0 < δ ℓ) (ell : σ → ℕ) (h : σ → ℝ) {C : ℝ}
    (hC : ∀ r < d, Real.exp (∑ ℓ ∈ range r, (∑ s, if ell s = ℓ then q s else 0) / δ ℓ) *
      (1 / (m : ℝ) + ∑ ℓ ∈ range (r + 1), δ ℓ + ∑ s, if ell s = r then q s else 0) ≤ C) :
    ∑ ω : Fin m → σ × Fin (d + 1), simWeight q m δ d ω * simG m δ ell h ω ^ 2 ≤
      C * ∑ s, (if ell s < d then q s else 0) * h s ^ 2 := by
  have e : ∑ s, (if ell s < d then q s else 0) * h s ^ 2 =
      ∑ r ∈ range d, ∑ s, q s * if ell s = r then h s ^ 2 else 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ => ?_
    simp only [mul_ite, mul_zero, Finset.sum_ite_eq, mem_range, ite_mul, zero_mul]
  calc ∑ ω : Fin m → σ × Fin (d + 1), simWeight q m δ d ω * simG m δ ell h ω ^ 2
      = ∑ r ∈ range d, ∑ ω : Fin m → σ × Fin (d + 1),
          simWeight q m δ d ω * simH m δ r ell h ω ^ 2 := by
        simp only [simG_sq, Finset.mul_sum]
        exact Finset.sum_comm
    _ ≤ ∑ r ∈ range d, C * ∑ s, q s * if ell s = r then h s ^ 2 else 0 :=
        Finset.sum_le_sum fun r hr =>
          (sim_second_moment q m δ hq hq1 hm hδ0 hδ (mem_range.mp hr) ell h).trans
            (mul_le_mul_of_nonneg_right (hC r (mem_range.mp hr))
              (Finset.sum_nonneg fun s _ => mul_nonneg (hq s) (by split_ifs <;> positivity)))
    _ = _ := by rw [← Finset.mul_sum, e]

end Moments

/-! ## Point masses -/

theorem IsLaw.eq_zero_of_one_le {Ω : Type*} [Fintype Ω] {p : Ω → ℝ} (hp : IsLaw p) {y1 : Ω}
    (h1 : 1 ≤ p y1) {y : Ω} (hne : y ≠ y1) : p y = 0 := by
  classical
  have h := hp.2
  rw [← Finset.add_sum_erase univ p (mem_univ y1)] at h
  have h2 : p y ≤ ∑ z ∈ univ.erase y1, p z :=
    Finset.single_le_sum (f := p) (fun z _ => hp.1 z) (mem_erase.mpr ⟨hne, mem_univ y⟩)
  linarith only [hp.1 y, h, h1, h2]

theorem IsLaw.eq_one_of_forall_ne {Ω : Type*} [Fintype Ω] {p : Ω → ℝ} (hp : IsLaw p) {y1 : Ω}
    (h0 : ∀ y, y ≠ y1 → p y = 0) : p y1 = 1 := by
  rw [← hp.2]
  exact (Finset.sum_eq_single y1 (fun y _ hne => h0 y hne) fun h => absurd (mem_univ y1) h).symm

section Assembly

variable {σ ι A O : Type*} [Fintype σ] [Fintype ι] [DecidableEq ι] [LinearOrder ι]
  [Fintype A] [DecidableEq A] {d : ℕ} {μ : (ι → A) → ℝ} {P : ι → A → ℝ}

omit [LinearOrder ι] in
/-- At a point-mass coordinate every local score vanishes on the support. -/
theorem Reveal.score_eq_zero_of_not_stochastic (R : Reveal ι A) (hP : ∀ j, IsLaw (P j))
    (hμ : IsLaw μ) (hac : AbsCont μ (prodLaw P)) {x : ι → A} (hx : 0 < μ x) {j : ι}
    (hj : ¬ Stochastic P j) {y : A} (hy : 0 < P j y) (t : ℝ) : R.score μ P j x t y = 0 := by
  unfold Stochastic at hj
  push Not at hj
  obtain ⟨y1, hy1⟩ := hj
  have hP0 : ∀ y', y' ≠ y1 → P j y' = 0 := fun y' hne => (hP j).eq_zero_of_one_le hy1 hne
  have hyy : y = y1 := by
    by_contra hne
    exact hy.ne' (hP0 y hne)
  subst hyy
  have hc := R.isLaw_cond hμ.1 j hx
  have hc0 : ∀ y', y' ≠ y → R.cond μ j x y' = 0 := by
    intro y' hne
    by_contra hpos
    exact (R.absCont_cond hP hμ.1 hac j x y'
      (lt_of_le_of_ne (hc.1 y') (Ne.symm hpos))).ne' (hP0 y' hne)
  unfold Reveal.score densityScore
  rw [hc.eq_one_of_forall_ne hc0, (hP j).eq_one_of_forall_ne hP0]
  simp

namespace RandAlg

omit [Fintype ι] [LinearOrder ι] [Fintype A] [DecidableEq A] in
theorem firstProb_eq_sum (𝒜 : RandAlg σ ι A O d) (j : ι) (x : ι → A) {ℓ : ℕ} (hℓ : ℓ < d) :
    𝒜.firstProb j ℓ x = ∑ s, if (𝒜.tree s).batchOf j x = ℓ then 𝒜.q s else 0 :=
  Finset.sum_congr rfl fun s _ => if_congr ((𝒜.tree s).mem_firstAt_iff j x hℓ) rfl rfl

omit [Fintype ι] [LinearOrder ι] [Fintype A] [DecidableEq A] in
theorem firstProb_nonneg (𝒜 : RandAlg σ ι A O d) (j : ι) (ℓ : ℕ) (x : ι → A) :
    0 ≤ 𝒜.firstProb j ℓ x :=
  Finset.sum_nonneg fun s _ => by split_ifs <;> simp [𝒜.q_nonneg s]

omit [Fintype ι] [LinearOrder ι] [Fintype A] [DecidableEq A] in
theorem load_eq_sum_firstProb (𝒜 : RandAlg σ ι A O d) (j : ι) (x : ι → A) :
    𝒜.load j x = ∑ r ∈ range d, 𝒜.firstProb j r x := by
  rw [Finset.sum_congr rfl fun r hr => 𝒜.firstProb_eq_sum j x (mem_range.mp hr), Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Finset.sum_ite_eq]
  exact if_congr (((𝒜.tree s).mem_asked_iff j x).trans mem_range.symm) rfl rfl

theorem transcriptDiv_eq (𝒜 : RandAlg σ ι A O d) (μ ν : (ι → A) → ℝ) :
    𝒜.transcriptDiv μ ν = ∑ s, 𝒜.q s * (𝒜.tree s).toReveal.div μ ν := by
  unfold transcriptDiv
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Reveal.div_eq_transcriptKL]
  rfl

end RandAlg

/-- The linear expression of a score `g` at the reveal of `j`. -/
noncomputable def linInt (P : ι → A → ℝ) (a b : ℝ) (j : ι) (x : ι → A) (g : ℝ → A → ℝ) : ℝ :=
  ∫ t in a..b, scoreWeight t * (g t (x j) - ∑ y, P j y * g t y)

/-- The quadratic cost of a score `g` at the reveal of `j`. -/
noncomputable def quadInt (P : ι → A → ℝ) (a b : ℝ) (j : ι) (x : ι → A) (g : ℝ → A → ℝ) : ℝ :=
  ∫ t in a..b, scoreWeight t * (g t (x j) ^ 2 + t * ∑ y, P j y * g t y ^ 2)

/-- First moment: the mixed linear expectation of the global scores is the truncated `𝓛`. -/
theorem sim_linear_moment (𝒜 : RandAlg σ ι A O d) (hP : ∀ j, IsLaw (P j)) (hμ : IsLaw μ)
    {δ : ℕ → ℝ} (hδ0 : ∀ ℓ, 0 ≤ δ ℓ) (hδ : ∀ ℓ, ℓ + 1 < d → 0 < δ ℓ) {m : ℕ} (hm : 1 ≤ m)
    {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    ∑ ω : Fin m → σ × Fin (d + 1), simWeight 𝒜.q m δ d ω *
        ∑ x, μ x * ∑ j ∈ (simReveal 𝒜 ω).S x,
          linInt P a b j x (globalScore 𝒜 μ P m δ ω j x) =
      ∑ s, 𝒜.q s * (𝒜.tree s).toReveal.divTrunc μ P a b := by
  have e2 : ∀ s, (𝒜.tree s).toReveal.divTrunc μ P a b =
      ∑ x, μ x * ∑ j ∈ (𝒜.tree s).toReveal.S x,
        linInt P a b j x ((𝒜.tree s).toReveal.score μ P j x) :=
    fun s => (𝒜.tree s).toReveal.divTrunc_eq_linear hP hμ ha hab
  simp only [e2]
  rw [sum_mix_reveal, sum_mix_reveal]
  refine Finset.sum_congr rfl fun x _ => ?_
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  have e3 : ∀ ω : Fin m → σ × Fin (d + 1),
      (if j ∈ (simReveal 𝒜 ω).S x then simWeight 𝒜.q m δ d ω else 0) *
          linInt P a b j x (globalScore 𝒜 μ P m δ ω j x) =
        simWeight 𝒜.q m δ d ω * linInt P a b j x (globalScore 𝒜 μ P m δ ω j x) := by
    intro ω
    by_cases hj : j ∈ (simReveal 𝒜 ω).S x
    · rw [ite_eq_left hj]
    · have : linInt P a b j x (globalScore 𝒜 μ P m δ ω j x) = 0 := by
        unfold linInt
        simp [globalScore_eq_zero 𝒜 μ P m δ ω hj]
      rw [this, mul_zero, mul_zero]
  rw [Finset.sum_congr rfl fun ω _ => e3 ω]
  unfold linInt
  refine lin_mix_eq ha hab _ _ (φ := fun ω t y => globalScore 𝒜 μ P m δ ω j x t y)
    (ψ := fun s t y => (𝒜.tree s).toReveal.score μ P j x t y)
    (fun ω y => continuousOn_globalScore 𝒜 hP hμ ha m δ ω j x y)
    (fun s y => (𝒜.tree s).toReveal.continuousOn_score hP hμ ha j x y) (P j) (x j) ?_
  intro t _ y
  refine (simG_first_moment 𝒜.q_nonneg 𝒜.q_sum hm hδ0 hδ (fun s => (𝒜.tree s).batchOf j x)
    (fun s => (𝒜.tree s).toReveal.score μ P j x t y)).trans (Finset.sum_congr rfl fun s _ => ?_)
  congr 1
  exact if_congr ((𝒜.tree s).mem_asked_iff j x).symm rfl rfl

/-- Second moment: the mixed quadratic cost of the global scores is at most `C` times the
truncated `𝓛`. -/
theorem sim_quadratic_moment (𝒜 : RandAlg σ ι A O d) (hP : ∀ j, IsLaw (P j)) (hμ : IsLaw μ)
    (hac : AbsCont μ (prodLaw P)) {δ : ℕ → ℝ} (hδ0 : ∀ ℓ, 0 ≤ δ ℓ)
    (hδ : ∀ ℓ, ℓ + 1 < d → 0 < δ ℓ) {m : ℕ} (hm : 1 ≤ m) {C : ℝ}
    (hC : ∀ x, 0 < μ x → ∀ j, Stochastic P j → ∀ r < d,
      Real.exp (∑ ℓ ∈ Finset.range r, 𝒜.firstProb j ℓ x / δ ℓ) *
        (1 / (m : ℝ) + ∑ ℓ ∈ Finset.range (r + 1), δ ℓ + 𝒜.firstProb j r x) ≤ C)
    {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    ∑ ω : Fin m → σ × Fin (d + 1), simWeight 𝒜.q m δ d ω *
        ∑ x, μ x * ∑ j ∈ (simReveal 𝒜 ω).S x,
          quadInt P a b j x (globalScore 𝒜 μ P m δ ω j x) ≤
      C * ∑ s, 𝒜.q s * (𝒜.tree s).toReveal.divTrunc μ P a b := by
  have e2 : ∀ s, (𝒜.tree s).toReveal.divTrunc μ P a b =
      ∑ x, μ x * ∑ j ∈ (𝒜.tree s).toReveal.S x,
        quadInt P a b j x ((𝒜.tree s).toReveal.score μ P j x) :=
    fun s => (𝒜.tree s).toReveal.divTrunc_eq_quadratic hP hμ hac ha hab
  simp only [e2]
  rw [sum_mix_reveal, sum_mix_reveal, Finset.mul_sum]
  refine Finset.sum_le_sum fun x _ => ?_
  rcases (hμ.1 x).eq_or_lt with h0 | h0
  · rw [← h0, zero_mul, zero_mul, mul_zero]
  rw [mul_left_comm]
  refine mul_le_mul_of_nonneg_left ?_ h0.le
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  have e3 : ∀ ω : Fin m → σ × Fin (d + 1),
      (if j ∈ (simReveal 𝒜 ω).S x then simWeight 𝒜.q m δ d ω else 0) *
          quadInt P a b j x (globalScore 𝒜 μ P m δ ω j x) =
        simWeight 𝒜.q m δ d ω * quadInt P a b j x (globalScore 𝒜 μ P m δ ω j x) := by
    intro ω
    by_cases hj : j ∈ (simReveal 𝒜 ω).S x
    · rw [ite_eq_left hj]
    · have : quadInt P a b j x (globalScore 𝒜 μ P m δ ω j x) = 0 := by
        unfold quadInt
        simp [globalScore_eq_zero 𝒜 μ P m δ ω hj]
      rw [this, mul_zero, mul_zero]
  rw [Finset.sum_congr rfl fun ω _ => e3 ω, Finset.mul_sum]
  have hPx : 0 < P j (x j) := by
    have hpos := hac x h0
    refine lt_of_le_of_ne ((hP j).1 _) fun h => hpos.ne' ?_
    exact Finset.prod_eq_zero (mem_univ j) h.symm
  have key := quad_mix_le ha hab (fun ω : Fin m → σ × Fin (d + 1) => simWeight 𝒜.q m δ d ω)
    (fun s => C * if j ∈ (𝒜.tree s).toReveal.S x then 𝒜.q s else 0)
    (φ := fun ω t y => globalScore 𝒜 μ P m δ ω j x t y)
    (ψ := fun s t y => (𝒜.tree s).toReveal.score μ P j x t y)
    (fun ω y => continuousOn_globalScore 𝒜 hP hμ ha m δ ω j x y)
    (fun s y => (𝒜.tree s).toReveal.continuousOn_score hP hμ ha j x y) (hP j).1 hPx (by
      intro t _ y hy
      by_cases hst : Stochastic P j
      · have hK : ∀ r < d, Real.exp (∑ ℓ ∈ range r,
            (∑ s, if (𝒜.tree s).batchOf j x = ℓ then 𝒜.q s else 0) / δ ℓ) *
            (1 / (m : ℝ) + ∑ ℓ ∈ range (r + 1), δ ℓ +
              ∑ s, if (𝒜.tree s).batchOf j x = r then 𝒜.q s else 0) ≤ C := by
          intro r hr
          have e' : ∑ ℓ ∈ range r,
              (∑ s, if (𝒜.tree s).batchOf j x = ℓ then 𝒜.q s else 0) / δ ℓ =
              ∑ ℓ ∈ range r, 𝒜.firstProb j ℓ x / δ ℓ :=
            Finset.sum_congr rfl fun ℓ hℓ => by
              rw [𝒜.firstProb_eq_sum j x ((mem_range.mp hℓ).trans hr)]
          rw [e', ← 𝒜.firstProb_eq_sum j x hr]
          exact hC x h0 j hst r hr
        refine (simG_second_moment 𝒜.q_nonneg 𝒜.q_sum hm hδ0 hδ
          (fun s => (𝒜.tree s).batchOf j x)
          (fun s => (𝒜.tree s).toReveal.score μ P j x t y) hK).trans (le_of_eq ?_)
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [← mul_assoc]
        congr 2
        exact if_congr ((𝒜.tree s).mem_asked_iff j x).symm rfl rfl
      · have hz : ∀ s, (𝒜.tree s).toReveal.score μ P j x t y = 0 := fun s =>
          (𝒜.tree s).toReveal.score_eq_zero_of_not_stochastic hP hμ hac h0 hst hy t
        have hG : ∀ ω : Fin m → σ × Fin (d + 1), globalScore 𝒜 μ P m δ ω j x t y = 0 := by
          intro ω
          unfold globalScore
          simp only [hz]
          exact simG_zero m δ _ ω
        simp [hz, hG])
  refine key.trans (le_of_eq (Finset.sum_congr rfl fun s _ => ?_))
  unfold quadInt
  ring

/-- The finite estimate with the integrals restricted to `[a, b]`. -/
theorem batchProfile_trunc (𝒜 : RandAlg σ ι A O d) (hP : ∀ j, IsLaw (P j)) (hμ : IsLaw μ)
    (hac : AbsCont μ (prodLaw P)) {δ : ℕ → ℝ} (hδ0 : ∀ ℓ, 0 ≤ δ ℓ)
    (hδ : ∀ ℓ, ℓ + 1 < d → 0 < δ ℓ) {m : ℕ} (hm : 1 ≤ m) {C : ℝ} (hC0 : 0 ≤ C)
    (hC : ∀ x, 0 < μ x → ∀ j, Stochastic P j → ∀ r < d,
      Real.exp (∑ ℓ ∈ Finset.range r, 𝒜.firstProb j ℓ x / δ ℓ) *
        (1 / (m : ℝ) + ∑ ℓ ∈ Finset.range (r + 1), δ ℓ + 𝒜.firstProb j r x) ≤ C)
    {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    ∑ s, 𝒜.q s * (𝒜.tree s).toReveal.divTrunc μ P a b ≤
      C * ∑ ω : Fin m → σ × Fin (d + 1),
        simWeight 𝒜.q m δ d ω * (simReveal 𝒜 ω).div μ (prodLaw P) := by
  have hπ : ∀ ω : Fin m → σ × Fin (d + 1), 0 ≤ simWeight 𝒜.q m δ d ω :=
    simWeight_nonneg 𝒜.q m δ 𝒜.q_nonneg hδ0
  have hD : ∀ ω : Fin m → σ × Fin (d + 1), 0 ≤ (simReveal 𝒜 ω).div μ (prodLaw P) :=
    fun ω => (simReveal 𝒜 ω).div_nonneg hμ (isLaw_prodLaw hP) hac
  have hJ : ∀ ω : Fin m → σ × Fin (d + 1), 0 ≤ ∑ x, μ x * ∑ j ∈ (simReveal 𝒜 ω).S x,
      quadInt P a b j x (globalScore 𝒜 μ P m δ ω j x) := by
    intro ω
    refine Finset.sum_nonneg fun x _ => mul_nonneg (hμ.1 x) (Finset.sum_nonneg fun j _ => ?_)
    refine intervalIntegral.integral_nonneg hab fun t ht => ?_
    have ht0 : 0 ≤ t := ha.le.trans ht.1
    exact mul_nonneg (scoreWeight_nonneg ht0) (add_nonneg (sq_nonneg _)
      (mul_nonneg ht0 (Finset.sum_nonneg fun y _ => mul_nonneg ((hP j).1 y) (sq_nonneg _))))
  have hsc : ∀ ω : Fin m → σ × Fin (d + 1),
      (∑ x, μ x * ∑ j ∈ (simReveal 𝒜 ω).S x,
          linInt P a b j x (globalScore 𝒜 μ P m δ ω j x)) ^ 2 ≤
        (simReveal 𝒜 ω).div μ (prodLaw P) * ∑ x, μ x * ∑ j ∈ (simReveal 𝒜 ω).S x,
          quadInt P a b j x (globalScore 𝒜 μ P m δ ω j x) :=
    fun ω => (simReveal 𝒜 ω).score_inequality hP hμ hac ha hab
      (predictable_globalScore 𝒜 μ P m δ ω)
      (fun j x y => continuousOn_globalScore 𝒜 hP hμ ha m δ ω j x y)
  have hcs := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul
    (univ : Finset (Fin m → σ × Fin (d + 1)))
    (fun ω _ => mul_nonneg (hπ ω) (hD ω)) (fun ω _ => mul_nonneg (hπ ω) (hJ ω))
    (r := fun ω => simWeight 𝒜.q m δ d ω * ∑ x, μ x * ∑ j ∈ (simReveal 𝒜 ω).S x,
      linInt P a b j x (globalScore 𝒜 μ P m δ ω j x))
    (fun ω _ => by
      have h1 := mul_le_mul_of_nonneg_left (hsc ω) (sq_nonneg (simWeight 𝒜.q m δ d ω))
      calc _ = simWeight 𝒜.q m δ d ω ^ 2 * (∑ x, μ x * ∑ j ∈ (simReveal 𝒜 ω).S x,
            linInt P a b j x (globalScore 𝒜 μ P m δ ω j x)) ^ 2 := by ring
        _ ≤ _ := h1
        _ = _ := by ring)
  rw [sim_linear_moment 𝒜 hP hμ hδ0 hδ hm ha hab] at hcs
  have hquad := sim_quadratic_moment 𝒜 hP hμ hac hδ0 hδ hm hC ha hab
  have hDB : 0 ≤ ∑ ω : Fin m → σ × Fin (d + 1),
      simWeight 𝒜.q m δ d ω * (simReveal 𝒜 ω).div μ (prodLaw P) :=
    Finset.sum_nonneg fun ω _ => mul_nonneg (hπ ω) (hD ω)
  have hX0 : 0 ≤ ∑ s, 𝒜.q s * (𝒜.tree s).toReveal.divTrunc μ P a b :=
    Finset.sum_nonneg fun s _ => mul_nonneg (𝒜.q_nonneg s)
      ((𝒜.tree s).toReveal.divTrunc_nonneg hP hμ hac ha hab)
  have h2 := hcs.trans (mul_le_mul_of_nonneg_left hquad hDB)
  rcases hX0.eq_or_lt with h0 | h0
  · rw [← h0]
    exact mul_nonneg hC0 hDB
  · refine le_of_mul_le_mul_right ?_ h0
    calc _ = (∑ s, 𝒜.q s * (𝒜.tree s).toReveal.divTrunc μ P a b) ^ 2 := by ring
      _ ≤ _ := h2
      _ = _ := by ring

/-- Finite estimate in the proof of Theorem 2 (paper: `𝓛 ≤ C_m D(μ_B ∥ P_B)`). -/
theorem batchProfile_finite (𝒜 : RandAlg σ ι A O d) (hP : ∀ j, IsLaw (P j)) (hμ : IsLaw μ)
    (hac : AbsCont μ (prodLaw P)) (hd : 1 ≤ d) (δ : ℕ → ℝ) (hδ0 : ∀ ℓ, 0 ≤ δ ℓ)
    (hδ : ∀ ℓ, ℓ + 1 < d → 0 < δ ℓ) (m : ℕ) (hm : 1 ≤ m) {C : ℝ} (hC0 : 0 ≤ C)
    (hC : ∀ x, 0 < μ x → ∀ j, Stochastic P j → ∀ r < d,
      Real.exp (∑ ℓ ∈ Finset.range r, 𝒜.firstProb j ℓ x / δ ℓ) *
        (1 / (m : ℝ) + ∑ ℓ ∈ Finset.range (r + 1), δ ℓ + 𝒜.firstProb j r x) ≤ C) :
    𝒜.transcriptDiv μ (prodLaw P) ≤
      C * ∑ ω : Fin m → σ × Fin (d + 1),
        simWeight 𝒜.q m δ d ω * (simReveal 𝒜 ω).div μ (prodLaw P) := by
  have _ := hd
  rw [𝒜.transcriptDiv_eq]
  have ht : Filter.Tendsto (fun N : ℕ => ∑ s, 𝒜.q s *
      (𝒜.tree s).toReveal.divTrunc μ P (1 / ((N : ℝ) + 1)) ((N : ℝ) + 1)) Filter.atTop
      (nhds (∑ s, 𝒜.q s * (𝒜.tree s).toReveal.div μ (prodLaw P))) :=
    tendsto_finsetSum _ fun s _ =>
      ((𝒜.tree s).toReveal.tendsto_divTrunc hP hμ hac).const_mul (𝒜.q s)
  refine le_of_tendsto' ht fun N => ?_
  have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have h1 : (1 : ℝ) ≤ (N : ℝ) + 1 := by linarith only [hN]
  exact batchProfile_trunc 𝒜 hP hμ hac hδ0 hδ hm hC0 hC (by positivity)
    (((div_le_one (by linarith only [h1])).mpr h1).trans h1)

/-- Theorem 2 (batch profile). -/
theorem batchProfile (𝒜 : RandAlg σ ι A O d) (hP : ∀ j, IsLaw (P j)) (hμ : IsLaw μ)
    (hac : AbsCont μ (prodLaw P)) (hd : 1 ≤ d) (δ : ℕ → ℝ) (hδ : ∀ ℓ, ℓ + 1 < d → 0 < δ ℓ)
    (hδd : δ (d - 1) = 0) {C : ℝ} (hC0 : 0 ≤ C)
    (hC : ∀ x, 0 < μ x → ∀ j, Stochastic P j → ∀ r < d,
      Real.exp (∑ ℓ ∈ Finset.range r, 𝒜.firstProb j ℓ x / δ ℓ) *
        (∑ ℓ ∈ Finset.range (r + 1), δ ℓ + 𝒜.firstProb j r x) ≤ C) :
    𝒜.transcriptDiv μ (prodLaw P) ≤ C * klDiv μ (prodLaw P) := by
  set δ' : ℕ → ℝ := fun ℓ => if ℓ < d then δ ℓ else 0 with hδ'
  have hδ'eq : ∀ ℓ, ℓ < d → δ' ℓ = δ ℓ := fun ℓ hℓ => by
    change (if ℓ < d then δ ℓ else 0) = δ ℓ
    rw [ite_eq_left hℓ]
  have hδ'0 : ∀ ℓ, 0 ≤ δ' ℓ := by
    intro ℓ
    by_cases hℓ : ℓ < d
    · rw [hδ'eq ℓ hℓ]
      by_cases h1 : ℓ + 1 < d
      · exact (hδ ℓ h1).le
      · have : ℓ = d - 1 := by omega
        rw [this, hδd]
    · change 0 ≤ if ℓ < d then δ ℓ else 0
      rw [ite_eq_right hℓ]
  have hδ'pos : ∀ ℓ, ℓ + 1 < d → 0 < δ' ℓ := fun ℓ hℓ => by
    rw [hδ'eq ℓ (by omega)]
    exact hδ ℓ hℓ
  have hK := klDiv_nonneg hμ (isLaw_prodLaw hP) hac
  -- a bound for the exponential factors
  set E : ℝ := ∑ x : ι → A, ∑ j : ι, ∑ r ∈ range d,
    Real.exp (∑ ℓ ∈ Finset.range r, 𝒜.firstProb j ℓ x / δ ℓ) with hE
  have hEle : ∀ (x : ι → A) (j : ι) (r : ℕ), r < d →
      Real.exp (∑ ℓ ∈ Finset.range r, 𝒜.firstProb j ℓ x / δ ℓ) ≤ E := by
    intro x j r hr
    have h1 := Finset.single_le_sum (f := fun r => Real.exp (∑ ℓ ∈ Finset.range r,
      𝒜.firstProb j ℓ x / δ ℓ)) (fun _ _ => (Real.exp_pos _).le) (mem_range.mpr hr)
    have h2 := Finset.single_le_sum (f := fun j => ∑ r ∈ range d, Real.exp (∑ ℓ ∈ Finset.range r,
      𝒜.firstProb j ℓ x / δ ℓ))
      (fun _ _ => Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le) (mem_univ j)
    have h3 := Finset.single_le_sum (f := fun x => ∑ j, ∑ r ∈ range d,
      Real.exp (∑ ℓ ∈ Finset.range r, 𝒜.firstProb j ℓ x / δ ℓ))
      (fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le)
      (mem_univ x)
    exact h1.trans (h2.trans h3)
  have hE0 : 0 ≤ E := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
    Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le
  have hfin : ∀ m : ℕ, 1 ≤ m →
      𝒜.transcriptDiv μ (prodLaw P) ≤ (C + E / (m : ℝ)) * klDiv μ (prodLaw P) := by
    intro m hm
    have hm0 : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
    have hCm : 0 ≤ C + E / (m : ℝ) := add_nonneg hC0 (div_nonneg hE0 hm0.le)
    have h1 := batchProfile_finite 𝒜 hP hμ hac hd δ' hδ'0 hδ'pos m hm hCm (by
      intro x hx j hst r hr
      have e1 : ∑ ℓ ∈ Finset.range r, 𝒜.firstProb j ℓ x / δ' ℓ =
          ∑ ℓ ∈ Finset.range r, 𝒜.firstProb j ℓ x / δ ℓ :=
        Finset.sum_congr rfl fun ℓ hℓ => by rw [hδ'eq ℓ ((mem_range.mp hℓ).trans hr)]
      have e2 : ∑ ℓ ∈ Finset.range (r + 1), δ' ℓ = ∑ ℓ ∈ Finset.range (r + 1), δ ℓ :=
        Finset.sum_congr rfl fun ℓ hℓ => hδ'eq ℓ (by have := mem_range.mp hℓ; omega)
      rw [e1, e2]
      have h1 := hC x hx j hst r hr
      have h2 := hEle x j r hr
      have h3 : Real.exp (∑ ℓ ∈ Finset.range r, 𝒜.firstProb j ℓ x / δ ℓ) * (1 / (m : ℝ)) ≤
          E / (m : ℝ) := by
        rw [mul_one_div]
        exact div_le_div_of_nonneg_right h2 hm0.le
      calc _ = Real.exp (∑ ℓ ∈ Finset.range r, 𝒜.firstProb j ℓ x / δ ℓ) * (1 / (m : ℝ)) +
            Real.exp (∑ ℓ ∈ Finset.range r, 𝒜.firstProb j ℓ x / δ ℓ) *
              (∑ ℓ ∈ Finset.range (r + 1), δ ℓ + 𝒜.firstProb j r x) := by ring
        _ ≤ _ := by linarith only [h1, h3])
    refine h1.trans (mul_le_mul_of_nonneg_left ?_ hCm)
    calc ∑ ω : Fin m → σ × Fin (d + 1),
          simWeight 𝒜.q m δ' d ω * (simReveal 𝒜 ω).div μ (prodLaw P)
        ≤ ∑ ω : Fin m → σ × Fin (d + 1), simWeight 𝒜.q m δ' d ω * klDiv μ (prodLaw P) :=
          Finset.sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left
            ((simReveal 𝒜 ω).div_le_klDiv hμ (isLaw_prodLaw hP) hac)
            (simWeight_nonneg 𝒜.q m δ' 𝒜.q_nonneg hδ'0 ω)
      _ = klDiv μ (prodLaw P) := by
          rw [← Finset.sum_mul, simWeight_sum 𝒜.q m δ' 𝒜.q_sum hδ'0, one_mul]
  have ht : Filter.Tendsto (fun m : ℕ => (C + E / (m : ℝ)) * klDiv μ (prodLaw P)) Filter.atTop
      (nhds ((C + 0) * klDiv μ (prodLaw P))) :=
    (tendsto_const_nhds.add (tendsto_const_div_atTop_nhds_zero_nat E)).mul_const _
  rw [add_zero] at ht
  exact ge_of_tendsto ht (Filter.eventually_atTop.mpr ⟨1, fun m hm => hfin m hm⟩)

/-- One batch: `𝓛 ≤ b D`. -/
theorem batchProfile_one (𝒜 : RandAlg σ ι A O 1) (hP : ∀ j, IsLaw (P j)) (hμ : IsLaw μ)
    (hac : AbsCont μ (prodLaw P)) {b : ℝ} (hb0 : 0 ≤ b)
    (hb : ∀ x, 0 < μ x → ∀ j, Stochastic P j → 𝒜.load j x ≤ b) :
    𝒜.transcriptDiv μ (prodLaw P) ≤ b * klDiv μ (prodLaw P) := by
  refine batchProfile 𝒜 hP hμ hac le_rfl (fun _ => 0) (fun ℓ hℓ => absurd hℓ (by omega)) rfl hb0 ?_
  intro x hx j hst r hr
  have hr0 : r = 0 := by omega
  subst hr0
  have h := hb x hx j hst
  rw [𝒜.load_eq_sum_firstProb, Finset.sum_range_one] at h
  simpa using h

/-- The profile constant for `δ_ℓ = β`. -/
theorem batchProfile_load_aux (𝒜 : RandAlg σ ι A O d) (hP : ∀ j, IsLaw (P j)) (hμ : IsLaw μ)
    (hac : AbsCont μ (prodLaw P)) (hd : 2 ≤ d) {β : ℝ} (hβ : 0 < β)
    (hb : ∀ x, 0 < μ x → ∀ j, Stochastic P j → 𝒜.load j x ≤ β) :
    𝒜.transcriptDiv μ (prodLaw P) ≤ Real.exp 1 * ((d : ℝ) - 1) * β * klDiv μ (prodLaw P) := by
  have hd1 : (1 : ℝ) ≤ (d : ℝ) - 1 := by
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd
    linarith only [this]
  refine batchProfile 𝒜 hP hμ hac (by omega) (fun ℓ => if ℓ + 1 < d then β else 0)
    (fun ℓ hℓ => by rw [ite_eq_left hℓ]; exact hβ) (by rw [ite_eq_right (by omega)])
    (by positivity) ?_
  intro x hx j hst r hr
  have hp : ∀ ℓ, 0 ≤ 𝒜.firstProb j ℓ x := fun ℓ => 𝒜.firstProb_nonneg j ℓ x
  -- the exponent
  have e1 : ∑ ℓ ∈ Finset.range r, 𝒜.firstProb j ℓ x / (if ℓ + 1 < d then β else 0) =
      (∑ ℓ ∈ Finset.range r, 𝒜.firstProb j ℓ x) / β := by
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun ℓ hℓ => by
      rw [ite_eq_left (by have := mem_range.mp hℓ; omega)]
  -- the sum of the `δ`
  have e2 : ∑ ℓ ∈ Finset.range (r + 1), (if ℓ + 1 < d then β else 0) ≤ ((d : ℝ) - 1) * β := by
    obtain ⟨k, rfl⟩ : ∃ k, d = k + 1 := ⟨d - 1, by omega⟩
    have hsub : Finset.range (r + 1) ⊆ Finset.range (k + 1) :=
      Finset.range_subset_range.mpr (by omega)
    refine (Finset.sum_le_sum_of_subset_of_nonneg hsub fun ℓ _ _ => by
      split_ifs <;> [exact hβ.le; exact le_rfl]).trans (le_of_eq ?_)
    rw [Finset.sum_range_succ, ite_eq_right (by omega), add_zero,
      Finset.sum_congr rfl fun ℓ hℓ => ite_eq_left (by have := mem_range.mp hℓ; omega),
      Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    push_cast
    ring
  -- the load
  have e3 : ∑ ℓ ∈ Finset.range r, 𝒜.firstProb j ℓ x + 𝒜.firstProb j r x ≤ β := by
    rw [← Finset.sum_range_succ]
    refine le_trans ?_ (hb x hx j hst)
    rw [𝒜.load_eq_sum_firstProb]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.mpr (by omega))
      fun ℓ _ _ => hp ℓ
  rw [e1]
  set S := ∑ ℓ ∈ Finset.range r, 𝒜.firstProb j ℓ x with hS
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun ℓ _ => hp ℓ
  set v := S / β with hv
  have hv0 : 0 ≤ v := div_nonneg hS0 hβ.le
  have hSv : S = β * v := by rw [hv]; field_simp
  have hv1 : v ≤ 1 := by
    rw [hv, div_le_one hβ]
    linarith only [e3, hp r]
  have hexp : Real.exp 1 = Real.exp v * Real.exp (1 - v) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have hlin : 2 - v ≤ Real.exp (1 - v) := by
    have := Real.add_one_le_exp (1 - v)
    linarith only [this]
  have hev := Real.exp_pos v
  calc Real.exp v * (∑ ℓ ∈ Finset.range (r + 1), (if ℓ + 1 < d then β else 0) +
        𝒜.firstProb j r x)
      ≤ Real.exp v * (((d : ℝ) - 1) * β + (β - β * v)) :=
        mul_le_mul_of_nonneg_left (by linarith only [e2, e3, hSv]) hev.le
    _ = β * (Real.exp v * ((d : ℝ) - v)) := by ring
    _ ≤ β * (Real.exp v * ((2 - v) * ((d : ℝ) - 1))) := by
        refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ hev.le) hβ.le
        nlinarith only [hv1, hd1]
    _ ≤ β * (Real.exp v * (Real.exp (1 - v) * ((d : ℝ) - 1))) := by
        refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ hev.le) hβ.le
        exact mul_le_mul_of_nonneg_right hlin (by linarith only [hd1])
    _ = Real.exp 1 * ((d : ℝ) - 1) * β := by rw [hexp]; ring

/-- `d ≥ 2` batches: `𝓛 ≤ e (d-1) b D`. -/
theorem batchProfile_load (𝒜 : RandAlg σ ι A O d) (hP : ∀ j, IsLaw (P j)) (hμ : IsLaw μ)
    (hac : AbsCont μ (prodLaw P)) (hd : 2 ≤ d) {b : ℝ} (hb0 : 0 ≤ b)
    (hb : ∀ x, 0 < μ x → ∀ j, Stochastic P j → 𝒜.load j x ≤ b) :
    𝒜.transcriptDiv μ (prodLaw P) ≤ Real.exp 1 * ((d : ℝ) - 1) * b * klDiv μ (prodLaw P) := by
  rcases hb0.eq_or_lt with h0 | h0
  · subst h0
    rw [mul_zero, zero_mul]
    by_contra hcon
    push Not at hcon
    have hK := klDiv_nonneg hμ (isLaw_prodLaw hP) hac
    have hd1 : (1 : ℝ) ≤ (d : ℝ) - 1 := by
      have : (2 : ℝ) ≤ d := by exact_mod_cast hd
      linarith only [this]
    set c := Real.exp 1 * ((d : ℝ) - 1) * klDiv μ (prodLaw P) with hc
    have hc0 : 0 ≤ c := mul_nonneg (mul_nonneg (Real.exp_pos 1).le (by linarith only [hd1])) hK
    set ε := 𝒜.transcriptDiv μ (prodLaw P) / (2 * (c + 1)) with hε
    have hε0 : 0 < ε := div_pos hcon (by linarith only [hc0])
    have hεL : ε * (2 * (c + 1)) = 𝒜.transcriptDiv μ (prodLaw P) :=
      div_mul_cancel₀ _ (by linarith only [hc0])
    have h1 := batchProfile_load_aux 𝒜 hP hμ hac hd hε0
      fun x hx j hst => (hb x hx j hst).trans hε0.le
    have h2 : Real.exp 1 * ((d : ℝ) - 1) * ε * klDiv μ (prodLaw P) = ε * c := by
      rw [hc]
      ring
    rw [h2] at h1
    linarith only [h1, hεL, hε0, hcon]
  · exact batchProfile_load_aux 𝒜 hP hμ hac hd h0 hb

end Assembly

end AdaptiveSearch
