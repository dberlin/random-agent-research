module

public import Mathlib
public import Basic
public import CutDef
public import Rank
public import Pfaffian
public import PfDefs

@[expose] public section

/-!
# The paired-rim minor (Lemma `le:rim` of the paper)

Vertices are `Fin n` with `n` even; centers `C = [0, c)`, rim `D = [c, c + r)`, tail
`[c + r, n)`, all with `c, r` even, and rim and tail are paired as `{2k, 2k + 1}` (`mate`).
The shift `Z` is the sum of the unit vectors of the rim and tail pairs (`shiftVec`), and the two
families are the unit vectors of the edges of `G₁` and of `G₂` (`unitFam`).

* `coeff_prod_lin`, `sum_completion`, `coeff_restr`: the coefficient of `a^{M₁} b^{M₂}` in the
  restricted Pfaffian, for matchings `M₁` of `I` in `G₁` and `M₂` of `J` in `G₂`, is
  `sgn M₁ · sgn M₂ · (-1)^{inv(I,J)}` if `I ∩ J = ∅` and the remaining vertices are covered by
  shift pairs (`Tile`), and `0` otherwise.  Edges of `G₁, G₂` meeting the tail need not be
  removed: their variables simply do not occur in the chosen monomials.
* `supp_iff`: for `I = A ∪ S` and `J' = (C \ A') ∪ σ(S')` this condition holds iff `A = A'`,
  `S` and `S'` have the same singletons (`sing`), and their full pairs (`rep`) are disjoint.
  In particular the support of the test matrix does not depend on the chosen monomials.
* `inv_entry`: under this condition the sign depends only on `(A, sing S)` (full pairs give even
  numbers of inversions), so the test matrix is `diag(a) · N · diag(b)` with
  `N = ([same block] · [X ∩ Y = ∅])`.
* `Nmat_eq`, `det_Lmat`: on a deletion-closed family `N = L · diag((-1)^{|X|}) · Lᵀ` with `L`
  the block inclusion matrix, unitriangular in the number of full pairs.
* `card_le_of_closed`, `card_le_of_admissible`, `card_admissible_le`: Lemma `le:rim` over any
  field.  An arbitrary finite family of admissible indices is first replaced by its deletion
  closure (still admissible, since `Admissible` is deletion-closed by definition), which only
  increases its size.
-/

namespace DetOrbit

open MvPolynomial Finset

/-! ### The pairing `v ↦ v xor 1` -/

section Mate

variable {n : ℕ}

/-- The mate of a vertex in the pairing `{0,1}, {2,3}, …` (for even `n`). -/
def mate (v : Fin n) : Fin n :=
  if v.val % 2 = 0 then (if h : v.val + 1 < n then ⟨v.val + 1, h⟩ else v)
  else ⟨v.val - 1, by omega⟩

lemma mate_val (hn : Even n) (v : Fin n) :
    (mate v).val = if v.val % 2 = 0 then v.val + 1 else v.val - 1 := by
  obtain ⟨k, hk⟩ := hn
  unfold mate
  split_ifs with h1 h2 <;> simp_all; omega

lemma mate_mate (hn : Even n) (v : Fin n) : mate (mate v) = v := by
  apply Fin.ext
  rw [mate_val hn, mate_val hn]
  split_ifs <;> omega

lemma mate_ne (hn : Even n) (v : Fin n) : mate v ≠ v := by
  intro h
  have := congrArg Fin.val h
  rw [mate_val hn] at this
  split_ifs at this <;> omega

lemma mate_injective (hn : Even n) : Function.Injective (mate (n := n)) := by
  intro a b h
  rw [← mate_mate hn a, h, mate_mate hn]

lemma mem_image_mate (hn : Even n) {S : Finset (Fin n)} {v : Fin n} :
    v ∈ S.image mate ↔ mate v ∈ S := by
  rw [mem_image]
  constructor
  · rintro ⟨u, hu, rfl⟩; rwa [mate_mate hn]
  · intro h; exact ⟨mate v, h, mate_mate hn v⟩

/-- A set closed under `mate` has even size. -/
lemma even_card_of_closed (hn : Even n) {T : Finset (Fin n)} (hT : ∀ v ∈ T, mate v ∈ T) :
    Even T.card := by
  have h1 := Finset.card_filter_add_card_filter_not (s := T) (fun v : Fin n => v.val % 2 = 0)
  have h2 : (T.filter fun v : Fin n => v.val % 2 = 0).card =
      (T.filter fun v : Fin n => ¬ v.val % 2 = 0).card := by
    refine Finset.card_nbij' mate mate ?_ ?_ ?_ ?_
    · intro v hv
      simp only [coe_filter, Set.mem_ofPred_eq] at hv ⊢
      refine ⟨hT v hv.1, ?_⟩
      rw [mate_val hn]; split_ifs <;> omega
    · intro v hv
      simp only [coe_filter, Set.mem_ofPred_eq] at hv ⊢
      refine ⟨hT v hv.1, ?_⟩
      rw [mate_val hn]; split_ifs <;> omega
    · intro v _; exact mate_mate hn v
    · intro v _; exact mate_mate hn v
  rw [← h1, ← h2]
  exact ⟨_, rfl⟩

lemma inv_union_left (X Y Z : Finset (Fin n)) (h : Disjoint X Y) :
    inv (X ∪ Y) Z = inv X Z + inv Y Z := by
  simp only [inv_eq_sum, sum_union h]

/-- Inversions against a `mate`-closed disjoint set are even (left version). -/
lemma even_inv_closed_right (hn : Even n) {U W : Finset (Fin n)} (hW : ∀ v ∈ W, mate v ∈ W)
    (hd : Disjoint U W) : Even (inv U W) := by
  rw [inv_eq_sum]
  refine Finset.even_sum _ fun u hu => ?_
  rw [← Finset.card_filter]
  refine even_card_of_closed hn fun w hw => ?_
  rw [mem_filter] at hw ⊢
  refine ⟨hW w hw.1, ?_⟩
  have hu' : u ∉ W := Finset.disjoint_left.mp hd hu
  have hne : mate w ≠ u := fun h => hu' (h ▸ hW w hw.1)
  have hlt := hw.2
  rw [Fin.lt_def] at hlt ⊢
  have hne' : (mate w).val ≠ u.val := fun h => hne (Fin.ext h)
  rw [mate_val hn] at hne' ⊢
  split_ifs at hne' ⊢ <;> omega

/-- Inversions against a `mate`-closed disjoint set are even (right version). -/
lemma even_inv_closed_left (hn : Even n) {U W : Finset (Fin n)} (hW : ∀ v ∈ W, mate v ∈ W)
    (hd : Disjoint U W) : Even (inv W U) := by
  rw [inv_eq_sum, Finset.sum_comm]
  refine Finset.even_sum _ fun u hu => ?_
  rw [← Finset.card_filter]
  refine even_card_of_closed hn fun w hw => ?_
  rw [mem_filter] at hw ⊢
  refine ⟨hW w hw.1, ?_⟩
  have hu' : u ∉ W := Finset.disjoint_left.mp hd hu
  have hne : mate w ≠ u := fun h => hu' (h ▸ hW w hw.1)
  have hlt := hw.2
  rw [Fin.lt_def] at hlt ⊢
  have hne' : (mate w).val ≠ u.val := fun h => hne (Fin.ext h)
  rw [mate_val hn] at hne' ⊢
  split_ifs at hne' ⊢ <;> omega

end Mate

/-! ### Coefficients of a product of linear forms in distinct variables -/

section Coeff

variable {K : Type*} [Field K] {ι κ : Type*} [DecidableEq ι] [DecidableEq κ]

/-- The squarefree monomial `∏_{x ∈ T₁} a_{c x} · ∏_{x ∈ T₂} b_{c x}`. -/
noncomputable def mon (c : ι → κ) (T₁ T₂ : Finset ι) : κ ⊕ κ →₀ ℕ :=
  ∑ x ∈ T₁, Finsupp.single (Sum.inl (c x)) 1 + ∑ x ∈ T₂, Finsupp.single (Sum.inr (c x)) 1

lemma mon_inl {c : ι → κ} (hc : Function.Injective c) (T₁ T₂ : Finset ι) (a : ι) :
    mon c T₁ T₂ (Sum.inl (c a)) = if a ∈ T₁ then 1 else 0 := by
  simp [mon, Finsupp.single_apply, hc.eq_iff]

lemma mon_inr {c : ι → κ} (hc : Function.Injective c) (T₁ T₂ : Finset ι) (a : ι) :
    mon c T₁ T₂ (Sum.inr (c a)) = if a ∈ T₂ then 1 else 0 := by
  simp [mon, Finsupp.single_apply, hc.eq_iff]

omit [DecidableEq κ] in
lemma mon_sub_inl (c : ι → κ) {T₁ : Finset ι} (T₂ : Finset ι) {a : ι} (ha : a ∈ T₁) :
    mon c T₁ T₂ - Finsupp.single (Sum.inl (c a)) 1 = mon c (T₁.erase a) T₂ := by
  rw [mon, mon, ← add_sum_erase T₁ _ ha, add_assoc, add_tsub_cancel_left]

omit [DecidableEq κ] in
lemma mon_sub_inr (c : ι → κ) (T₁ : Finset ι) {T₂ : Finset ι} {a : ι} (ha : a ∈ T₂) :
    mon c T₁ T₂ - Finsupp.single (Sum.inr (c a)) 1 = mon c T₁ (T₂.erase a) := by
  rw [mon, mon, ← add_sum_erase T₂ _ ha, add_left_comm, add_tsub_cancel_left]

lemma mon_eq_zero {c : ι → κ} (hc : Function.Injective c) {T₁ T₂ : Finset ι} :
    mon c T₁ T₂ = 0 ↔ T₁ = ∅ ∧ T₂ = ∅ := by
  constructor
  · intro h
    refine ⟨eq_empty_of_forall_notMem fun a ha => ?_, eq_empty_of_forall_notMem fun a ha => ?_⟩
    · have := mon_inl hc T₁ T₂ a
      rw [h, ite_eq_left ha] at this; simp at this
    · have := mon_inr hc T₁ T₂ a
      rw [h, ite_eq_left ha] at this; simp at this
  · rintro ⟨rfl, rfl⟩; simp [mon]

/-- The linear form `z_x + [x ∈ G₁] a_{c x} + [x ∈ G₂] b_{c x}`. -/
noncomputable def lin (c : ι → κ) (G₁ G₂ : Finset ι) (z : ι → K) (x : ι) :
    MvPolynomial (κ ⊕ κ) K :=
  C (z x) + (if x ∈ G₁ then X (Sum.inl (c x)) else 0) + (if x ∈ G₂ then X (Sum.inr (c x)) else 0)

lemma disjoint_erase_iff {T₁ T₂ : Finset ι} {a : ι} (h : a ∉ T₂) :
    Disjoint (T₁.erase a) T₂ ↔ Disjoint T₁ T₂ := by
  constructor
  · intro hd
    rw [Finset.disjoint_left] at hd ⊢
    intro x hx hx2
    exact hd (mem_erase.mpr ⟨fun hxa => h (hxa ▸ hx2), hx⟩) hx2
  · exact fun hd => hd.mono_left (erase_subset _ _)

/-- **Coefficient of a product of linear forms.**  The coefficient of `a^{T₁} b^{T₂}` in
`∏_{x ∈ T} (z_x + [x ∈ G₁] a_{c x} + [x ∈ G₂] b_{c x})` is `∏_{x ∈ T \ (T₁ ∪ T₂)} z_x` if
`T₁, T₂ ⊆ T` are disjoint, and `0` otherwise. -/
theorem coeff_prod_lin {c : ι → κ} (hc : Function.Injective c) (G₁ G₂ : Finset ι) (z : ι → K)
    (T : Finset ι) : ∀ T₁ T₂ : Finset ι, T₁ ⊆ G₁ → T₂ ⊆ G₂ →
      (∏ x ∈ T, lin c G₁ G₂ z x).coeff (mon c T₁ T₂) =
        if T₁ ⊆ T ∧ T₂ ⊆ T ∧ Disjoint T₁ T₂ then ∏ x ∈ T \ (T₁ ∪ T₂), z x else 0 := by
  induction T using Finset.induction_on with
  | empty =>
    intro T₁ T₂ _ _
    rw [prod_empty, coeff_one]
    simp only [subset_empty]
    by_cases h : T₁ = ∅ ∧ T₂ = ∅
    · obtain ⟨rfl, rfl⟩ := h; simp [mon]
    · have h1 : mon c T₁ T₂ ≠ 0 := fun h' => h ((mon_eq_zero hc).mp h')
      rw [ite_eq_right (Ne.symm h1), ite_eq_right (by tauto)]
  | insert a T' ha ih =>
    intro T₁ T₂ h₁ h₂
    set P := ∏ x ∈ T', lin c G₁ G₂ z x
    rw [prod_insert ha, lin, add_mul, add_mul]
    simp only [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_C_mul]
    have e2 : ((if a ∈ G₁ then X (Sum.inl (c a)) else 0) * P).coeff (mon c T₁ T₂) =
        if a ∈ T₁ then P.coeff (mon c (T₁.erase a) T₂) else 0 := by
      by_cases hG : a ∈ G₁ <;> by_cases hT : a ∈ T₁
      · rw [ite_eq_left hG, ite_eq_left hT, coeff_X_mul', ite_eq_left, mon_sub_inl c T₂ hT]
        rw [Finsupp.mem_support_iff, mon_inl hc, ite_eq_left hT]; exact one_ne_zero
      · rw [ite_eq_left hG, ite_eq_right hT, coeff_X_mul', ite_eq_right]
        rw [Finsupp.mem_support_iff, mon_inl hc, ite_eq_right hT]; simp
      · exact absurd (h₁ hT) hG
      · simp [hG, hT]
    have e3 : ((if a ∈ G₂ then X (Sum.inr (c a)) else 0) * P).coeff (mon c T₁ T₂) =
        if a ∈ T₂ then P.coeff (mon c T₁ (T₂.erase a)) else 0 := by
      by_cases hG : a ∈ G₂ <;> by_cases hT : a ∈ T₂
      · rw [ite_eq_left hG, ite_eq_left hT, coeff_X_mul', ite_eq_left, mon_sub_inr c T₁ hT]
        rw [Finsupp.mem_support_iff, mon_inr hc, ite_eq_left hT]; exact one_ne_zero
      · rw [ite_eq_left hG, ite_eq_right hT, coeff_X_mul', ite_eq_right]
        rw [Finsupp.mem_support_iff, mon_inr hc, ite_eq_right hT]; simp
      · exact absurd (h₂ hT) hG
      · simp [hG, hT]
    rw [e2, e3, ih T₁ T₂ h₁ h₂]
    by_cases hA : a ∈ T₁ <;> by_cases hB : a ∈ T₂
    · have hd : ¬ Disjoint T₁ T₂ := fun hd => Finset.disjoint_left.mp hd hA hB
      have hT1 : ¬ T₁ ⊆ T' := fun h => ha (h hA)
      have hT2 : ¬ T₂ ⊆ T' := fun h => ha (h hB)
      rw [ite_eq_left hA, ite_eq_left hB, ih _ _ ((erase_subset _ _).trans h₁) h₂,
        ih _ _ h₁ ((erase_subset _ _).trans h₂)]
      simp [hd, hT1, hT2]
    · have hT1 : ¬ T₁ ⊆ T' := fun h => ha (h hA)
      rw [ite_eq_left hA, ite_eq_right hB, ih _ _ ((erase_subset _ _).trans h₁) h₂, ite_eq_right (by tauto)]
      simp only [subset_insert_iff, subset_insert_iff_of_notMem hB, disjoint_erase_iff hB]
      have hs : insert a T' \ (T₁ ∪ T₂) = T' \ (T₁.erase a ∪ T₂) := by
        ext x
        simp only [mem_sdiff, mem_insert, mem_union, mem_erase]
        constructor
        · rintro ⟨rfl | hx, hx2⟩
          · exact absurd hA (by tauto)
          · exact ⟨hx, by tauto⟩
        · rintro ⟨hx, hx2⟩
          refine ⟨Or.inr hx, ?_⟩
          have : x ≠ a := fun h => ha (h ▸ hx)
          tauto
      rw [hs, mul_zero, zero_add, add_zero]
    · have hT2 : ¬ T₂ ⊆ T' := fun h => ha (h hB)
      rw [ite_eq_right hA, ite_eq_left hB, ih _ _ h₁ ((erase_subset _ _).trans h₂), ite_eq_right (by tauto)]
      have hdi : Disjoint T₁ (T₂.erase a) ↔ Disjoint T₁ T₂ := by
        rw [disjoint_comm, disjoint_erase_iff hA, disjoint_comm]
      have hs : insert a T' \ (T₁ ∪ T₂) = T' \ (T₁ ∪ T₂.erase a) := by
        ext x
        simp only [mem_sdiff, mem_insert, mem_union, mem_erase]
        constructor
        · rintro ⟨rfl | hx, hx2⟩
          · exact absurd hB (by tauto)
          · exact ⟨hx, by tauto⟩
        · rintro ⟨hx, hx2⟩
          refine ⟨Or.inr hx, ?_⟩
          have : x ≠ a := fun h => ha (h ▸ hx)
          tauto
      simp only [subset_insert_iff_of_notMem hA, subset_insert_iff, hdi]
      rw [hs, mul_zero, zero_add, zero_add]
    · rw [ite_eq_right hA, ite_eq_right hB, add_zero, add_zero]
      simp only [subset_insert_iff_of_notMem hA, subset_insert_iff_of_notMem hB]
      have hs : insert a T' \ (T₁ ∪ T₂) = insert a (T' \ (T₁ ∪ T₂)) := by
        ext x
        simp only [mem_sdiff, mem_insert, mem_union]
        constructor
        · rintro ⟨rfl | hx, hx2⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨hx, hx2⟩
        · rintro (rfl | ⟨hx, hx2⟩)
          · exact ⟨Or.inl rfl, by tauto⟩
          · exact ⟨Or.inr hx, hx2⟩
      rw [hs, prod_insert (fun h => ha (mem_sdiff.mp h).1)]
      split_ifs <;> simp

end Coeff

/-! ### Completing two matchings by shift edges -/

section Completion

variable {K : Type*} [Field K] {n : ℕ}

/-- The shift edges `(v, v + 1)` with `v ≥ c` even (the rim and tail pairs). -/
def zEdges (n c : ℕ) : Finset (Fin n × Fin n) :=
  univ.filter fun p => c ≤ p.1.val ∧ p.1.val % 2 = 0 ∧ p.2.val = p.1.val + 1

lemma mem_zEdges {c : ℕ} {p : Fin n × Fin n} :
    p ∈ zEdges n c ↔ c ≤ p.1.val ∧ p.1.val % 2 = 0 ∧ p.2.val = p.1.val + 1 := by
  simp [zEdges]

/-- `W` is tiled by shift edges: it avoids the centers and is closed under `mate`. -/
def Tile (c : ℕ) (W : Finset (Fin n)) : Prop := ∀ v ∈ W, c ≤ v.val ∧ mate v ∈ W

instance (c : ℕ) (W : Finset (Fin n)) : Decidable (Tile c W) := by
  unfold Tile; infer_instance

/-- The shift edges inside `W`. -/
def tileM (c : ℕ) (W : Finset (Fin n)) : Finset (Fin n × Fin n) :=
  (zEdges n c).filter fun p => p.1 ∈ W

lemma isPM_tileM (hn : Even n) {c : ℕ} {W : Finset (Fin n)} (hW : Tile c W) :
    IsPM W (tileM c W) := by
  refine ⟨?_, ?_, ?_⟩
  · intro e he
    rw [tileM, mem_filter, mem_zEdges] at he
    rw [Fin.lt_def]; omega
  · intro e he f hf hne
    rw [tileM, mem_filter, mem_zEdges] at he hf
    have h1 : e.1.val ≠ f.1.val := by
      intro h
      apply hne
      exact Prod.ext (Fin.ext h) (Fin.ext (by omega))
    simp only [ne_eq, ← Fin.val_inj]
    omega
  · ext v
    simp only [mem_biUnion, tileM, mem_filter, mem_zEdges, mem_insert, mem_singleton]
    constructor
    · rintro ⟨e, ⟨⟨_, he2, he3⟩, heW⟩, h | h⟩
      · exact h ▸ heW
      · have : e.2 = mate e.1 := Fin.ext (by rw [mate_val hn, ite_eq_left he2]; exact he3)
        rw [h, this]; exact (hW _ heW).2
    · intro hv
      obtain ⟨hcv, hmv⟩ := hW v hv
      by_cases hpar : v.val % 2 = 0
      · exact ⟨(v, mate v), ⟨⟨hcv, hpar, by rw [mate_val hn, ite_eq_left hpar]⟩, hv⟩,
          Or.inl rfl⟩
      · refine ⟨(mate v, v), ⟨⟨(hW _ hmv).1, ?_, ?_⟩, hmv⟩, Or.inr rfl⟩
        · simp only; rw [mate_val hn, ite_eq_right hpar]; omega
        · simp only; rw [mate_val hn, ite_eq_right hpar]; omega

lemma crossings_eq_zero_of_subset {c : ℕ} {M : Finset (Fin n × Fin n)} (hM : M ⊆ zEdges n c) :
    crossings M = 0 := by
  unfold crossings
  rw [card_eq_zero, filter_eq_empty_iff]
  intro p hp h
  rw [mem_product] at hp
  have h1 := (mem_zEdges.mp (hM hp.1)).2.2
  simp only [Fin.lt_def] at h
  omega

lemma disjoint_edges {I J : Finset (Fin n)} {M₁ M₂ : Finset (Fin n × Fin n)} (h1 : IsPM I M₁)
    (h2 : IsPM J M₂) (hd : Disjoint I J) : Disjoint M₁ M₂ :=
  Finset.disjoint_left.mpr fun _ he he' =>
    Finset.disjoint_left.mp hd (h1.fst_mem he) (h2.fst_mem he')

/-- The completion `M₁ ∪ M₂ ∪ (shift edges)` is a perfect matching, and its sign is
`sgn M₁ · sgn M₂ · (-1)^{inv(I, J)}`: shift pairs contribute even numbers of inversions. -/
theorem sign_completion (hn : Even n) {c : ℕ} {I J : Finset (Fin n)}
    {M₁ M₂ : Finset (Fin n × Fin n)} (h1 : IsPM I M₁) (h2 : IsPM J M₂) (hd : Disjoint I J)
    (hW : Tile c (univ \ (I ∪ J))) :
    IsPM univ (M₁ ∪ (M₂ ∪ tileM c (univ \ (I ∪ J)))) ∧
      (-1 : K) ^ crossings (M₁ ∪ (M₂ ∪ tileM c (univ \ (I ∪ J)))) =
        (-1) ^ crossings M₁ * (-1) ^ crossings M₂ * (-1) ^ inv I J := by
  set W := univ \ (I ∪ J) with hWdef
  set R := tileM c W
  have hR := isPM_tileM hn hW
  have hJW : Disjoint J W := Finset.disjoint_left.mpr fun v hv hv' => by
    rw [hWdef, mem_sdiff] at hv'; exact hv'.2 (mem_union_right _ hv)
  have hIW : Disjoint I W := Finset.disjoint_left.mpr fun v hv hv' => by
    rw [hWdef, mem_sdiff] at hv'; exact hv'.2 (mem_union_left _ hv)
  have hIJW : Disjoint I (J ∪ W) := disjoint_union_right.mpr ⟨hd, hIW⟩
  have hM2R : IsPM (J ∪ W) (M₂ ∪ R) := h2.union hR hJW
  have hU : I ∪ (J ∪ W) = univ := by
    ext v; simp only [hWdef, mem_union, mem_sdiff, mem_univ, true_and]; tauto
  have hM : IsPM univ (M₁ ∪ (M₂ ∪ R)) := hU ▸ h1.union hM2R hIJW
  refine ⟨hM, ?_⟩
  have hWc : ∀ v ∈ W, mate v ∈ W := fun v hv => (hW v hv).2
  rw [neg_one_pow_crossings_split hM subset_union_left,
    union_sdiff_cancel_left (disjoint_edges h1 hM2R hIJW), h1.verts_eq,
    neg_one_pow_crossings_split hM2R subset_union_left,
    union_sdiff_cancel_left (disjoint_edges h2 hR hJW), h2.verts_eq,
    union_sdiff_cancel_left hJW,
    crossings_eq_zero_of_subset (c := c) (M := tileM c W) (filter_subset _ _)]
  have hUI : (univ : Finset (Fin n)) \ I = J ∪ W := by
    ext v; simp only [hWdef, mem_union, mem_sdiff, mem_univ, true_and]
    constructor
    · intro hv; tauto
    · rintro (hv | hv)
      · exact Finset.disjoint_right.mp hd hv
      · tauto
  rw [hUI, inv_union_right _ _ _ hJW, pow_add, (even_inv_closed_right hn hWc hIW).neg_one_pow,
    (even_inv_closed_right hn hWc hJW).neg_one_pow]
  ring

/-- Any perfect matching containing `M₁ ∪ M₂` whose other edges are shift edges is the
completion, and its existence forces `I ∩ J = ∅` and the rest to be tiled. -/
theorem completion_unique (hn : Even n) {c : ℕ} {I J : Finset (Fin n)}
    {M₁ M₂ M : Finset (Fin n × Fin n)} (h1 : IsPM I M₁) (h2 : IsPM J M₂) (hM : IsPM univ M)
    (hs1 : M₁ ⊆ M) (hs2 : M₂ ⊆ M) (hd : Disjoint M₁ M₂)
    (hz : ∀ p ∈ M \ (M₁ ∪ M₂), p ∈ zEdges n c) :
    Disjoint I J ∧ Tile c (univ \ (I ∪ J)) ∧ M = M₁ ∪ (M₂ ∪ tileM c (univ \ (I ∪ J))) := by
  have hDIJ : Disjoint I J := by
    have := hM.disjoint_verts hs1 hs2 hd; rwa [h1.verts_eq, h2.verts_eq] at this
  have hM' := hM.sdiff (union_subset hs1 hs2)
  rw [verts_union, h1.verts_eq, h2.verts_eq] at hM'
  set W := univ \ (I ∪ J)
  set M' := M \ (M₁ ∪ M₂)
  have hT : Tile c W := by
    intro v hv
    rw [← hM'.verts_eq, mem_verts] at hv
    obtain ⟨e, he, hve⟩ := hv
    obtain ⟨hz1, hz2, hz3⟩ := mem_zEdges.mp (hz e he)
    rcases hve with rfl | rfl
    · refine ⟨hz1, ?_⟩
      have : mate e.1 = e.2 := Fin.ext (by rw [mate_val hn, ite_eq_left hz2]; exact hz3.symm)
      rw [this]; exact hM'.snd_mem he
    · refine ⟨by omega, ?_⟩
      have : mate e.2 = e.1 := Fin.ext (by rw [mate_val hn, ite_eq_right (by omega)]; omega)
      rw [this]; exact hM'.fst_mem he
  refine ⟨hDIJ, hT, ?_⟩
  have hMR : M' = tileM c W := by
    ext e
    rw [tileM, mem_filter]
    constructor
    · intro he; exact ⟨hz e he, hM'.fst_mem he⟩
    · rintro ⟨hez, heW⟩
      rw [← hM'.verts_eq, mem_verts] at heW
      obtain ⟨f, hf, hef⟩ := heW
      obtain ⟨_, he2, he3⟩ := mem_zEdges.mp hez
      obtain ⟨_, hf2, hf3⟩ := mem_zEdges.mp (hz f hf)
      rcases hef with h | h
      · have : e = f := Prod.ext h (Fin.ext (by rw [he3, hf3, h]))
        rw [this]; exact hf
      · have := congrArg Fin.val h; omega
  rw [← hMR, ← union_assoc, union_sdiff_of_subset (union_subset hs1 hs2)]

/-- **The coefficient sum collapses.**  Summing the sign over perfect matchings that contain
`M₁ ∪ M₂` and use only shift edges otherwise gives a single signed term or zero. -/
theorem sum_completion (hn : Even n) (c : ℕ) {I J : Finset (Fin n)}
    {M₁ M₂ : Finset (Fin n × Fin n)} (h1 : IsPM I M₁) (h2 : IsPM J M₂) :
    ∑ M ∈ pms (univ : Finset (Fin n)), (-1 : K) ^ crossings M *
      (if M₁ ⊆ M ∧ M₂ ⊆ M ∧ Disjoint M₁ M₂ then
        ∏ p ∈ M \ (M₁ ∪ M₂), (if p ∈ zEdges n c then (1 : K) else 0) else 0) =
      if Disjoint I J ∧ Tile c (univ \ (I ∪ J)) then
        (-1) ^ crossings M₁ * (-1) ^ crossings M₂ * (-1) ^ inv I J else 0 := by
  classical
  have step : ∀ M : Finset (Fin n × Fin n),
      (if M₁ ⊆ M ∧ M₂ ⊆ M ∧ Disjoint M₁ M₂ then
        ∏ p ∈ M \ (M₁ ∪ M₂), (if p ∈ zEdges n c then (1 : K) else 0) else 0) =
      if (M₁ ⊆ M ∧ M₂ ⊆ M ∧ Disjoint M₁ M₂) ∧ ∀ p ∈ M \ (M₁ ∪ M₂), p ∈ zEdges n c
        then 1 else 0 := by
    intro M
    rw [prod_boole]
    by_cases h : M₁ ⊆ M ∧ M₂ ⊆ M ∧ Disjoint M₁ M₂
    · rw [ite_eq_left h]
      simp [h]
    · rw [ite_eq_right h, ite_eq_right (fun h' => h h'.1)]
  simp only [step, mul_ite, mul_one, mul_zero]
  rw [← sum_filter]
  by_cases hc : Disjoint I J ∧ Tile c (univ \ (I ∪ J))
  · rw [ite_eq_left hc]
    obtain ⟨hMpm, hsign⟩ := sign_completion (K := K) hn h1 h2 hc.1 hc.2
    have hfil : (pms (univ : Finset (Fin n))).filter (fun M => (M₁ ⊆ M ∧ M₂ ⊆ M ∧
        Disjoint M₁ M₂) ∧ ∀ p ∈ M \ (M₁ ∪ M₂), p ∈ zEdges n c) =
        {M₁ ∪ (M₂ ∪ tileM c (univ \ (I ∪ J)))} := by
      ext M
      rw [mem_filter, mem_singleton, mem_pms]
      constructor
      · rintro ⟨hM, ⟨hs1, hs2, hd⟩, hz⟩
        exact (completion_unique hn h1 h2 hM hs1 hs2 hd hz).2.2
      · rintro rfl
        refine ⟨hMpm, ⟨subset_union_left, subset_union_left.trans subset_union_right,
          disjoint_edges h1 h2 hc.1⟩, ?_⟩
        intro p hp
        simp only [mem_sdiff, mem_union] at hp
        have : p ∈ tileM c (univ \ (I ∪ J)) := by tauto
        exact (mem_filter.mp this).1
    rw [hfil, sum_singleton, hsign]
  · rw [ite_eq_right hc]
    refine sum_eq_zero fun M hM => ?_
    rw [mem_filter, mem_pms] at hM
    obtain ⟨hM, ⟨hs1, hs2, hd⟩, hz⟩ := hM
    obtain ⟨a, b, _⟩ := completion_unique hn h1 h2 hM hs1 hs2 hd hz
    exact absurd ⟨a, b⟩ hc

end Completion

/-! ### The coefficients of the restricted Pfaffian -/

section Restr

variable {K : Type*} [Field K] {n : ℕ}

/-- An enumeration of the ordered pairs of vertices (used to index the variables). -/
noncomputable abbrev pairIdx (n : ℕ) : Fin n × Fin n ≃ Fin (Fintype.card (Fin n × Fin n)) :=
  Fintype.equivFin _

/-- The unit vectors of the edges of `G`, indexed by all ordered pairs (zero off `G`). -/
noncomputable def unitFam (G : Finset (Edge n)) :
    Fin (Fintype.card (Fin n × Fin n)) → Edge n → K :=
  fun i x => if pairIdx n x.1 = i ∧ x ∈ G then 1 else 0

lemma unitFam_mem (G : Finset (Edge n)) (i : Fin (Fintype.card (Fin n × Fin n))) :
    unitFam (K := K) G i ∈ coordSpace G := by
  rw [mem_coordSpace]; intro y hy; simp [unitFam, hy]

/-- The shift: the sum of the unit vectors of the shift edges (rim and tail pairs). -/
noncomputable def shiftVec (c : ℕ) : Edge n → K := fun x => if x.1 ∈ zEdges n c then 1 else 0

/-- The edges of `G` as ordered pairs. -/
def gp (G : Finset (Edge n)) : Finset (Fin n × Fin n) := G.map (Function.Embedding.subtype _)

lemma mem_gp {G : Finset (Edge n)} {e : Fin n × Fin n} (h : e.1 < e.2) :
    e ∈ gp G ↔ (⟨e, h⟩ : Edge n) ∈ G := by
  simp only [gp, mem_map, Function.Embedding.subtype_apply]
  constructor
  · rintro ⟨x, hx, rfl⟩; exact hx
  · intro hx; exact ⟨_, hx, rfl⟩

lemma sum_unitFam {σ : Type*} (G : Finset (Edge n)) (x : Edge n)
    (inj : Fin (Fintype.card (Fin n × Fin n)) → σ) :
    ∑ i, C (unitFam (K := K) G i x) * X (inj i) =
      if x ∈ G then X (inj (pairIdx n x.1)) else 0 := by
  rw [Finset.sum_eq_single (pairIdx n x.1)]
  · by_cases hx : x ∈ G <;> simp [unitFam, hx]
  · intro b _ hb
    have : ¬ (pairIdx n x.1 = b ∧ x ∈ G) := fun h => hb h.1.symm
    simp [unitFam, this]
  · simp

/-- **The test-matrix entries.**  For matchings `M₁` of `I` in `G₁` and `M₂` of `J` in `G₂`, the
coefficient of `a^{M₁} b^{M₂}` in the restricted Pfaffian is `±1` if `I ∩ J = ∅` and the rest
of the vertices is tiled by shift edges, and `0` otherwise. -/
theorem coeff_restr (hn : Even n) (c : ℕ) (G₁ G₂ : Finset (Edge n)) {I J : Finset (Fin n)}
    {M₁ M₂ : Finset (Fin n × Fin n)} (h1 : IsPM I M₁) (h2 : IsPM J M₂) (hg1 : M₁ ⊆ gp G₁)
    (hg2 : M₂ ⊆ gp G₂) :
    (restr (pfPoly K n) (shiftVec c) (unitFam G₁) (unitFam G₂)).coeff (mon (pairIdx n) M₁ M₂) =
      if Disjoint I J ∧ Tile c (univ \ (I ∪ J)) then
        (-1) ^ crossings M₁ * (-1) ^ crossings M₂ * (-1) ^ inv I J else 0 := by
  rw [← sum_completion hn c h1 h2]
  unfold restr
  rw [aeval_pfPoly, pfaff, coeff_sum]
  refine sum_congr rfl fun M hM => ?_
  rw [mem_pms] at hM
  rw [show ((-1 : MvPolynomial (Fin (Fintype.card (Fin n × Fin n)) ⊕
      Fin (Fintype.card (Fin n × Fin n))) K) ^ crossings M) = C ((-1) ^ crossings M) by simp,
    coeff_C_mul]
  congr 1
  rw [prod_congr rfl (g := lin (pairIdx n) (gp G₁) (gp G₂)
    (fun p => if p ∈ zEdges n c then (1 : K) else 0)), coeff_prod_lin (pairIdx n).injective]
  · exact hg1
  · exact hg2
  · intro e he
    have h := hM.lt he
    simp only [altMat, h, dite_eq_left, lin, sum_unitFam, mem_gp h, shiftVec]

end Restr

/-! ### Rim combinatorics: singletons, full pairs and the support of the test matrix -/

section RimComb

variable {n c r : ℕ}

lemma mem_ctr {v : Fin n} : v ∈ ctr n c ↔ v.val < c := by simp [ctr]

lemma mem_rim {v : Fin n} : v ∈ rim n c r ↔ c ≤ v.val ∧ v.val < c + r := by simp [rim]

lemma mate_mem_rim (hn : Even n) (hc : Even c) (hr : Even r) {v : Fin n} :
    mate v ∈ rim n c r ↔ v ∈ rim n c r := by
  obtain ⟨k, hk⟩ := hc; obtain ⟨l, hl⟩ := hr
  rw [mem_rim, mem_rim, mate_val hn]
  split_ifs <;> omega

lemma mate_mem_ctr (hn : Even n) (hc : Even c) {v : Fin n} :
    mate v ∈ ctr n c ↔ v ∈ ctr n c := by
  obtain ⟨k, hk⟩ := hc
  rw [mem_ctr, mem_ctr, mate_val hn]
  split_ifs <;> omega

lemma rimSwap_eq_mate (hc : Even c) {v : Fin n} (hv : v ∈ rim n c r) :
    rimSwap c r v = mate v := by
  obtain ⟨k, hk⟩ := hc
  rw [mem_rim] at hv
  unfold rimSwap mate
  rw [ite_eq_left hv]
  have h2 : (v.val - c) % 2 = v.val % 2 := by omega
  rw [h2]

lemma image_rimSwap (hc : Even c) {S : Finset (Fin n)} (hS : S ⊆ rim n c r) :
    S.image (rimSwap c r) = S.image mate :=
  image_congr fun _ hv => rimSwap_eq_mate hc (hS hv)

/-- The singletons of `S`: elements whose mate is not in `S`. -/
def sing (S : Finset (Fin n)) : Finset (Fin n) := S.filter fun v => mate v ∉ S

/-- The vertices of the full pairs contained in `S`. -/
def full (S : Finset (Fin n)) : Finset (Fin n) := S.filter fun v => mate v ∈ S

/-- One representative (the even vertex) of each full pair contained in `S`. -/
def rep (S : Finset (Fin n)) : Finset (Fin n) := S.filter fun v => v.val % 2 = 0 ∧ mate v ∈ S

lemma full_closed (hn : Even n) {S : Finset (Fin n)} : ∀ v ∈ full S, mate v ∈ full S := by
  intro v hv
  simp only [full, mem_filter] at hv ⊢
  rw [mate_mate hn]; exact ⟨hv.2, hv.1⟩

lemma sing_union_full (S : Finset (Fin n)) : S = sing S ∪ full S := by
  ext v; simp only [sing, full, mem_union, mem_filter]; tauto

lemma disjoint_sing_full (S : Finset (Fin n)) : Disjoint (sing S) (full S) := by
  rw [Finset.disjoint_left]; intro v h1 h2
  simp only [sing, full, mem_filter] at h1 h2; exact h1.2 h2.2

lemma image_mate_eq (hn : Even n) (S : Finset (Fin n)) :
    S.image mate = (sing S).image mate ∪ full S := by
  ext v
  simp only [mem_union, mem_image_mate hn, sing, full, mem_filter, mate_mate hn]
  tauto

lemma sing_sdiff (hn : Even n) {S P : Finset (Fin n)} (hP : P ⊆ S)
    (hPc : ∀ v ∈ P, mate v ∈ P) : sing (S \ P) = sing S := by
  ext v
  simp only [sing, mem_filter, mem_sdiff]
  constructor
  · rintro ⟨⟨hv, hvP⟩, hm⟩
    refine ⟨hv, fun hmS => hm ⟨hmS, fun hmP => hvP ?_⟩⟩
    have := hPc _ hmP; rwa [mate_mate hn] at this
  · rintro ⟨hv, hm⟩
    exact ⟨⟨hv, fun hvP => hm (hP (hPc v hvP))⟩, fun h => hm h.1⟩

lemma rep_sdiff (hn : Even n) {S P : Finset (Fin n)} (hPc : ∀ v ∈ P, mate v ∈ P) :
    rep (S \ P) = rep S \ P := by
  ext v
  simp only [rep, mem_filter, mem_sdiff]
  constructor
  · rintro ⟨⟨hv, hvP⟩, h2, hm, _⟩; exact ⟨⟨hv, h2, hm⟩, hvP⟩
  · rintro ⟨⟨hv, h2, hm⟩, hvP⟩
    refine ⟨⟨hv, hvP⟩, h2, hm, fun hmP => hvP ?_⟩
    have := hPc _ hmP; rwa [mate_mate hn] at this

lemma eq_of_sing_rep (hn : Even n) {S S' : Finset (Fin n)} (h1 : sing S = sing S')
    (h2 : rep S = rep S') : S = S' := by
  have key : ∀ {S S' : Finset (Fin n)}, sing S = sing S' → rep S = rep S' → S ⊆ S' := by
    intro S S' h1 h2 v hv
    by_cases hm : mate v ∈ S
    · by_cases hpar : v.val % 2 = 0
      · have : v ∈ rep S := by simp [rep, hv, hpar, hm]
        rw [h2] at this; exact (mem_filter.mp this).1
      · have : mate v ∈ rep S := by
          simp only [rep, mem_filter, mate_mate hn, hm, hv, and_true, true_and]
          rw [mate_val hn, ite_eq_right hpar]; omega
        rw [h2] at this
        have := (mem_filter.mp this).2.2; rwa [mate_mate hn] at this
    · have : v ∈ sing S := by simp [sing, hv, hm]
      rw [h1] at this; exact (mem_filter.mp this).1
  exact Subset.antisymm (key h1 h2) (key h1.symm h2.symm)

/-- **Support of the test matrix.**  For centers `A, A'` and rim sets `S, S'`, the vertex sets
`I = A ∪ S` and `J' = (C \ A') ∪ σ(S')` are disjoint with tiled complement iff `A = A'`, the
singletons agree, and the full pairs are disjoint. -/
theorem supp_iff (hn : Even n) (hc : Even c) (hr : Even r) {A A' S S' : Finset (Fin n)}
    (hA : A ⊆ ctr n c) (hA' : A' ⊆ ctr n c) (hS : S ⊆ rim n c r) (hS' : S' ⊆ rim n c r) :
    (Disjoint (A ∪ S) ((ctr n c \ A') ∪ S'.image mate) ∧
      Tile c (univ \ ((A ∪ S) ∪ ((ctr n c \ A') ∪ S'.image mate)))) ↔
      (A = A' ∧ sing S = sing S' ∧ Disjoint (rep S) (rep S')) := by
  have mm := mate_mate hn
  have memJ : ∀ v, v ∈ (ctr n c \ A') ∪ S'.image mate ↔ (v ∈ ctr n c ∧ v ∉ A') ∨ mate v ∈ S' := by
    intro v; simp [mem_image_mate hn]
  have hTile : ∀ W : Finset (Fin n), Tile c (univ \ W) ↔ ∀ v, v ∉ W → c ≤ v.val ∧ mate v ∉ W := by
    intro W; simp [Tile]
  have F : ∀ v : Fin n, (v ∈ A → v ∈ ctr n c) ∧ (v ∈ A' → v ∈ ctr n c) ∧
      (v ∈ S → v ∈ rim n c r) ∧ (v ∈ S' → v ∈ rim n c r) ∧ (v ∈ ctr n c → v ∉ rim n c r) ∧
      (mate v ∈ rim n c r ↔ v ∈ rim n c r) ∧ (mate v ∈ ctr n c ↔ v ∈ ctr n c) ∧
      (v ∉ ctr n c ↔ c ≤ v.val) ∧ (v.val % 2 = 0 ↔ ¬ (mate v).val % 2 = 0) := by
    intro v
    refine ⟨fun h => hA h, fun h => hA' h, fun h => hS h, fun h => hS' h, ?_,
      mate_mem_rim hn hc hr, mate_mem_ctr hn hc, ?_, ?_⟩
    · intro h1 h2; rw [mem_ctr] at h1; rw [mem_rim] at h2; omega
    · rw [mem_ctr]; omega
    · rw [mate_val hn]; split_ifs <;> omega
  have cr : ∀ v : Fin n, v ∈ ctr n c → v ∉ rim n c r := fun v => (F v).2.2.2.2.1
  have mr : ∀ v : Fin n, mate v ∈ rim n c r ↔ v ∈ rim n c r := fun v => (F v).2.2.2.2.2.1
  have mc : ∀ v : Fin n, mate v ∈ ctr n c ↔ v ∈ ctr n c := fun v => (F v).2.2.2.2.2.2.1
  have nc : ∀ v : Fin n, v ∉ ctr n c ↔ c ≤ v.val := fun v => (F v).2.2.2.2.2.2.2.1
  have par : ∀ v : Fin n, v.val % 2 = 0 ↔ ¬ (mate v).val % 2 = 0 :=
    fun v => (F v).2.2.2.2.2.2.2.2
  rw [Finset.disjoint_left, hTile, Finset.disjoint_left]
  simp only [mem_union, memJ, sing, rep, Finset.ext_iff, mem_filter]
  constructor
  · rintro ⟨hd, ht⟩
    refine ⟨fun v => ?_, fun v => ?_, fun {v} => ?_⟩
    · constructor
      · intro hv; by_contra h; exact hd (Or.inl hv) (Or.inl ⟨hA hv, h⟩)
      · intro hv; by_contra h
        have hvc := hA' hv
        have := (ht v ?_).1
        · exact (nc v).mpr this hvc
        · rintro ((ha | hs') | (⟨_, hna⟩ | hm))
          · exact h ha
          · exact cr v hvc (hS hs')
          · exact hna hv
          · exact cr v hvc ((mr v).mp (hS' hm))
    · constructor
      · rintro ⟨hvS, hmS⟩
        have hvr := hS hvS
        have hvS' : v ∈ S' := by
          by_contra hvS'
          have := (ht (mate v) ?_).2
          · rw [mm] at this; exact this (Or.inl (Or.inr hvS))
          · rintro ((ha | hs') | (⟨hmc, _⟩ | hmm))
            · exact cr v ((mc v).mp (hA ha)) hvr
            · exact hmS hs'
            · exact cr v ((mc v).mp hmc) hvr
            · rw [mm] at hmm; exact hvS' hmm
        exact ⟨hvS', fun hmS' => hd (Or.inr hvS) (Or.inr hmS')⟩
      · rintro ⟨hvS', hmS'⟩
        have hvr := hS' hvS'
        have hvS : v ∈ S := by
          by_contra hvS
          have := (ht v ?_).2
          · apply this; right; right; rw [mm]; exact hvS'
          · rintro ((ha | hs') | (⟨hc', _⟩ | hm))
            · exact cr v (hA ha) hvr
            · exact hvS hs'
            · exact cr v hc' hvr
            · exact hmS' hm
        exact ⟨hvS, fun hmS => hd (a := mate v) (Or.inr hmS) (Or.inr (by rw [mm]; exact hvS'))⟩
    · rintro ⟨hvS, -, -⟩ ⟨-, -, hmS'⟩
      exact hd (Or.inr hvS) (Or.inr hmS')
  · rintro ⟨hAA, hs, hrep⟩
    obtain rfl : A = A' := Finset.ext hAA
    refine ⟨fun {v} hvI hvJ => ?_, fun v hv => ?_⟩
    · rcases hvI with hvA | hvS
      · have hvc := hA hvA
        rcases hvJ with ⟨_, hnA⟩ | hm
        · exact hnA hvA
        · exact cr v hvc ((mr v).mp (hS' hm))
      · have hvr := hS hvS
        rcases hvJ with ⟨hc', _⟩ | hm
        · exact cr v hc' hvr
        by_cases hmS : mate v ∈ S
        · by_cases hvS' : v ∈ S'
          · by_cases hpar : v.val % 2 = 0
            · exact hrep ⟨hvS, hpar, hmS⟩ ⟨hvS', hpar, hm⟩
            · have hp' : (mate v).val % 2 = 0 := by
                by_contra h; exact hpar ((par v).mpr h)
              exact hrep (a := mate v) ⟨hmS, hp', by rw [mm]; exact hvS⟩
                ⟨hm, hp', by rw [mm]; exact hvS'⟩
          · have := (hs (mate v)).mpr ⟨hm, by rw [mm]; exact hvS'⟩
            rw [mm] at this; exact this.2 hvS
        · exact ((hs v).mp ⟨hvS, hmS⟩).2 hm
    · have hvI : ¬(v ∈ A ∨ v ∈ S) := fun h => hv (Or.inl h)
      have hvJ : ¬((v ∈ ctr n c ∧ v ∉ A) ∨ mate v ∈ S') := fun h => hv (Or.inr h)
      have hvc : v ∉ ctr n c := fun h => hvJ (Or.inl ⟨h, fun ha => hvI (Or.inl ha)⟩)
      refine ⟨(nc v).mp hvc, ?_⟩
      rintro ((hmA | hmS) | (⟨hmc, _⟩ | hmm))
      · exact hvc ((mc v).mp (hA hmA))
      · have := (hs (mate v)).mp ⟨hmS, by rw [mm]; exact fun h => hvI (Or.inr h)⟩
        exact hvJ (Or.inr this.1)
      · exact hvc ((mc v).mp hmc)
      · rw [mm] at hmm
        have := (hs v).mpr ⟨hmm, fun h => hvJ (Or.inr h)⟩
        exact hvI (Or.inr this.1)

end RimComb

/-! ### Signs, deletions and the block structure -/

section Blocks

variable {n c r : ℕ}

lemma ctr_rim_disjoint {v : Fin n} (h1 : v ∈ ctr n c) (h2 : v ∈ rim n c r) : False := by
  rw [mem_ctr] at h1; rw [mem_rim] at h2; omega

/-- **The sign of an entry depends only on the block.**  Full pairs contribute an even number of
inversions, so `(-1)^{inv(I, J')}` equals `(-1)^{inv(A ∪ sing S, (C \ A) ∪ σ(sing S))}`. -/
theorem inv_entry {K : Type*} [Field K] (hn : Even n) {A S S' : Finset (Fin n)}
    (hA : A ⊆ ctr n c) (hS : S ⊆ rim n c r) (hS' : S' ⊆ rim n c r) (hsing : sing S = sing S')
    (hd : Disjoint (A ∪ S) ((ctr n c \ A) ∪ S'.image mate)) :
    (-1 : K) ^ inv (A ∪ S) ((ctr n c \ A) ∪ S'.image mate) =
      (-1) ^ inv (A ∪ sing S) ((ctr n c \ A) ∪ (sing S).image mate) := by
  have eI : A ∪ S = (A ∪ sing S) ∪ full S := by
    conv_lhs => rw [sing_union_full S]
    rw [union_assoc]
  have eJ : (ctr n c \ A) ∪ S'.image mate = ((ctr n c \ A) ∪ (sing S).image mate) ∪ full S' := by
    rw [image_mate_eq hn S', ← hsing, union_assoc]
  rw [eI, eJ] at hd ⊢
  have dI : Disjoint (A ∪ sing S) (full S) := by
    refine disjoint_union_left.mpr ⟨?_, disjoint_sing_full S⟩
    rw [Finset.disjoint_left]; intro v hvA hvF
    exact ctr_rim_disjoint (hA hvA) (hS (mem_filter.mp hvF).1)
  have dJ : Disjoint ((ctr n c \ A) ∪ (sing S).image mate) (full S') := by
    refine disjoint_union_left.mpr ⟨?_, ?_⟩
    · rw [Finset.disjoint_left]; intro v hvA hvF
      exact ctr_rim_disjoint (mem_sdiff.mp hvA).1 (hS' (mem_filter.mp hvF).1)
    · rw [Finset.disjoint_left]; intro v hv hvF
      rw [mem_image_mate hn, hsing] at hv
      have := (mem_filter.mp hv).2
      rw [mate_mate hn] at this
      exact this (mem_filter.mp hvF).1
  rw [inv_union_left _ _ _ dI, inv_union_right _ _ _ dJ, inv_union_right _ _ _ dJ]
  have e1 := even_inv_closed_right hn (full_closed hn (S := S'))
    ((hd.mono_left subset_union_left).mono_right subset_union_right)
  have e2 := even_inv_closed_left hn (full_closed hn (S := S))
    ((hd.mono_left subset_union_right).mono_right subset_union_left).symm
  have e3 := even_inv_closed_right hn (full_closed hn (S := S'))
    ((hd.mono_left subset_union_right).mono_right subset_union_right)
  rw [pow_add, pow_add, pow_add, e1.neg_one_pow, e2.neg_one_pow, e3.neg_one_pow]
  ring

/-- The pairs of `R \ E`, as a deletion set. -/
def del (R E : Finset (Fin n)) : Finset (Fin n) := (R \ E) ∪ (R \ E).image mate

lemma del_closed (hn : Even n) (R E : Finset (Fin n)) : ∀ v ∈ del R E, mate v ∈ del R E := by
  intro v hv
  simp only [del, mem_union, mem_image_mate hn, mate_mate hn] at hv ⊢
  tauto

lemma del_subset (hn : Even n) (S E : Finset (Fin n)) : del (rep S) E ⊆ S := by
  intro v hv
  simp only [del, mem_union, mem_image_mate hn, mem_sdiff, rep, mem_filter] at hv
  rcases hv with h | h
  · exact h.1.1
  · have := h.1.2.2; rwa [mate_mate hn] at this

lemma rep_sdiff_del (hn : Even n) {S E : Finset (Fin n)} (hE : E ⊆ rep S) :
    rep (S \ del (rep S) E) = E := by
  rw [rep_sdiff hn (del_closed hn _ _)]
  ext v
  simp only [mem_sdiff, del, mem_union, mem_image_mate hn, not_or]
  constructor
  · rintro ⟨hv, h1, _⟩; by_contra h; exact h1 ⟨hv, h⟩
  · intro hv
    refine ⟨hE hv, fun h => h.2 hv, fun h => ?_⟩
    have h1 := (mem_filter.mp (hE hv)).2.1
    have h2 := (mem_filter.mp h.1).2.1
    rw [mate_val hn, ite_eq_left h1] at h2
    omega

end Blocks

/-! ### The test matrix -/

section Main

variable {K : Type*} [Field K] {n c r : ℕ}

lemma hasPM_sub {G : Finset (Edge n)} {S : Finset (Fin n)} (h : HasPM G S) :
    ∃ M, IsPM S M ∧ M ⊆ gp G := by
  obtain ⟨M, hM, hG⟩ := h
  refine ⟨M, mem_pms.mp hM, fun e he => ?_⟩
  obtain ⟨h, he'⟩ := hG e he
  exact (mem_gp h).mpr he'

lemma admissible_pm (hc : Even c) {G₁ G₂ : Finset (Edge n)} {A S : Finset (Fin n)}
    (h : Admissible G₁ G₂ c r A S) :
    (∃ M, IsPM (A ∪ S) M ∧ M ⊆ gp G₁) ∧
      (∃ M, IsPM ((ctr n c \ A) ∪ S.image mate) M ∧ M ⊆ gp G₂) := by
  have := h.2.2 ∅ (empty_subset _) (by simp)
  rw [sdiff_empty, image_rimSwap hc h.2.1] at this
  exact ⟨hasPM_sub this.1, hasPM_sub this.2⟩

lemma mon_add_eq {ι κ : Type*} [DecidableEq ι] (c : ι → κ) (T₁ T₂ : Finset ι) :
    mon c T₁ ∅ + mon c ∅ T₂ = mon c T₁ T₂ := by
  simp [mon]

lemma mon_support_inl {ι κ : Type*} [DecidableEq ι] [DecidableEq κ] (c : ι → κ) (T : Finset ι) :
    ↑(mon c T ∅).support ⊆ Set.range (Sum.inl : κ → κ ⊕ κ) := by
  intro v hv
  rcases v with a | b
  · exact ⟨a, rfl⟩
  · exfalso
    simp [mon] at hv

lemma mon_support_inr {ι κ : Type*} [DecidableEq ι] [DecidableEq κ] (c : ι → κ) (T : Finset ι) :
    ↑(mon c ∅ T).support ⊆ (Set.range (Sum.inl : κ → κ ⊕ κ))ᶜ := by
  intro v hv
  rcases v with a | b
  · exfalso
    simp [mon] at hv
  · rintro ⟨x, hx⟩; exact Sum.inl_ne_inr hx

variable (𝒜 : Finset (Finset (Fin n) × Finset (Fin n)))

/-- The block disjointness matrix: `1` iff same block (`A` and singletons) and disjoint full
pairs. -/
noncomputable def Nmat : Matrix 𝒜 𝒜 K := Matrix.of fun p q =>
  if (p.1.1 = q.1.1 ∧ sing p.1.2 = sing q.1.2) ∧ Disjoint (rep p.1.2) (rep q.1.2) then 1 else 0

/-- The block inclusion matrix. -/
noncomputable def Lmat : Matrix 𝒜 𝒜 K := Matrix.of fun p t =>
  if (t.1.1 = p.1.1 ∧ sing t.1.2 = sing p.1.2) ∧ rep t.1.2 ⊆ rep p.1.2 then 1 else 0

lemma idx_eq (hn : Even n) {p t : 𝒜} (h1 : t.1.1 = p.1.1) (h2 : sing t.1.2 = sing p.1.2)
    (h3 : rep t.1.2 = rep p.1.2) : t = p :=
  Subtype.ext (Prod.ext h1 (eq_of_sing_rep hn h2 h3))

/-- The inclusion matrix is unitriangular (ordered by the number of full pairs). -/
theorem det_Lmat (hn : Even n) : (Lmat (K := K) 𝒜).det = 1 := by
  classical
  have hbt : (Lmat (K := K) 𝒜).BlockTriangular
      (fun p => OrderDual.toDual (rep p.1.2).card) := by
    intro i j hij
    rw [OrderDual.toDual_lt_toDual] at hij
    simp only [Lmat, Matrix.of_apply]
    rw [ite_eq_right]
    rintro ⟨_, hsub⟩
    exact absurd (card_le_card hsub) (not_le.mpr hij)
  rw [hbt.det]
  refine prod_eq_one fun k _ => ?_
  have : (Lmat (K := K) 𝒜).toSquareBlock (fun p => OrderDual.toDual (rep p.1.2).card) k = 1 := by
    ext i j
    rw [Matrix.toSquareBlock_def, Matrix.of_apply, Matrix.one_apply]
    simp only [Lmat, Matrix.of_apply]
    by_cases hij : i = j
    · subst hij; simp
    · rw [ite_eq_right hij, ite_eq_right]
      rintro ⟨⟨h1, h2⟩, h3⟩
      apply hij
      have hc : (rep i.1.1.2).card = (rep j.1.1.2).card :=
        OrderDual.toDual.injective (i.2.trans j.2.symm)
      exact (Subtype.ext (idx_eq 𝒜 hn h1 h2 (eq_of_subset_of_card_le h3 hc.le))).symm
  rw [this, Matrix.det_one]

/-- **Factorization of each block.**  On a deletion-closed family,
`[X ∩ Y = ∅] = ∑_T [T ⊆ X] (-1)^{|T|} [T ⊆ Y]` (sum over the block), i.e. `N = L D Lᵀ`. -/
theorem Nmat_eq (hn : Even n)
    (hcl : ∀ p ∈ 𝒜, ∀ P ⊆ p.2, (∀ v ∈ P, mate v ∈ P) → (p.1, p.2 \ P) ∈ 𝒜) :
    Nmat (K := K) 𝒜 = Lmat 𝒜 * Matrix.diagonal (fun t : 𝒜 => (-1 : K) ^ (rep t.1.2).card) *
      Matrix.transpose (Lmat 𝒜) := by
  classical
  ext p q
  rw [Matrix.mul_apply]
  simp only [Matrix.mul_diagonal, Matrix.transpose_apply]
  by_cases hg : p.1.1 = q.1.1 ∧ sing p.1.2 = sing q.1.2
  · have key : ∀ t : 𝒜, Lmat (K := K) 𝒜 p t * (-1) ^ (rep t.1.2).card * Lmat 𝒜 q t =
        if (t.1.1 = p.1.1 ∧ sing t.1.2 = sing p.1.2) ∧ rep t.1.2 ⊆ rep p.1.2 ∩ rep q.1.2 then
          (-1) ^ (rep t.1.2).card else 0 := by
      intro t
      simp only [Lmat, Matrix.of_apply, ← hg.1, ← hg.2]
      by_cases ha : t.1.1 = p.1.1 ∧ sing t.1.2 = sing p.1.2 <;>
        by_cases hb : rep t.1.2 ⊆ rep p.1.2 <;> by_cases hc : rep t.1.2 ⊆ rep q.1.2 <;>
        simp [ha, hb, hc, subset_inter_iff]
    rw [sum_congr rfl fun t _ => key t, ← sum_filter]
    rw [sum_nbij' (fun t : 𝒜 => rep t.1.2)
      (fun E : Finset (Fin n) => (⟨(p.1.1, p.1.2 \ del (rep p.1.2) E),
        hcl p.1 p.2 _ (del_subset hn _ _) (del_closed hn _ _)⟩ : 𝒜)) ?_ ?_ ?_ ?_ (fun _ _ => rfl)
      (t := (rep p.1.2 ∩ rep q.1.2).powerset) (g := fun E => (-1 : K) ^ E.card)]
    · have := congrArg (Int.cast : ℤ → K)
        (Finset.sum_powerset_neg_one_pow_card (x := rep p.1.2 ∩ rep q.1.2))
      push_cast at this
      rw [this, Nmat, Matrix.of_apply]
      refine if_congr ?_ rfl rfl
      rw [disjoint_iff_inter_eq_empty]
      exact ⟨fun h => h.2, fun h => ⟨hg, h⟩⟩
    · intro t ht
      rw [mem_filter] at ht
      exact mem_powerset.mpr ht.2.2
    · intro E hE
      rw [mem_powerset] at hE
      rw [mem_filter]
      refine ⟨mem_univ _, ⟨rfl, sing_sdiff hn (del_subset hn _ _) (del_closed hn _ _)⟩, ?_⟩
      show rep (p.1.2 \ del (rep p.1.2) E) ⊆ _
      rw [rep_sdiff_del hn (hE.trans inter_subset_left)]
      exact hE
    · intro t ht
      rw [mem_filter] at ht
      obtain ⟨_, ⟨h1, h2⟩, h3⟩ := ht
      refine idx_eq 𝒜 hn h1.symm ?_ ?_
      · show sing (p.1.2 \ del (rep p.1.2) (rep t.1.2)) = _
        rw [sing_sdiff hn (del_subset hn _ _) (del_closed hn _ _), h2]
      · exact rep_sdiff_del hn (h3.trans inter_subset_left)
    · intro E hE
      exact rep_sdiff_del hn ((mem_powerset.mp hE).trans inter_subset_left)
  · rw [Nmat, Matrix.of_apply, ite_eq_right (fun h => hg h.1)]
    symm
    refine sum_eq_zero fun t _ => ?_
    simp only [Lmat, Matrix.of_apply]
    by_cases h1 : (t.1.1 = p.1.1 ∧ sing t.1.2 = sing p.1.2) ∧ rep t.1.2 ⊆ rep p.1.2
    · by_cases h2 : (t.1.1 = q.1.1 ∧ sing t.1.2 = sing q.1.2) ∧ rep t.1.2 ⊆ rep q.1.2
      · exact absurd ⟨h1.1.1.symm.trans h2.1.1, h1.1.2.symm.trans h2.1.2⟩ hg
      · simp [h2]
    · simp [h1]

theorem det_Nmat_ne_zero (hn : Even n)
    (hcl : ∀ p ∈ 𝒜, ∀ P ⊆ p.2, (∀ v ∈ P, mate v ∈ P) → (p.1, p.2 \ P) ∈ 𝒜) :
    (Nmat (K := K) 𝒜).det ≠ 0 := by
  rw [Nmat_eq 𝒜 hn hcl, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, det_Lmat 𝒜 hn,
    Matrix.det_diagonal, one_mul, mul_one]
  exact prod_ne_zero_iff.mpr fun t _ => pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)

end Main

/-! ### Lemma `le:rim` -/

section Rim

variable {K : Type*} [Field K] {n c r : ℕ}

/-- **Lemma `le:rim` for deletion-closed families.**  If `𝒜` is a family of admissible indices
closed under deleting whole rim pairs, then `|𝒜| ≤ w` whenever `R_{Pf}(U₁, U₂) ≤ w` for the
coordinate spaces of `G₁, G₂`.  The test minor uses the shift on the rim and tail pairs and the
unit vectors of `G₁` and `G₂`. -/
theorem card_le_of_closed (hn : Even n) (hc : Even c) (hr : Even r) {G₁ G₂ : Finset (Edge n)}
    {w : ℕ} (𝒜 : Finset (Finset (Fin n) × Finset (Fin n)))
    (hadm : ∀ p ∈ 𝒜, Admissible G₁ G₂ c r p.1 p.2)
    (hcl : ∀ p ∈ 𝒜, ∀ P ⊆ p.2, (∀ v ∈ P, mate v ∈ P) → (p.1, p.2 \ P) ∈ 𝒜)
    (h : CutLE (pfPoly K n) (coordSpace G₁) (coordSpace G₂) w) : 𝒜.card ≤ w := by
  classical
  choose M₁ hM₁ hg₁ using fun p : 𝒜 => (admissible_pm hc (hadm p.1 p.2)).1
  choose M₂ hM₂ hg₂ using fun p : 𝒜 => (admissible_pm hc (hadm p.1 p.2)).2
  have hsep := h (shiftVec c) _ _ (unitFam G₁) (unitFam G₂) (unitFam_mem G₁) (unitFam_mem G₂)
  set a : 𝒜 → K := fun p => (-1) ^ crossings (M₁ p) *
    (-1) ^ inv (p.1.1 ∪ sing p.1.2) ((ctr n c \ p.1.1) ∪ (sing p.1.2).image mate) with ha
  set b : 𝒜 → K := fun q => (-1) ^ crossings (M₂ q) with hb
  have hentry : (Matrix.of fun p q : 𝒜 =>
      (restr (pfPoly K n) (shiftVec c) (unitFam G₁) (unitFam G₂)).coeff
        (mon (pairIdx n) (M₁ p) ∅ + mon (pairIdx n) ∅ (M₂ q))) =
      Matrix.of fun p q => b q * (Matrix.of fun p q => a p * Nmat (K := K) 𝒜 p q) p q := by
    ext p q
    simp only [Matrix.of_apply]
    rw [mon_add_eq, coeff_restr hn c G₁ G₂ (hM₁ p) (hM₂ q) (hg₁ p) (hg₂ q)]
    have hp := hadm p.1 p.2
    have hq := hadm q.1 q.2
    have hiff := supp_iff hn hc hr hp.1 hq.1 hp.2.1 hq.2.1
    simp only [Nmat, Matrix.of_apply]
    by_cases hcond : (p.1.1 = q.1.1 ∧ sing p.1.2 = sing q.1.2) ∧
        Disjoint (rep p.1.2) (rep q.1.2)
    · have hd := hiff.mpr ⟨hcond.1.1, hcond.1.2, hcond.2⟩
      rw [ite_eq_left hd, ite_eq_left hcond]
      have hA := hcond.1.1
      rw [← hA] at hd ⊢
      rw [inv_entry hn hp.1 hp.2.1 hq.2.1 hcond.1.2 hd.1, ha, hb]
      ring
    · rw [ite_eq_right (fun h => hcond ⟨⟨(hiff.mp h).1, (hiff.mp h).2.1⟩, (hiff.mp h).2.2⟩),
        ite_eq_right hcond]
      ring
  have hN := det_Nmat_ne_zero (K := K) 𝒜 hn hcl
  have := Sep.card_le_of_testMinor hsep (fun p => mon (pairIdx n) (M₁ p) ∅)
    (fun q => mon (pairIdx n) ∅ (M₂ q)) (fun p => mon_support_inl _ _)
    (fun q => mon_support_inr _ _) (by
      rw [hentry, Matrix.det_mul_row, Matrix.det_mul_column]
      refine mul_ne_zero ?_ (mul_ne_zero ?_ hN)
      · exact prod_ne_zero_iff.mpr fun t _ => by
          rw [hb]; exact pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)
      · exact prod_ne_zero_iff.mpr fun t _ => by
          rw [ha]
          exact mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))
            (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)))
  simpa using this

lemma even_n_of (hc : Even c) (hr : Even r) (hm : c + r ≤ n) (htail : Even (n - (c + r))) :
    Even n := by
  have : n = (c + r) + (n - (c + r)) := by omega
  rw [this]; exact (hc.add hr).add htail

/-- Deleting whole rim pairs preserves admissibility. -/
lemma admissible_sdiff (hc : Even c) {G₁ G₂ : Finset (Edge n)} {A S P : Finset (Fin n)}
    (h : Admissible G₁ G₂ c r A S) (hP : P ⊆ S) (hPc : ∀ v ∈ P, mate v ∈ P) :
    Admissible G₁ G₂ c r A (S \ P) := by
  refine ⟨h.1, sdiff_subset.trans h.2.1, fun P' hP' hP'c => ?_⟩
  rw [sdiff_sdiff_left]
  refine h.2.2 (P ∪ P') (union_subset hP (hP'.trans sdiff_subset)) fun v hv => ?_
  rcases mem_union.mp hv with hv | hv
  · rw [rimSwap_eq_mate hc (h.2.1 (hP hv))]; exact mem_union_left _ (hPc v hv)
  · exact mem_union_right _ (hP'c v hv)

/-- **Lemma `le:rim`.**  For even `c, r` with `c + r ≤ n` and an even tail, and any finite family
`𝒜` of admissible indices `(A, S)`, the cut rank of the Pfaffian across the coordinate spaces of
`G₁, G₂` is at least `|𝒜|`, over any field.  (The family is first enlarged to its deletion
closure, which consists of admissible indices since admissibility is deletion-closed.) -/
theorem card_le_of_admissible {K : Type*} [Field K] {n c r w : ℕ} (hc : Even c) (hr : Even r)
    (hm : c + r ≤ n) (htail : Even (n - (c + r))) {G₁ G₂ : Finset (Edge n)}
    (𝒜 : Finset (Finset (Fin n) × Finset (Fin n))) (h𝒜 : ∀ p ∈ 𝒜, Admissible G₁ G₂ c r p.1 p.2)
    (h : CutLE (pfPoly K n) (coordSpace G₁) (coordSpace G₂) w) : 𝒜.card ≤ w := by
  classical
  have hn := even_n_of hc hr hm htail
  set 𝒜' := 𝒜.biUnion fun p => ((p.2.powerset.filter fun P => ∀ v ∈ P, mate v ∈ P)).image
    fun P => (p.1, p.2 \ P) with h𝒜'
  have mem𝒜' : ∀ q, q ∈ 𝒜' ↔ ∃ p ∈ 𝒜, ∃ P ⊆ p.2, (∀ v ∈ P, mate v ∈ P) ∧ q = (p.1, p.2 \ P) := by
    intro q
    simp only [h𝒜', mem_biUnion, mem_image, mem_filter, mem_powerset]
    constructor
    · rintro ⟨p, hp, P, ⟨hP, hPc⟩, rfl⟩; exact ⟨p, hp, P, hP, hPc, rfl⟩
    · rintro ⟨p, hp, P, hP, hPc, rfl⟩; exact ⟨p, hp, P, ⟨hP, hPc⟩, rfl⟩
  have hsub : 𝒜 ⊆ 𝒜' := fun p hp =>
    (mem𝒜' p).mpr ⟨p, hp, ∅, empty_subset _, by simp, by simp⟩
  refine (card_le_card hsub).trans (card_le_of_closed hn hc hr 𝒜' ?_ ?_ h)
  · intro q hq
    obtain ⟨p, hp, P, hP, hPc, rfl⟩ := (mem𝒜' q).mp hq
    exact admissible_sdiff hc (h𝒜 p hp) hP hPc
  · intro q hq P' hP' hP'c
    obtain ⟨p, hp, P, hP, hPc, rfl⟩ := (mem𝒜' q).mp hq
    refine (mem𝒜' _).mpr ⟨p, hp, P ∪ P', union_subset hP (hP'.trans sdiff_subset), ?_, ?_⟩
    · intro v hv
      rcases mem_union.mp hv with hv | hv
      · exact mem_union_left _ (hPc v hv)
      · exact mem_union_right _ (hP'c v hv)
    · simp only [sdiff_sdiff_left]

open Classical in
/-- **Lemma `le:rim`, counting form.**  The number of admissible indices `(A, S)` with
`A ⊆ C` and `S ⊆ D` is at most any `w` with `R_{Pf}(U₁, U₂) ≤ w`. -/
theorem card_admissible_le {K : Type*} [Field K] {n c r w : ℕ} (hc : Even c) (hr : Even r)
    (hm : c + r ≤ n) (htail : Even (n - (c + r))) {G₁ G₂ : Finset (Edge n)}
    (h : CutLE (pfPoly K n) (coordSpace G₁) (coordSpace G₂) w) :
    (((ctr n c).powerset ×ˢ (rim n c r).powerset).filter
      fun p => Admissible G₁ G₂ c r p.1 p.2).card ≤ w :=
  card_le_of_admissible hc hr hm htail _ (fun _ hp => (mem_filter.mp hp).2) h

end Rim

end DetOrbit
