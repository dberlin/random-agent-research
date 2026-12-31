module

public import ImplicitRecovery
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Vandermonde
public import Mathlib.LinearAlgebra.Projection

@[expose] public section

/-!
# Theorem 8, sharpness converse: shared machinery

Both halves of the converse construction put a base matrix on index sets that are
*fibred* over the base coordinates: a word of the base space is spread over the fibres,
each coordinate of the base being repeated as often as the fibre of that coordinate is
large (and rescaled by a nonvanishing weight). This file proves

* `hammingNorm_spreadMap`: the weight of a spread word is the sum of the fibre sizes over
  the support of the base word;
* `exactDistance_map`: if the base space has minimum support size `#B`, has a word
  supported exactly on `B`, and the fibres have size at most `m`, size exactly `m` outside
  `B` and total size `D` over `B`, then the spread space has minimum weight exactly `D`
  (this is the puncturing step of the paper: deleting coordinates inside the `r + 1`
  chosen blocks lowers the distance by exactly the number deleted);
* `exists_supp_eq`: a space of dimension `k` in dimension `n` with minimum weight `≥ #Y`
  has a word supported exactly on `Y` whenever `n < k + #Y` (dimension count);
* transport of the statement along reindexings, used to move the construction from its
  natural index types to `Fin s` and `Fin v`.
-/


namespace ThresholdCounting.RecoverConverse

open Finset Matrix Module Submodule ThresholdCounting.ImplicitRecovery

variable {β ι κ : Type} [Fintype β] [DecidableEq β] [Fintype ι] [DecidableEq ι]
  [Fintype κ] [DecidableEq κ]

/-- The exact minimum weight of the nonzero words of `U`: no nonzero word is shorter than
`D`, and some word has weight exactly `D`. Stated with `DistanceAbove` so that it is
literally the hypothesis format of Theorem 8. -/
def ExactDistance (U : Submodule ℚ (ι → ℚ)) (D : ℕ) : Prop :=
  DistanceAbove U (D - 1) ∧ ∃ x ∈ U, x ≠ 0 ∧ hammingNorm x = D

/-- The support of a vector. -/
def supp (z : β → ℚ) : Finset β := {b | z b ≠ 0}

omit [DecidableEq β] in
@[simp] lemma mem_supp {z : β → ℚ} {b : β} : b ∈ supp z ↔ z b ≠ 0 := by
  simp [supp]

omit [DecidableEq β] in
@[simp] lemma card_supp (z : β → ℚ) : (supp z).card = hammingNorm z := rfl

/-- The fibre of `ρ` over a base coordinate. -/
def fibre (ρ : ι → β) (b : β) : Finset ι := {i | ρ i = b}

omit [Fintype β] [DecidableEq ι] in
@[simp] lemma mem_fibre {ρ : ι → β} {b : β} {i : ι} : i ∈ fibre ρ b ↔ ρ i = b := by
  simp [fibre]

/-- Spread a base word over the fibres of `ρ`, rescaling coordinatewise by `w`. -/
def spreadMap (ρ : ι → β) (w : ι → ℚ) : (β → ℚ) →ₗ[ℚ] (ι → ℚ) where
  toFun z := fun i => w i * z (ρ i)
  map_add' x y := by funext i; simp [mul_add]
  map_smul' c x := by funext i; simp [smul_eq_mul]; ring

omit [Fintype β] [DecidableEq β] [Fintype ι] [DecidableEq ι] in
@[simp] lemma spreadMap_apply (ρ : ι → β) (w : ι → ℚ) (z : β → ℚ) (i : ι) :
    spreadMap ρ w z i = w i * z (ρ i) := rfl

omit [DecidableEq ι] in
/-- The weight of a spread word is the total fibre size over the support. -/
theorem hammingNorm_spreadMap {ρ : ι → β} {w : ι → ℚ} (hw : ∀ i, w i ≠ 0) (z : β → ℚ) :
    hammingNorm (spreadMap ρ w z) = ∑ b ∈ supp z, (fibre ρ b).card := by
  have hfilter : ({i | spreadMap ρ w z i ≠ 0} : Finset ι) = ({i | z (ρ i) ≠ 0} : Finset ι) := by
    ext i
    simp [hw i]
  have hmem : ∀ i ∈ ({i : ι | z (ρ i) ≠ 0} : Finset ι), ρ i ∈ supp z := by
    intro i hi
    simp only [mem_filter, mem_univ, true_and] at hi
    simpa using hi
  have hfib := Finset.card_eq_sum_card_fiberwise hmem
  have hcard : hammingNorm (spreadMap ρ w z) = ({i : ι | z (ρ i) ≠ 0} : Finset ι).card := by
    rw [← hfilter]; rfl
  rw [hcard, hfib]
  refine Finset.sum_congr rfl fun b hb => ?_
  congr 1
  ext i
  simp only [mem_filter, mem_univ, true_and, mem_fibre]
  refine ⟨fun h => h.2, fun h => ?_⟩
  subst h
  exact ⟨by simpa using (mem_supp.mp hb), rfl⟩

omit [Fintype β] in
private lemma sum_sdiff_inter (s t : Finset β) (k : β → ℕ) :
    ∑ b ∈ s \ t, k b + ∑ b ∈ s ∩ t, k b = ∑ b ∈ s, k b := by
  rw [← Finset.sum_union (Finset.disjoint_sdiff_inter s t), Finset.sdiff_union_inter]

omit [Fintype β] in
/-- The combinatorial heart of the puncturing step: the fibre total over any set at least
as large as `B` is at least the fibre total over `B`. -/
theorem le_sum_fibre_card {B T : Finset β} {k : β → ℕ} {m D : ℕ}
    (hcard : B.card ≤ T.card) (hk : ∀ b, k b ≤ m) (hout : ∀ b ∉ B, k b = m)
    (hsum : ∑ b ∈ B, k b = D) : D ≤ ∑ b ∈ T, k b := by
  have hsplitT := sum_sdiff_inter T B k
  have hsplitB := sum_sdiff_inter B T k
  have hinter : T ∩ B = B ∩ T := Finset.inter_comm _ _
  rw [hinter] at hsplitT
  have hdiffT : ∑ b ∈ T \ B, k b = m * (T \ B).card := by
    rw [Finset.sum_congr rfl (fun b hb => hout b (Finset.mem_sdiff.mp hb).2)]
    simp [Finset.sum_const, mul_comm]
  have hdiffB : ∑ b ∈ B \ T, k b ≤ m * (B \ T).card := by
    calc ∑ b ∈ B \ T, k b ≤ ∑ _b ∈ B \ T, m := Finset.sum_le_sum fun b _ => hk b
      _ = m * (B \ T).card := by simp [Finset.sum_const, mul_comm]
  have hcards : (B \ T).card ≤ (T \ B).card := by
    have h1 := Finset.card_sdiff_add_card_inter B T
    have h2 := Finset.card_sdiff_add_card_inter T B
    rw [Finset.inter_comm] at h2
    omega
  have hmul : m * (B \ T).card ≤ m * (T \ B).card := Nat.mul_le_mul_left _ hcards
  omega

omit [DecidableEq ι] in
/-- The exact distance of a spread space. The hypotheses are exactly the paper's: the base
space has minimum support `#B`, a word supported exactly on `B`, fibres of size at most
`m`, of size exactly `m` outside `B`, and total size `D` on `B`. -/
theorem exactDistance_map {U : Submodule ℚ (β → ℚ)} {B : Finset β} {ρ : ι → β} {w : ι → ℚ}
    {m D : ℕ} (hw : ∀ i, w i ≠ 0)
    (hmin : ∀ z ∈ U, z ≠ 0 → B.card ≤ hammingNorm z)
    (hwit : ∃ z ∈ U, supp z = B)
    (hk : ∀ b, (fibre ρ b).card ≤ m) (hout : ∀ b ∉ B, (fibre ρ b).card = m)
    (hsum : ∑ b ∈ B, (fibre ρ b).card = D) (hD : 1 ≤ D) :
    ExactDistance (U.map (spreadMap ρ w)) D := by
  constructor
  · rintro x hx hxne
    obtain ⟨z, hzU, rfl⟩ := Submodule.mem_map.mp hx
    have hz : z ≠ 0 := by
      rintro rfl
      exact hxne (map_zero _)
    have hge := le_sum_fibre_card (B := B) (T := supp z) (k := fun b => (fibre ρ b).card)
      (by simpa using hmin z hzU hz) hk hout hsum
    rw [hammingNorm_spreadMap hw]
    omega
  · obtain ⟨z, hzU, hz⟩ := hwit
    have hval : hammingNorm (spreadMap ρ w z) = D := by
      rw [hammingNorm_spreadMap hw, hz, hsum]
    refine ⟨spreadMap ρ w z, Submodule.mem_map_of_mem hzU, ?_, hval⟩
    intro hzero
    rw [hzero, hammingNorm_zero] at hval
    omega

omit [Fintype β] [DecidableEq β] [Fintype ι] [DecidableEq ι] in
/-- A spread space has the dimension of its base space as soon as no nonzero base word is
killed. (After puncturing some fibres are empty, so `ρ` need not be onto; the minimum
weight of the spread space gives the hypothesis.) -/
theorem finrank_map_spreadMap {U : Submodule ℚ (β → ℚ)} {ρ : ι → β} {w : ι → ℚ}
    (hker : ∀ z ∈ U, spreadMap ρ w z = 0 → z = 0) :
    finrank ℚ (U.map (spreadMap ρ w)) = finrank ℚ U := by
  have hinj : Function.Injective ((spreadMap ρ w).comp U.subtype) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    rintro ⟨z, hzU⟩ hz
    exact Subtype.ext (hker z hzU hz)
  have hrange : LinearMap.range ((spreadMap ρ w).comp U.subtype) = U.map (spreadMap ρ w) := by
    rw [LinearMap.range_comp, Submodule.range_subtype]
  rw [← hrange, LinearMap.finrank_range_of_inj hinj]

omit [DecidableEq ι] in
/-- Under the hypotheses of `exactDistance_map`, no nonzero base word is killed. -/
theorem spreadMap_ne_zero {U : Submodule ℚ (β → ℚ)} {B : Finset β} {ρ : ι → β} {w : ι → ℚ}
    {m D : ℕ} (hw : ∀ i, w i ≠ 0)
    (hmin : ∀ z ∈ U, z ≠ 0 → B.card ≤ hammingNorm z)
    (hk : ∀ b, (fibre ρ b).card ≤ m) (hout : ∀ b ∉ B, (fibre ρ b).card = m)
    (hsum : ∑ b ∈ B, (fibre ρ b).card = D) (hD : 1 ≤ D) :
    ∀ z ∈ U, z ≠ 0 → spreadMap ρ w z ≠ 0 := by
  intro z hzU hz
  have hge := le_sum_fibre_card (B := B) (T := supp z) (k := fun b => (fibre ρ b).card)
    (by simpa using hmin z hzU hz) hk hout hsum
  rw [← hammingNorm_ne_zero_iff, hammingNorm_spreadMap hw]
  omega

/-- The coordinate subspace of a set of positions. -/
def coordSpan (Y : Finset β) : Submodule ℚ (β → ℚ) :=
  span ℚ (Set.range (fun a : {b // b ∈ Y} => (Pi.single (a : β) (1 : ℚ) : β → ℚ)))

theorem finrank_coordSpan (Y : Finset β) : finrank ℚ (coordSpan Y) = Y.card := by
  have hind : LinearIndependent ℚ (fun a : {b // b ∈ Y} => (Pi.single (a : β) (1 : ℚ) : β → ℚ)) := by
    have h := (Pi.basisFun ℚ β).linearIndependent.comp
      (fun a : {b // b ∈ Y} => (a : β)) Subtype.val_injective
    simpa [Function.comp_def] using h
  rw [coordSpan, finrank_span_eq_card hind, Fintype.card_coe]

omit [Fintype β] in
theorem coordSpan_eq_span_image (Y : Finset β) :
    coordSpan Y = span ℚ ((fun b => (Pi.single b (1 : ℚ) : β → ℚ)) '' ↑Y) := by
  rw [coordSpan]
  congr 1
  ext x
  constructor
  · rintro ⟨a, rfl⟩
    exact ⟨(a : β), a.2, rfl⟩
  · rintro ⟨b, hb, rfl⟩
    exact ⟨⟨b, hb⟩, rfl⟩

omit [Fintype β] in
theorem mem_coordSpan {Y : Finset β} {z : β → ℚ} : z ∈ coordSpan Y ↔ ∀ b, b ∉ Y → z b = 0 := by
  constructor
  · intro hz b hb
    induction hz using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨a, rfl⟩ := hx
      have hne : b ≠ (a : β) := by rintro rfl; exact hb a.2
      exact Pi.single_eq_of_ne (M := fun _ : β => ℚ) hne (1 : ℚ)
    | zero => rfl
    | add x y _ _ hx hy => simp [hx, hy]
    | smul c x _ hx => simp [hx]
  · intro hz
    have hsum : z = ∑ b ∈ Y, z b • (Pi.single b (1 : ℚ) : β → ℚ) := by
      funext b
      rw [Finset.sum_apply]
      by_cases hb : b ∈ Y
      · rw [Finset.sum_eq_single b]
        · simp
        · intro c _ hcb
          simp [Ne.symm hcb]
        · intro h; exact absurd hb h
      · rw [hz b hb]
        refine (Finset.sum_eq_zero fun c hc => ?_).symm
        have : b ≠ c := fun h => hb (h ▸ hc)
        simp [this]
    rw [hsum]
    refine Submodule.sum_mem _ fun b hb => Submodule.smul_mem _ _ ?_
    exact Submodule.subset_span ⟨⟨b, hb⟩, rfl⟩

theorem coordSpan_univ : coordSpan (Finset.univ : Finset β) = ⊤ := by
  rw [eq_top_iff]
  intro z _
  exact mem_coordSpan.mpr (fun b hb => absurd (Finset.mem_univ b) hb)

/-- Dimension count: a space whose nonzero words all have weight at least `#Y` and whose
dimension is large enough has a word supported exactly on `Y`. -/
theorem exists_supp_eq {U : Submodule ℚ (β → ℚ)} {Y : Finset β}
    (hdim : Fintype.card β < finrank ℚ U + Y.card)
    (hmin : ∀ z ∈ U, z ≠ 0 → Y.card ≤ hammingNorm z) :
    ∃ z ∈ U, supp z = Y := by
  set K : Submodule ℚ (β → ℚ) := coordSpan Y with hK
  have hKrank : finrank ℚ K = Y.card := finrank_coordSpan Y
  have hKmem : ∀ z ∈ K, ∀ b, b ∉ Y → z b = 0 := fun z hz => mem_coordSpan.mp hz
  have hsup : finrank ℚ ↥(U ⊔ K) ≤ Fintype.card β := by
    have h := Submodule.finrank_le (U ⊔ K)
    simpa [Module.finrank_pi] using h
  have hinf : 0 < finrank ℚ ↥(U ⊓ K) := by
    have h := Submodule.finrank_sup_add_finrank_inf_eq U K
    omega
  have hne : U ⊓ K ≠ ⊥ := by
    intro h
    rw [h] at hinf
    simp at hinf
  obtain ⟨z, hz, hz0⟩ := (Submodule.ne_bot_iff _).mp hne
  refine ⟨z, (Submodule.mem_inf.mp hz).1, ?_⟩
  refine Finset.eq_of_subset_of_card_le (fun b hb => ?_) ?_
  · by_contra hbY
    exact (mem_supp.mp hb) (hKmem z (Submodule.mem_inf.mp hz).2 b hbY)
  · simpa using hmin z (Submodule.mem_inf.mp hz).1 hz0

/-- If `U` has a word supported on every set of `q` positions and at most `q - 1`
positions are missing from `Q`, then the coordinate space of `Q` together with `U` spans
everything. This is what makes the punctured matrices still have rank `r`: the columns
that survive still generate the whole column space. -/
theorem coordSpan_sup_eq_top {U : Submodule ℚ (β → ℚ)} {Q : Finset β} {q : ℕ} (hq : 1 ≤ q)
    (hU : ∀ Y : Finset β, Y.card = q → ∃ z ∈ U, supp z = Y)
    (hQ : q ≤ Q.card + 1) : coordSpan Q ⊔ U = ⊤ := by
  classical
  rw [eq_top_iff]
  intro x _
  have hgen : ∀ a : β, (Pi.single a (1 : ℚ) : β → ℚ) ∈ coordSpan Q ⊔ U := by
    intro a
    by_cases ha : a ∈ Q
    · exact Submodule.mem_sup_left (Submodule.subset_span ⟨⟨a, ha⟩, rfl⟩)
    · have hcard : q ≤ (insert a Q).card := by
        have h1 : Q.card + Qᶜ.card = Fintype.card β := Finset.card_add_card_compl Q
        have h2 : (insert a Q).card = Q.card + 1 := Finset.card_insert_of_notMem ha
        have h3 : Qᶜ.card ≤ Fintype.card β := Finset.card_le_univ _
        omega
      obtain ⟨Y, hYsub, hYsup, hYcard⟩ :=
        Finset.exists_subsuperset_card_eq (s := ({a} : Finset β)) (t := insert a Q)
          (by simp) (by simpa using hq) hcard
      obtain ⟨z, hzU, hzsupp⟩ := hU Y hYcard
      have hza : z a ≠ 0 := by
        have : a ∈ Y := hYsub (Finset.mem_singleton_self a)
        rw [← hzsupp] at this
        exact mem_supp.mp this
      set z' : β → ℚ := fun b => if b ∈ Q then z b else 0 with hz'
      have hz'mem : z' ∈ coordSpan Q := mem_coordSpan.mpr (fun b hb => by simp [hz', hb])
      have hdiff : z - z' = z a • (Pi.single a (1 : ℚ) : β → ℚ) := by
        funext b
        by_cases hb : b ∈ Q
        · simp [hz', hb, show b ≠ a from fun h => ha (h ▸ hb)]
        · by_cases hba : b = a
          · subst hba
            simp [hz', hb]
          · have hbY : b ∉ Y := by
              intro hbY
              rcases Finset.mem_insert.mp (hYsup hbY) with h | h
              · exact hba h
              · exact hb h
            have : z b = 0 := by
              by_contra hzb
              exact hbY (hzsupp ▸ mem_supp.mpr hzb)
            simp [hz', hb, this, hba]
      have : (Pi.single a (1 : ℚ) : β → ℚ) = (z a)⁻¹ • (z - z') := by
        rw [hdiff, smul_smul, inv_mul_cancel₀ hza, one_smul]
      rw [this]
      exact Submodule.smul_mem _ _ (Submodule.sub_mem _ (Submodule.mem_sup_right hzU)
        (Submodule.mem_sup_left hz'mem))
  have : x ∈ coordSpan (Finset.univ : Finset β) := by
    rw [coordSpan_univ]; trivial
  refine Submodule.span_induction (p := fun y _ => y ∈ coordSpan Q ⊔ U) ?_ ?_ ?_ ?_ this
  · rintro y ⟨a, rfl⟩
    exact hgen _
  · exact Submodule.zero_mem _
  · intro y z _ _ hy hz
    exact Submodule.add_mem _ hy hz
  · intro c y _ hy
    exact Submodule.smul_mem _ _ hy

/-! ### Transport along a reindexing -/

omit [DecidableEq ι] [Fintype κ] in
/-- A bijective reindexing is a special spread: all fibres are singletons. -/
theorem fibre_card_of_bijective {g : ι → κ} (hg : Function.Bijective g) (b : κ) :
    (fibre g b).card = 1 := by
  obtain ⟨i, hi⟩ := hg.2 b
  refine Finset.card_eq_one.mpr ⟨i, ?_⟩
  ext j
  simp only [mem_fibre, Finset.mem_singleton]
  exact ⟨fun h => hg.1 (h.trans hi.symm), fun h => h ▸ hi⟩

omit [DecidableEq ι] in
theorem hammingNorm_reindex {g : ι → κ} (hg : Function.Bijective g) (z : κ → ℚ) :
    hammingNorm (spreadMap g (fun _ => (1 : ℚ)) z) = hammingNorm z := by
  rw [hammingNorm_spreadMap (fun _ => one_ne_zero),
    Finset.sum_congr rfl fun b _ => fibre_card_of_bijective hg b]
  simp

omit [DecidableEq ι] in
theorem exactDistance_reindex {g : ι → κ} (hg : Function.Bijective g)
    {U : Submodule ℚ (κ → ℚ)} {D : ℕ} (h : ExactDistance U D) :
    ExactDistance (U.map (spreadMap g (fun _ => (1 : ℚ)))) D := by
  obtain ⟨hdist, x, hxU, hx0, hxw⟩ := h
  constructor
  · rintro y hy hy0
    obtain ⟨z, hzU, rfl⟩ := Submodule.mem_map.mp hy
    have hz : z ≠ 0 := by
      rintro rfl
      exact hy0 (map_zero _)
    rw [hammingNorm_reindex hg]
    exact hdist z hzU hz
  · refine ⟨spreadMap g (fun _ => (1 : ℚ)) x, Submodule.mem_map_of_mem hxU, ?_, ?_⟩
    · intro hzero
      apply hammingNorm_ne_zero_iff.mpr hx0
      rw [← hammingNorm_reindex hg, hzero, hammingNorm_zero]
    · rw [hammingNorm_reindex hg, hxw]

end ThresholdCounting.RecoverConverse
