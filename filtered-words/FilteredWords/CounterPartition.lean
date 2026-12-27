module

public import FilteredWords.Basic

@[expose] public section

/-! # Principal partition of weighted records of a linear matroid (note §6)

Setting: a field `F`, a finite-dimensional `F`-vector space `V`, a finite type `ι` of records
(distinct records may carry equal vectors), vectors `v : ι → V` (nonzero) and positive integer
weights `m : ι → ℕ`. The rank of a record set is the dimension of the span of its vectors; the
rank *in the quotient by the span of `A`* of `S` is `rk (A ∪ S) - rk A` (`relRk`).

We construct the principal partition of note §6: starting from `A₀ = ∅`, in the current quotient
choose a nonempty subset `U` of the remaining records of maximum density `w(U)/d` (`d` its relative
rank), maximal by inclusion among those (hence closed), contract its span and repeat. We prove

* `layer_maxDensity`: in the current quotient every subset `S` has `w(S) ≤ λ_j · rank(S)`;
* `layer_strict_of_ssubset`, `prefix_closed`: the layers are inclusion-maximal and closed;
* `density_antitone`: the densities do not increase;
* `sum_layerRank`: the layer ranks sum to the rank of all records (`≤ finrank V`);
* `firstHit` / `density_le_liveMass`: a test that kills the earlier layers and is not identically
  zero on layer `j` has live mass at least `λ_j`, hence at least the density of every layer it
  hits;
* `neg_min_iff` and `density_gap`: the two facts used to compute the layers by submodular
  minimisation and bisection (the minimisation algorithm itself, Iwata–Fleischer–Fujishige 2001,
  is only quoted in the note for running time and is not needed for any statement here). -/

namespace FilteredWords

namespace Counter

open Finset

section Partition

variable (F : Type*) {V : Type*} [Field F] [AddCommGroup V] [Module F V] [FiniteDimensional F V]
variable {ι : Type*} (v : ι → V)

/-- Rank of a set of records: dimension of the span of their vectors. -/
noncomputable def rk (S : Finset ι) : ℕ := Module.finrank F (Submodule.span F (v '' (S : Set ι)))

/-- Rank of `S` in the quotient by the span of `A`, evaluated as `rk (A ∪ S) - rk A`. -/
noncomputable def relRk [DecidableEq ι] (A S : Finset ι) : ℕ := rk F v (A ∪ S) - rk F v A

/-- A record set is closed if it contains every record whose vector lies in its span. -/
def IsClosedSet (A : Finset ι) : Prop := ∀ i, v i ∈ Submodule.span F (v '' (A : Set ι)) → i ∈ A

/-- Mass of a record set. -/
def mass (m : ι → ℕ) (S : Finset ι) : ℕ := ∑ i ∈ S, m i

/-- Live mass of a test `ℓ` for record weights `w`: total weight of records with `ℓ (v i) ≠ 0`. -/
noncomputable def liveMass [Fintype ι] {W : Type*} [AddCommGroup W] [Module F W] (ℓ : V →ₗ[F] W)
    (w : ι → ℕ) : ℕ := by
  classical exact ∑ i ∈ univ.filter (fun i => ℓ (v i) ≠ 0), w i

omit [FiniteDimensional F V] in
theorem liveMass_eq [Fintype ι] {W : Type*} [AddCommGroup W] [Module F W] (ℓ : V →ₗ[F] W)
    (w : ι → ℕ) [DecidablePred fun i => ℓ (v i) ≠ 0] :
    liveMass F v ℓ w = ∑ i ∈ univ.filter (fun i => ℓ (v i) ≠ 0), w i := by
  unfold liveMass; congr

variable {F v}

theorem rk_mono {S T : Finset ι} (h : S ⊆ T) : rk F v S ≤ rk F v T :=
  Submodule.finrank_mono (Submodule.span_mono (Set.image_mono (by exact_mod_cast h)))

theorem rk_le_finrank (S : Finset ι) : rk F v S ≤ Module.finrank F V :=
  Submodule.finrank_le _

theorem rk_empty : rk F v (∅ : Finset ι) = 0 := by
  simp [rk]

omit [FiniteDimensional F V] in
theorem rk_univ [Fintype ι] :
    rk F v (univ : Finset ι) = Module.finrank F (Submodule.span F (Set.range v)) := by
  unfold rk; rw [Finset.coe_univ, Set.image_univ]

/-- Strict rank increase: if `S ⊆ T` and some record of `T` is outside the span of `S`. -/
theorem rk_lt_of_not_mem_span {S T : Finset ι} (hST : S ⊆ T) {i : ι} (hi : i ∈ T)
    (hni : v i ∉ Submodule.span F (v '' (S : Set ι))) : rk F v S < rk F v T := by
  apply Submodule.finrank_lt_finrank_of_lt
  refine lt_of_le_of_ne (Submodule.span_mono (Set.image_mono (by exact_mod_cast hST))) ?_
  intro heq
  apply hni
  rw [heq]
  exact Submodule.subset_span ⟨i, by exact_mod_cast hi, rfl⟩

omit [FiniteDimensional F V] in
theorem rk_insert_of_mem_span [DecidableEq ι] {X : Finset ι} {i : ι}
    (h : v i ∈ Submodule.span F (v '' (X : Set ι))) : rk F v (insert i X) = rk F v X := by
  unfold rk
  rw [Finset.coe_insert, Set.image_insert_eq, Submodule.span_insert_eq_span h]

theorem mass_union [DecidableEq ι] {m : ι → ℕ} {S T : Finset ι} (h : Disjoint S T) :
    mass m (S ∪ T) = mass m S + mass m T := Finset.sum_union h

theorem mass_mono {m : ι → ℕ} {S T : Finset ι} (h : S ⊆ T) : mass m S ≤ mass m T :=
  Finset.sum_le_sum_of_subset h

variable (F v)
variable [Fintype ι] [DecidableEq ι]

/-- In the quotient by a closed `A`, every nonempty set of remaining records has positive rank. -/
theorem relRk_pos {A : Finset ι} (hA : IsClosedSet F v A) {S : Finset ι} (hS : S ⊆ univ \ A)
    (hne : S.Nonempty) : 0 < relRk F v A S := by
  obtain ⟨i, hi⟩ := hne
  have hiA : i ∉ A := (Finset.mem_sdiff.1 (hS hi)).2
  have : rk F v A < rk F v (A ∪ S) :=
    rk_lt_of_not_mem_span Finset.subset_union_left (Finset.mem_union_right _ hi)
      (fun h => hiA (hA i h))
  unfold relRk; omega

/-- One step of the principal partition. -/
theorem exists_layer (m : ι → ℕ) (hm : ∀ i, 0 < m i) (A : Finset ι) (hA : IsClosedSet F v A)
    (hne : A ≠ univ) :
    ∃ U : Finset ι, U.Nonempty ∧ U ⊆ univ \ A ∧
      (∀ S ⊆ univ \ A, mass m S * relRk F v A U ≤ mass m U * relRk F v A S) ∧
      (∀ S ⊆ univ \ A, U ⊂ S → mass m S * relRk F v A U < mass m U * relRk F v A S) ∧
      IsClosedSet F v (A ∪ U) := by
  classical
  set C := (univ \ A).powerset.filter Finset.Nonempty with hCdef
  have memC : ∀ {S}, S ∈ C ↔ S ⊆ univ \ A ∧ S.Nonempty := by
    intro S; simp [hCdef]
  have hCne : C.Nonempty := by
    refine ⟨univ \ A, memC.2 ⟨subset_rfl, ?_⟩⟩
    obtain ⟨i, hi⟩ : ∃ i, i ∉ A := by
      by_contra h; push Not at h; exact hne (Finset.eq_univ_of_forall h)
    exact ⟨i, by simp [hi]⟩
  set dens : Finset ι → ℝ := fun S => (mass m S : ℝ) / (relRk F v A S : ℝ) with hdens
  obtain ⟨U₀, hU₀, hmax₀⟩ := C.exists_max_image dens hCne
  set C' := C.filter (fun S => dens S = dens U₀) with hC'def
  have hC'ne : C'.Nonempty := ⟨U₀, by simp [hC'def, hU₀]⟩
  obtain ⟨U, hU, hcard⟩ := C'.exists_max_image Finset.card hC'ne
  have hUC : U ∈ C := (Finset.mem_filter.1 hU).1
  have hUd : dens U = dens U₀ := (Finset.mem_filter.1 hU).2
  have hmax : ∀ S ∈ C, dens S ≤ dens U := fun S hS => hUd ▸ hmax₀ S hS
  have hUsub := (memC.1 hUC).1
  have hUne := (memC.1 hUC).2
  have hpos : ∀ {S}, S ∈ C → (0 : ℝ) < relRk F v A S := fun hS => by
    exact_mod_cast relRk_pos F v hA (memC.1 hS).1 (memC.1 hS).2
  -- cross-multiplied comparison
  have cross : ∀ {S}, S ∈ C → (dens S ≤ dens U ↔
      mass m S * relRk F v A U ≤ mass m U * relRk F v A S) := by
    intro S hS
    simp only [hdens]
    rw [div_le_div_iff₀ (hpos hS) (hpos hUC)]
    exact_mod_cast Iff.rfl
  have hle : ∀ S ⊆ univ \ A, mass m S * relRk F v A U ≤ mass m U * relRk F v A S := by
    intro S hS
    rcases S.eq_empty_or_nonempty with h | h
    · subst h; simp [mass]
    · exact (cross (memC.2 ⟨hS, h⟩)).1 (hmax S (memC.2 ⟨hS, h⟩))
  have hlt : ∀ S ⊆ univ \ A, U ⊂ S → mass m S * relRk F v A U < mass m U * relRk F v A S := by
    intro S hS hUS
    have hSC : S ∈ C := memC.2 ⟨hS, hUne.mono hUS.subset⟩
    by_contra hcon
    push Not at hcon
    have h1 : dens U ≤ dens S := by
      simp only [hdens]
      rw [div_le_div_iff₀ (hpos hUC) (hpos hSC)]
      exact_mod_cast hcon
    have h2 : dens S = dens U₀ := le_antisymm (hUd ▸ hmax S hSC) (hUd ▸ h1)
    have hSC' : S ∈ C' := Finset.mem_filter.2 ⟨hSC, h2⟩
    have := hcard S hSC'
    have := Finset.card_lt_card hUS
    omega
  refine ⟨U, hUne, hUsub, hle, hlt, ?_⟩
  intro i hi
  by_contra hiAU
  have hiA : i ∉ A := fun h => hiAU (Finset.mem_union_left _ h)
  have hiU : i ∉ U := fun h => hiAU (Finset.mem_union_right _ h)
  have hS : insert i U ⊆ univ \ A := by
    intro x hx
    rcases Finset.mem_insert.1 hx with rfl | hx
    · simp [hiA]
    · exact hUsub hx
  have hss : U ⊂ insert i U := Finset.ssubset_insert hiU
  have h := hlt _ hS hss
  have hrk : relRk F v A (insert i U) = relRk F v A U := by
    unfold relRk
    rw [Finset.union_insert, rk_insert_of_mem_span hi]
  have hmass : mass m (insert i U) = m i + mass m U := Finset.sum_insert hiU
  rw [hrk, hmass] at h
  have := hm i
  nlinarith

variable (m : ι → ℕ)

/-- The layer chosen in the quotient by `A` (empty when `A` is not a proper closed set or the
weights are not positive). -/
noncomputable def nextLayer (A : Finset ι) : Finset ι := by
  classical exact if h : (∀ i, 0 < m i) ∧ IsClosedSet F v A ∧ A ≠ univ then
    Classical.choose (exists_layer F v m h.1 A h.2.1 h.2.2)
  else ∅

/-- Union of the first `j` layers. -/
noncomputable def prefixSet : ℕ → Finset ι
  | 0 => ∅
  | j + 1 => prefixSet j ∪ nextLayer F v m (prefixSet j)

/-- The `j`-th layer `U_j` (empty once all records are used). -/
noncomputable def layer (j : ℕ) : Finset ι := nextLayer F v m (prefixSet F v m j)

/-- The rank `d_j` of layer `j` in the quotient by the earlier layers. -/
noncomputable def layerRank (j : ℕ) : ℕ := relRk F v (prefixSet F v m j) (layer F v m j)

/-- The density `λ_j = w(U_j) / d_j` of layer `j` (zero for an empty layer). -/
noncomputable def density (j : ℕ) : ℝ := (mass m (layer F v m j) : ℝ) / (layerRank F v m j : ℝ)

theorem prefixSet_succ (j : ℕ) :
    prefixSet F v m (j + 1) = prefixSet F v m j ∪ layer F v m j := rfl

theorem layerRank_eq (j : ℕ) :
    layerRank F v m j = rk F v (prefixSet F v m (j + 1)) - rk F v (prefixSet F v m j) := rfl

variable {m}

theorem layer_of_univ {j : ℕ} (h : prefixSet F v m j = univ) : layer F v m j = ∅ := by
  unfold layer nextLayer
  split_ifs with h'
  · exact absurd h h'.2.2
  · rfl

theorem prefixSet_mono {j k : ℕ} (h : j ≤ k) : prefixSet F v m j ⊆ prefixSet F v m k := by
  induction h with
  | refl => exact subset_rfl
  | step _ ih => exact ih.trans Finset.subset_union_left

theorem mem_prefixSet_iff {i : ι} {j : ℕ} :
    i ∈ prefixSet F v m j ↔ ∃ k < j, i ∈ layer F v m k := by
  induction j with
  | zero => simp [prefixSet]
  | succ j ih =>
    rw [prefixSet_succ, Finset.mem_union, ih]
    constructor
    · rintro (⟨k, hk, h⟩ | h)
      · exact ⟨k, by omega, h⟩
      · exact ⟨j, by omega, h⟩
    · rintro ⟨k, hk, h⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 hk with hk | rfl
      · exact Or.inl ⟨k, hk, h⟩
      · exact Or.inr h

theorem density_nonneg (j : ℕ) : 0 ≤ density F v m j := by
  unfold density; positivity

variable (hv : ∀ i, v i ≠ 0) (hm : ∀ i, 0 < m i)
include hv hm

/-- Every prefix of layers is closed. -/
theorem prefix_closed (j : ℕ) : IsClosedSet F v (prefixSet F v m j) := by
  induction j with
  | zero =>
    intro i hi
    exfalso; apply hv i
    simpa [prefixSet] using hi
  | succ j ih =>
    by_cases hU : prefixSet F v m j = univ
    · intro i _
      rw [prefixSet_succ, hU]; exact Finset.mem_union_left _ (Finset.mem_univ i)
    · have h : (∀ i, 0 < m i) ∧ IsClosedSet F v (prefixSet F v m j) ∧ prefixSet F v m j ≠ univ :=
        ⟨hm, ih, hU⟩
      have hs := Classical.choose_spec (exists_layer F v m h.1 _ h.2.1 h.2.2)
      have e : layer F v m j = Classical.choose (exists_layer F v m h.1 _ h.2.1 h.2.2) := by
        unfold layer nextLayer; split_ifs; rfl
      rw [prefixSet_succ, e]
      exact hs.2.2.2.2

/-- The defining properties of a nonempty layer. -/
theorem layer_spec {j : ℕ} (hj : prefixSet F v m j ≠ univ) :
    (layer F v m j).Nonempty ∧ layer F v m j ⊆ univ \ prefixSet F v m j ∧
      (∀ S ⊆ univ \ prefixSet F v m j, mass m S * layerRank F v m j ≤
        mass m (layer F v m j) * relRk F v (prefixSet F v m j) S) ∧
      (∀ S ⊆ univ \ prefixSet F v m j, layer F v m j ⊂ S → mass m S * layerRank F v m j <
        mass m (layer F v m j) * relRk F v (prefixSet F v m j) S) := by
  have h : (∀ i, 0 < m i) ∧ IsClosedSet F v (prefixSet F v m j) ∧ prefixSet F v m j ≠ univ :=
    ⟨hm, prefix_closed F v hv hm j, hj⟩
  have hs := Classical.choose_spec (exists_layer F v m h.1 _ h.2.1 h.2.2)
  have e : layer F v m j = Classical.choose (exists_layer F v m h.1 _ h.2.1 h.2.2) := by
    unfold layer nextLayer; split_ifs; rfl
  unfold layerRank
  rw [e]
  exact ⟨hs.1, hs.2.1, hs.2.2.1, hs.2.2.2.1⟩

theorem layer_subset (j : ℕ) : layer F v m j ⊆ univ \ prefixSet F v m j := by
  by_cases hj : prefixSet F v m j = univ
  · rw [layer_of_univ F v hj]; exact Finset.empty_subset _
  · exact (layer_spec F v hv hm hj).2.1

theorem layer_nonempty_iff (j : ℕ) : (layer F v m j).Nonempty ↔ prefixSet F v m j ≠ univ := by
  constructor
  · intro h hj; rw [layer_of_univ F v hj] at h; simp at h
  · intro hj; exact (layer_spec F v hv hm hj).1

theorem layerRank_pos {j : ℕ} (hj : (layer F v m j).Nonempty) : 0 < layerRank F v m j :=
  relRk_pos F v (prefix_closed F v hv hm j) (layer_subset F v hv hm j) hj

/-- **Maximum density** (cross-multiplied form): in the current quotient every subset `S` of the
remaining records satisfies `w(S) · d_j ≤ w(U_j) · rank(S)`. -/
theorem layer_maxDensity_nat (j : ℕ) {S : Finset ι} (hS : S ⊆ univ \ prefixSet F v m j) :
    mass m S * layerRank F v m j ≤ mass m (layer F v m j) * relRk F v (prefixSet F v m j) S := by
  by_cases hj : prefixSet F v m j = univ
  · have : S = ∅ := by
      rw [hj, Finset.sdiff_self] at hS; exact Finset.subset_empty.1 hS
    subst this; simp [mass]
  · exact (layer_spec F v hv hm hj).2.2.1 S hS

/-- **Maximum density**: in the current quotient every subset `S` of the remaining records has
`w(S) ≤ λ_j · rank(S)`. -/
theorem layer_maxDensity (j : ℕ) {S : Finset ι} (hS : S ⊆ univ \ prefixSet F v m j) :
    (mass m S : ℝ) ≤ density F v m j * relRk F v (prefixSet F v m j) S := by
  by_cases hj : prefixSet F v m j = univ
  · have : S = ∅ := by
      rw [hj, Finset.sdiff_self] at hS; exact Finset.subset_empty.1 hS
    subst this; simp [mass, relRk]
  · have hd := layerRank_pos F v hv hm ((layer_nonempty_iff F v hv hm j).2 hj)
    have h := layer_maxDensity_nat F v hv hm j hS
    unfold density
    rw [div_mul_eq_mul_div, le_div_iff₀ (by exact_mod_cast hd)]
    exact_mod_cast h

/-- **Inclusion-maximality**: every strictly larger set of remaining records is strictly less
dense than `U_j`. -/
theorem layer_strict_of_ssubset {j : ℕ} {S : Finset ι} (hS : S ⊆ univ \ prefixSet F v m j)
    (hUS : layer F v m j ⊂ S) :
    mass m S * layerRank F v m j < mass m (layer F v m j) * relRk F v (prefixSet F v m j) S := by
  have hj : prefixSet F v m j ≠ univ := by
    intro h; rw [h, Finset.sdiff_self] at hS
    exact (Finset.not_ssubset_empty _ (lt_of_lt_of_le hUS hS))
  exact (layer_spec F v hv hm hj).2.2.2 S hS hUS

theorem prefixSet_card_univ : prefixSet F v m (Fintype.card ι) = univ := by
  have key : ∀ j, prefixSet F v m j = univ ∨ j ≤ (prefixSet F v m j).card := by
    intro j
    induction j with
    | zero => right; simp
    | succ j ih =>
      by_cases hj : prefixSet F v m j = univ
      · left; rw [prefixSet_succ, hj]; exact Finset.union_eq_left.2 (Finset.subset_univ _)
      · rcases ih with h | h
        · exact absurd h hj
        · right
          obtain ⟨x, hx⟩ := (layer_nonempty_iff F v hv hm j).2 hj
          have hxn : x ∉ prefixSet F v m j := (Finset.mem_sdiff.1 (layer_subset F v hv hm j hx)).2
          have : (prefixSet F v m j).card < (prefixSet F v m (j + 1)).card := by
            apply Finset.card_lt_card
            rw [prefixSet_succ]
            exact Finset.ssubset_iff_subset_ne.2 ⟨Finset.subset_union_left, fun h =>
              hxn (h ▸ Finset.mem_union_right _ hx)⟩
          omega
  rcases key (Fintype.card ι) with h | h
  · exact h
  · exact Finset.eq_univ_of_card _ (le_antisymm (Finset.card_le_univ _) h)

/-- Every record lies in exactly one layer of index `< card ι`. -/
theorem existsUnique_layer (i : ι) : ∃! j, j < Fintype.card ι ∧ i ∈ layer F v m j := by
  have hi : i ∈ prefixSet F v m (Fintype.card ι) := by
    rw [prefixSet_card_univ F v hv hm]; exact Finset.mem_univ _
  obtain ⟨k, hk, hik⟩ := (mem_prefixSet_iff F v).1 hi
  refine ⟨k, ⟨hk, hik⟩, ?_⟩
  rintro j ⟨-, hij⟩
  have disj : ∀ a b, a < b → i ∈ layer F v m a → i ∉ layer F v m b := by
    intro a b hab ha hb
    have : i ∈ prefixSet F v m b := (mem_prefixSet_iff F v).2 ⟨a, hab, ha⟩
    exact (Finset.mem_sdiff.1 (layer_subset F v hv hm b hb)).2 this
  rcases lt_trichotomy j k with h | h | h
  · exact absurd hik (disj j k h hij)
  · exact h
  · exact absurd hij (disj k j h hik)

/-- **The layer ranks sum to the rank of all records.** -/
theorem sum_layerRank : ∑ j ∈ range (Fintype.card ι), layerRank F v m j
    = Module.finrank F (Submodule.span F (Set.range v)) := by
  have key : ∀ n, ∑ j ∈ range n, layerRank F v m j = rk F v (prefixSet F v m n) := by
    intro n
    induction n with
    | zero => simp [prefixSet, rk_empty]
    | succ n ih =>
      rw [Finset.sum_range_succ, ih, layerRank_eq]
      have := rk_mono (F := F) (v := v) (prefixSet_mono F v (by omega : n ≤ n + 1) (m := m))
      omega
  rw [key, prefixSet_card_univ F v hv hm, rk_univ]

theorem sum_layerRank_le : ∑ j ∈ range (Fintype.card ι), layerRank F v m j
    ≤ Module.finrank F V := by
  rw [sum_layerRank F v hv hm]; exact Submodule.finrank_le _

/-- Consecutive densities do not increase (cross-multiplied form). -/
theorem density_succ_le_nat (j : ℕ) :
    mass m (layer F v m (j + 1)) * layerRank F v m j
      ≤ mass m (layer F v m j) * layerRank F v m (j + 1) := by
  have hU' : (layer F v m (j + 1)) ⊆ univ \ prefixSet F v m (j + 1) := layer_subset F v hv hm (j + 1)
  have hU : (layer F v m j) ⊆ univ \ (prefixSet F v m j) := layer_subset F v hv hm j
  have hdisj : Disjoint (layer F v m j) (layer F v m (j + 1)) := by
    rw [Finset.disjoint_left]
    intro x hx hx'
    exact (Finset.mem_sdiff.1 (hU' hx')).2 (by rw [prefixSet_succ]; exact Finset.mem_union_right _ hx)
  have hS : (layer F v m j) ∪ (layer F v m (j + 1)) ⊆ univ \ (prefixSet F v m j) := by
    apply Finset.union_subset hU
    exact hU'.trans (Finset.sdiff_subset_sdiff subset_rfl (prefixSet_mono F v (by omega : j ≤ j + 1)))
  have h := layer_maxDensity_nat F v hv hm j hS
  rw [mass_union hdisj] at h
  have hrel : relRk F v (prefixSet F v m j) ((layer F v m j) ∪ (layer F v m (j + 1))) = layerRank F v m j + layerRank F v m (j + 1) := by
    unfold relRk
    rw [layerRank_eq, layerRank_eq]
    have e : (prefixSet F v m j) ∪ ((layer F v m j) ∪ (layer F v m (j + 1))) = prefixSet F v m (j + 1 + 1) := by
      rw [prefixSet_succ, prefixSet_succ, Finset.union_assoc]
    rw [e]
    have h1 := rk_mono (F := F) (v := v) (prefixSet_mono F v (by omega : j ≤ j + 1) (m := m))
    have h2 := rk_mono (F := F) (v := v) (prefixSet_mono F v (by omega : j + 1 ≤ j + 1 + 1) (m := m))
    omega
  rw [hrel] at h
  nlinarith

/-- **The densities do not increase.** -/
theorem density_antitone : Antitone (density F v m) := by
  apply antitone_nat_of_succ_le
  intro j
  by_cases h' : prefixSet F v m (j + 1) = univ
  · rw [show density F v m (j + 1) = 0 by simp [density, layer_of_univ F v h', mass]]
    exact density_nonneg F v j
  · have hj : prefixSet F v m j ≠ univ := by
      intro h; apply h'; rw [prefixSet_succ, h]; exact Finset.union_eq_left.2 (Finset.subset_univ _)
    have d1 := layerRank_pos F v hv hm ((layer_nonempty_iff F v hv hm _).2 h')
    have d0 := layerRank_pos F v hv hm ((layer_nonempty_iff F v hv hm _).2 hj)
    unfold density
    rw [div_le_div_iff₀ (by exact_mod_cast d1) (by exact_mod_cast d0)]
    exact_mod_cast density_succ_le_nat F v hv hm j

/-- The rank of each layer is at most the rank of all records. -/
theorem layerRank_le_rank {j : ℕ} (hj : j < Fintype.card ι) :
    layerRank F v m j ≤ Module.finrank F (Submodule.span F (Set.range v)) := by
  rw [← sum_layerRank F v hv hm]
  exact Finset.single_le_sum (f := fun j => layerRank F v m j) (fun _ _ => Nat.zero_le _)
    (Finset.mem_range.2 hj)

section Tests

variable {W : Type*} [AddCommGroup W] [Module F W]

/-- **First-hit lemma.** If `ℓ` kills every record of the layers before `j` (hence their span)
and is not identically zero on layer `j`, then its live mass is at least `λ_j`. -/
theorem firstHit (ℓ : V →ₗ[F] W) (j : ℕ) (hkill : ∀ i ∈ prefixSet F v m j, ℓ (v i) = 0)
    (hhit : ∃ i ∈ layer F v m j, ℓ (v i) ≠ 0) : density F v m j ≤ liveMass F v ℓ m := by
  classical
  obtain ⟨i₀, hi₀, hl₀⟩ := hhit
  have hUne : (layer F v m j).Nonempty := ⟨i₀, hi₀⟩
  have hd := layerRank_pos F v hv hm hUne
  set Kr := (layer F v m j).filter (fun i => ℓ (v i) = 0) with hKr
  set Lv := (layer F v m j).filter (fun i => ℓ (v i) ≠ 0) with hLv
  have hKsub : Kr ⊆ univ \ (prefixSet F v m j) := (Finset.filter_subset _ _).trans (layer_subset F v hv hm j)
  -- the kernel records have rank at most `d - 1` in the quotient
  have hlt : rk F v ((prefixSet F v m j) ∪ Kr) < rk F v ((prefixSet F v m j) ∪ (layer F v m j)) := by
    apply rk_lt_of_not_mem_span (Finset.union_subset_union subset_rfl (Finset.filter_subset _ _))
      (Finset.mem_union_right _ hi₀)
    intro hmem
    have hle : Submodule.span F (v '' (((prefixSet F v m j) ∪ Kr : Finset ι) : Set ι)) ≤ LinearMap.ker ℓ := by
      rw [Submodule.span_le]
      rintro _ ⟨x, hx, rfl⟩
      rcases Finset.mem_union.1 (by exact_mod_cast hx) with hx | hx
      · exact hkill x hx
      · exact (Finset.mem_filter.1 hx).2
    exact hl₀ (hle hmem)
  have hrelK : relRk F v (prefixSet F v m j) Kr + 1 ≤ layerRank F v m j := by
    unfold layerRank relRk
    have := rk_mono (F := F) (v := v) (Finset.subset_union_left : (prefixSet F v m j) ⊆ (prefixSet F v m j) ∪ Kr)
    omega
  have hmaxK := layer_maxDensity_nat F v hv hm j hKsub
  have hsplit : mass m (layer F v m j) = mass m Kr + mass m Lv := by
    unfold mass; rw [hKr, hLv]; exact (Finset.sum_filter_add_sum_filter_not _ _ _).symm
  -- `w((layer F v m j)) ≤ live((layer F v m j)) · d`
  have key : mass m (layer F v m j) ≤ mass m Lv * layerRank F v m j := by
    have h1 : mass m Kr * layerRank F v m j ≤ mass m (layer F v m j) * (layerRank F v m j - 1) :=
      hmaxK.trans (Nat.mul_le_mul_left _ (by omega))
    have h2 : mass m (layer F v m j) * layerRank F v m j = mass m (layer F v m j) * (layerRank F v m j - 1) + mass m (layer F v m j) := by
      rw [Nat.mul_sub_one, Nat.sub_add_cancel (Nat.le_mul_of_pos_right _ hd)]
    rw [hsplit] at h2 ⊢
    nlinarith
  have hlive : mass m Lv ≤ liveMass F v ℓ m := by
    rw [liveMass_eq]
    exact Finset.sum_le_sum_of_subset (fun x hx => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact (Finset.mem_filter.1 hx).2)
  unfold density
  rw [div_le_iff₀ (by exact_mod_cast hd)]
  have : (mass m (layer F v m j) : ℝ) ≤ (mass m Lv : ℝ) * layerRank F v m j := by exact_mod_cast key
  have h2 : (mass m Lv : ℝ) ≤ liveMass F v ℓ m := by exact_mod_cast hlive
  have h3 : (0 : ℝ) ≤ layerRank F v m j := by positivity
  nlinarith

/-- **Live mass dominates the density of every layer a test hits.** -/
theorem density_le_liveMass (ℓ : V →ₗ[F] W) {j : ℕ} {i : ι} (hi : i ∈ layer F v m j)
    (hl : ℓ (v i) ≠ 0) : density F v m j ≤ liveMass F v ℓ m := by
  classical
  have hex : ∃ k, ∃ x ∈ layer F v m k, ℓ (v x) ≠ 0 := ⟨j, i, hi, hl⟩
  set k := Nat.find hex
  have hk : ∃ x ∈ layer F v m k, ℓ (v x) ≠ 0 := Nat.find_spec hex
  have hkj : k ≤ j := Nat.find_min' hex ⟨i, hi, hl⟩
  have hkill : ∀ x ∈ prefixSet F v m k, ℓ (v x) = 0 := by
    intro x hx
    obtain ⟨k', hk', hx'⟩ := (mem_prefixSet_iff F v).1 hx
    by_contra hne
    exact Nat.find_min hex hk' ⟨x, hx', hne⟩
  exact (density_antitone F v hv hm hkj).trans (firstHit F v hv hm ℓ k hkill hk)

end Tests

/-- **Submodular-minimisation criterion.** For `a, b > 0`, the minimum over remaining sets `S` of
`a · rank(S) - b · w(S)` is negative iff `a / b < λ_j`. -/
theorem neg_min_iff {j : ℕ} (hj : prefixSet F v m j ≠ univ) {a b : ℝ} (hb : 0 < b) :
    (∃ S ⊆ univ \ prefixSet F v m j,
        a * relRk F v (prefixSet F v m j) S - b * mass m S < 0) ↔ a / b < density F v m j := by
  have hd := layerRank_pos F v hv hm ((layer_nonempty_iff F v hv hm j).2 hj)
  have hdR : (0 : ℝ) < layerRank F v m j := by exact_mod_cast hd
  unfold density
  rw [div_lt_div_iff₀ hb hdR]
  constructor
  · rintro ⟨S, hS, hneg⟩
    have hmax : (mass m S : ℝ) * layerRank F v m j
        ≤ mass m (layer F v m j) * relRk F v (prefixSet F v m j) S := by
      exact_mod_cast layer_maxDensity_nat F v hv hm j hS
    set ρ : ℝ := ((relRk F v (prefixSet F v m j) S : ℕ) : ℝ)
    have hρ : 0 ≤ ρ := by positivity
    rcases hρ.lt_or_eq with hρ | hρ
    · -- a ρ d < b w d ≤ b wU ρ
      have h1 : a * ρ * layerRank F v m j < b * mass m S * layerRank F v m j := by
        have := mul_lt_mul_of_pos_right (by linarith : a * ρ < b * mass m S) hdR
        linarith
      have h2 : a * layerRank F v m j * ρ < b * mass m (layer F v m j) * ρ := by nlinarith
      nlinarith
    · rw [← hρ] at hneg hmax
      have hw : (0 : ℝ) ≤ mass m S := by positivity
      nlinarith
  · intro h
    refine ⟨layer F v m j, layer_subset F v hv hm j, ?_⟩
    have : relRk F v (prefixSet F v m j) (layer F v m j) = layerRank F v m j := rfl
    rw [this]
    linarith

omit hv hm in
/-- **Density gap.** Distinct fractions with denominators in `[1, D]` differ by at least `1/D²`. -/
theorem density_gap {p₁ q₁ p₂ q₂ D : ℕ} (h1 : 0 < q₁) (h2 : 0 < q₂) (hq1 : q₁ ≤ D)
    (hq2 : q₂ ≤ D) (hne : (p₁ : ℝ) / q₁ ≠ (p₂ : ℝ) / q₂) :
    1 / (D : ℝ) ^ 2 ≤ |(p₁ : ℝ) / q₁ - (p₂ : ℝ) / q₂| := by
  have hq1R : (0 : ℝ) < q₁ := by exact_mod_cast h1
  have hq2R : (0 : ℝ) < q₂ := by exact_mod_cast h2
  have e : (p₁ : ℝ) / q₁ - (p₂ : ℝ) / q₂ = ((p₁ * q₂ : ℤ) - (p₂ * q₁ : ℤ) : ℤ) / (q₁ * q₂) := by
    push_cast; field_simp
  rw [e, abs_div, abs_of_pos (mul_pos hq1R hq2R)]
  have hnum : ((p₁ * q₂ : ℤ) - (p₂ * q₁ : ℤ)) ≠ 0 := by
    intro h0
    apply hne
    rw [div_eq_div_iff hq1R.ne' hq2R.ne']
    have : ((p₁ * q₂ : ℤ) : ℝ) = ((p₂ * q₁ : ℤ) : ℝ) := by exact_mod_cast (sub_eq_zero.1 h0)
    push_cast at this; linarith
  have habs : (1 : ℝ) ≤ |(((p₁ * q₂ : ℤ) - (p₂ * q₁ : ℤ) : ℤ) : ℝ)| := by
    rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hnum
  have hD : (q₁ : ℝ) * q₂ ≤ (D : ℝ) ^ 2 := by
    have : (q₁ : ℝ) ≤ D := by exact_mod_cast hq1
    have : (q₂ : ℝ) ≤ D := by exact_mod_cast hq2
    nlinarith
  have hDpos : (0 : ℝ) < D := by exact_mod_cast lt_of_lt_of_le h1 hq1
  rw [div_le_div_iff₀ (by positivity) (mul_pos hq1R hq2R)]
  nlinarith

end Partition

end Counter

end FilteredWords
