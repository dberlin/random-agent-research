module

public import FilteredWords.CounterProb
public import FilteredWords.CounterPartition

@[expose] public section

/-! # The layered counter: protected basis and dyadic bins (note §6)

Note §6, "Bounded support without the layer logarithm". Records `ι` carry nonzero vectors
`v : ι → V` and positive integer weights `m : ι → ℕ`; tests are linear maps `ℓ : V →ₗ[F] W`
with live mass `W(ℓ) = ∑_{ℓ (v i) ≠ 0} m i` (`liveMass`).

The scheme (for an integer `K ≥ 1`):
* set aside an arbitrary basis `pb` of the records (a set of `rank` records spanning all of
  them), retaining their weights exactly;
* compute the principal-partition layers on the whole list (`FilteredWords.CounterPartition`);
* in layer `j` with density `λ_j`, use bins of size `B_j = max(1, 2^⌊log₂(λ_j/K)⌋)` units
  (`binSize`, computed as `2 ^ Nat.log 2 ⌊w(U_j) / (d_j K)⌋`, which is the same number);
  concatenate the remaining (non-basis) integer weights of the layer and cut the unit sequence
  into consecutive bins, padding the last one with dummy units;
* the tape is one uniform unit per bin (`Tape`); a bin outputs `B_j` units of the record owning
  its chosen unit (nothing for padding).

Proved here: at most `2 d_j K` bins in layer `j` (`numBins_le`, the note says `2 d_j K + 1`);
per-record unbiasedness (`Ex_out`); integer output weights (by construction, `out : … → ℕ`);
support at most `(2K+1) · rank ≤ (2K+2) · rank` on every tape (`support_card_le`); exact
positivity on every tape for every test (`liveMass_out_pos_iff`); every random bin contributes at
most `W(ℓ)/K` to a test, size-one bins are deterministic (`contrib_le_div`, `bin_deterministic`);
the per-test Chernoff bound `2 exp(-K ε²/3)` (`test_failure_le`); and the final
`layered_counter`. -/

namespace FilteredWords

namespace Counter

open Finset

section Scheme

variable (F : Type*) {V : Type*} [Field F] [AddCommGroup V] [Module F V] [FiniteDimensional F V]
variable {ι : Type*} [Fintype ι] [DecidableEq ι] (v : ι → V)

/-- Rank of all records. -/
noncomputable abbrev totalRank : ℕ := Module.finrank F (Submodule.span F (Set.range v))

omit [FiniteDimensional F V] [DecidableEq ι] in
/-- A protected basis exists: `rank` many records spanning all record vectors. -/
theorem exists_protectedBasis : ∃ P : Finset ι, P.card = totalRank F v ∧
    Submodule.span F (v '' (P : Set ι)) = Submodule.span F (Set.range v) := by
  obtain ⟨κ, a, ha, hspan, hli⟩ := exists_linearIndependent' F v
  have : Fintype κ := Fintype.ofInjective a ha
  have himg : v '' ((univ.map ⟨a, ha⟩ : Finset ι) : Set ι) = Set.range (v ∘ a) := by
    ext x; simp
  refine ⟨univ.map ⟨a, ha⟩, ?_, ?_⟩
  · rw [Finset.card_map, Finset.card_univ, ← finrank_span_eq_card hli, hspan]
  · rw [himg, hspan]

/-- The protected basis (an arbitrary one). -/
noncomputable def pb : Finset ι := Classical.choose (exists_protectedBasis F v)

omit [FiniteDimensional F V] [DecidableEq ι] in
theorem pb_card : (pb F v).card = totalRank F v :=
  (Classical.choose_spec (exists_protectedBasis F v)).1

omit [FiniteDimensional F V] [DecidableEq ι] in
theorem pb_span : Submodule.span F (v '' (pb F v : Set ι)) = Submodule.span F (Set.range v) :=
  (Classical.choose_spec (exists_protectedBasis F v)).2

variable (m : ι → ℕ) (K : ℕ)

/-- Remaining (non-basis) records of layer `j`. -/
noncomputable def rem (j : ℕ) : Finset ι := layer F v m j \ pb F v

/-- The remaining records of layer `j`, listed in an (arbitrary) order. -/
noncomputable def recOf (j : ℕ) (a : Fin (rem F v m j).card) : ι :=
  ((rem F v m j).equivFin.symm a : ι)

/-- Number of units in layer `j`: the concatenated remaining integer weights. -/
noncomputable def unitCount (j : ℕ) : ℕ := ∑ a, m (recOf F v m j a)

/-- Owner of each unit of layer `j` (units of a record are consecutive). -/
noncomputable def unitRec (j : ℕ) (n : Fin (unitCount F v m j)) : ι :=
  recOf F v m j (finSigmaFinEquiv.symm n).1

/-- Bin size `B_j = max(1, 2^⌊log₂(λ_j/K)⌋)`, computed as `2 ^ Nat.log 2 ⌊w(U_j)/(d_j K)⌋`. -/
noncomputable def binSize (j : ℕ) : ℕ :=
  2 ^ Nat.log 2 (mass m (layer F v m j) / (layerRank F v m j * K))

/-- Number of bins of layer `j`: `⌈units / B_j⌉`. -/
noncomputable def numBins (j : ℕ) : ℕ :=
  (unitCount F v m j + binSize F v m K j - 1) / binSize F v m K j

/-- The record owning slot `u` of bin `k` of layer `j` (`none` for padding): bins are consecutive
blocks of `B_j` units. -/
noncomputable def slotRec (j : ℕ) (k : Fin (numBins F v m K j)) (u : Fin (binSize F v m K j)) :
    Option ι :=
  if h : (finProdFinEquiv (k, u) : ℕ) < unitCount F v m j then
    some (unitRec F v m j ⟨_, h⟩) else none

/-- All bins: pairs (layer `j < card ι`, bin index). -/
abbrev Bin := Σ j : Fin (Fintype.card ι), Fin (numBins F v m K j)

/-- The tape: one uniform unit per bin. -/
abbrev Tape := (b : Bin F v m K) → Fin (binSize F v m K b.1)

/-- Output weight of record `i` on tape `ω`: exact weight for basis records, plus `B_j` for every
bin whose chosen unit belongs to `i`. -/
noncomputable def out (ω : Tape F v m K) (i : ι) : ℕ :=
  (if i ∈ pb F v then m i else 0) +
    ∑ b : Bin F v m K, if slotRec F v m K b.1 b.2 (ω b) = some i then binSize F v m K b.1 else 0

/-- Records live for a test. -/
noncomputable def liveSet {W : Type*} [AddCommGroup W] [Module F W] (ℓ : V →ₗ[F] W) :
    Finset ι := by
  classical exact univ.filter (fun i => ℓ (v i) ≠ 0)

/-- Deterministic (basis) part of a test's estimate. -/
noncomputable def baseLive {W : Type*} [AddCommGroup W] [Module F W] (ℓ : V →ₗ[F] W) : ℕ :=
  ∑ i ∈ liveSet F v ℓ, if i ∈ pb F v then m i else 0

/-- Contribution of bin `b` with chosen unit `u` to a test's estimate. -/
noncomputable def contrib {W : Type*} [AddCommGroup W] [Module F W] (ℓ : V →ₗ[F] W)
    (b : Bin F v m K) (u : Fin (binSize F v m K b.1)) : ℕ :=
  ∑ i ∈ liveSet F v ℓ, if slotRec F v m K b.1 b.2 u = some i then binSize F v m K b.1 else 0

/-! ### Elementary facts -/

theorem binSize_pos (j : ℕ) : 0 < binSize F v m K j := by
  unfold binSize; positivity

instance tape_nonempty (b : Bin F v m K) : Nonempty (Fin (binSize F v m K b.1)) :=
  ⟨⟨0, binSize_pos F v m K b.1⟩⟩

omit [FiniteDimensional F V] [DecidableEq ι] in
theorem liveMass_eq_liveSet {W : Type*} [AddCommGroup W] [Module F W] (ℓ : V →ₗ[F] W)
    (w : ι → ℕ) : liveMass F v ℓ w = ∑ i ∈ liveSet F v ℓ, w i := by
  unfold liveMass liveSet; rfl

omit [FiniteDimensional F V] [DecidableEq ι] in
theorem mem_liveSet {W : Type*} [AddCommGroup W] [Module F W] {ℓ : V →ₗ[F] W} {i : ι} :
    i ∈ liveSet F v ℓ ↔ ℓ (v i) ≠ 0 := by
  unfold liveSet; simp

theorem unitCount_eq (j : ℕ) : unitCount F v m j = mass m (rem F v m j) := by
  unfold unitCount recOf mass
  rw [Equiv.sum_comp (rem F v m j).equivFin.symm (fun x => m x), Finset.sum_coe_sort]

theorem slotRec_mem {j : ℕ} {k : Fin (numBins F v m K j)} {u : Fin (binSize F v m K j)} {i : ι}
    (h : slotRec F v m K j k u = some i) : i ∈ rem F v m j := by
  unfold slotRec at h
  split_ifs at h with h1
  cases h
  unfold unitRec recOf
  exact ((rem F v m j).equivFin.symm _).2

theorem unitCount_le_numBins_mul (j : ℕ) :
    unitCount F v m j ≤ numBins F v m K j * binSize F v m K j := by
  unfold numBins
  have hB := binSize_pos F v m K j
  have := Nat.lt_div_mul_add (a := unitCount F v m j + binSize F v m K j - 1) hB
  omega

/-- Slot counting: over all slots of layer `j`, record `i` owns exactly its weight if it is a
remaining record of the layer, and nothing otherwise. -/
theorem sum_sigma_fst {c : ℕ} (n : Fin c → ℕ) (f : Fin c → ℕ) :
    ∑ x : (Σ a, Fin (n a)), f x.1 = ∑ a, n a * f a := by
  rw [Fintype.sum_sigma]; simp

theorem slot_count (j : ℕ) (i : ι) :
    ∑ p : Fin (numBins F v m K j) × Fin (binSize F v m K j),
        (if slotRec F v m K j p.1 p.2 = some i then 1 else 0)
      = if i ∈ rem F v m j then m i else 0 := by
  have hTM : unitCount F v m j ≤ numBins F v m K j * binSize F v m K j :=
    unitCount_le_numBins_mul F v m K j
  -- unit indicator on ℕ
  let G : ℕ → ℕ := fun n =>
    if h : n < unitCount F v m j then (if unitRec F v m j ⟨n, h⟩ = i then 1 else 0) else 0
  have step1 : ∀ p : Fin (numBins F v m K j) × Fin (binSize F v m K j),
      (if slotRec F v m K j p.1 p.2 = some i then 1 else 0) = G (finProdFinEquiv p) := by
    intro p
    simp only [G, slotRec]
    split_ifs <;> simp_all
  rw [Fintype.sum_congr _ _ step1, Equiv.sum_comp finProdFinEquiv
    (fun n : Fin (numBins F v m K j * binSize F v m K j) => G n),
    Fin.sum_univ_eq_sum_range G]
  have step2 : ∑ n ∈ range (numBins F v m K j * binSize F v m K j), G n
      = ∑ n ∈ range (unitCount F v m j), G n := by
    symm
    apply Finset.sum_subset (Finset.range_subset_range.2 hTM)
    intro n _ hn
    have : ¬ n < unitCount F v m j := by simpa using hn
    simp [G, this]
  rw [step2, ← Fin.sum_univ_eq_sum_range G]
  have step3 : ∀ n : Fin (unitCount F v m j), G n = if unitRec F v m j n = i then 1 else 0 := by
    intro n; simp [G, n.isLt]
  rw [Fintype.sum_congr _ _ step3]
  -- pass to the sigma type of units
  have step4 : ∑ n : Fin (unitCount F v m j), (if unitRec F v m j n = i then 1 else 0)
      = ∑ x : (Σ a : Fin (rem F v m j).card, Fin (m (recOf F v m j a))),
          (if recOf F v m j x.1 = i then 1 else 0) :=
    (Fintype.sum_equiv finSigmaFinEquiv _ _ (fun x => by simp [unitRec])).symm
  rw [step4, sum_sigma_fst (fun a => m (recOf F v m j a))
    (fun a => if recOf F v m j a = i then 1 else 0)]
  have step5 : ∀ a : Fin (rem F v m j).card,
      m (recOf F v m j a) * (if recOf F v m j a = i then 1 else 0)
        = (fun x : ι => if x = i then m x else 0) ((rem F v m j).equivFin.symm a) := by
    intro a
    show _ = (if recOf F v m j a = i then m (recOf F v m j a) else 0)
    split_ifs <;> simp
  rw [Fintype.sum_congr _ _ step5,
    Equiv.sum_comp (rem F v m j).equivFin.symm (fun x : {x // x ∈ rem F v m j} =>
      (fun x : ι => if x = i then m x else 0) x),
    Finset.sum_coe_sort (rem F v m j) (fun x : ι => if x = i then m x else 0),
    Finset.sum_ite_eq']

/-! ### Layer-level bounds -/

variable {v m}
variable (hv : ∀ i, v i ≠ 0) (hm : ∀ i, 0 < m i)

include hv hm

/-- **Bin count**: at most `2 d_j K` bins in layer `j` (the note states `2 d_j K + 1`). -/
theorem numBins_le (hK : 1 ≤ K) (j : ℕ) : numBins F v m K j ≤ 2 * layerRank F v m j * K := by
  have hB := binSize_pos F v m K j
  have hT : unitCount F v m j ≤ mass m (layer F v m j) := by
    rw [unitCount_eq]; exact mass_mono Finset.sdiff_subset
  rcases Nat.eq_zero_or_pos (layerRank F v m j) with hd | hd
  · -- empty layer
    have hU : layer F v m j = ∅ := by
      by_contra hne
      have := layerRank_pos F v hv hm (Finset.nonempty_iff_ne_empty.2 hne)
      omega
    have : unitCount F v m j = 0 := by
      have : mass m (layer F v m j) = 0 := by rw [hU]; rfl
      omega
    unfold numBins
    rw [this, zero_add, hd]
    simp only [mul_zero, zero_mul, nonpos_iff_eq_zero]
    exact Nat.div_eq_of_lt (by omega)
  · have hdK : 0 < layerRank F v m j * K := Nat.mul_pos hd (by omega)
    set q := mass m (layer F v m j) / (layerRank F v m j * K) with hq
    have h1 : mass m (layer F v m j) < q * (layerRank F v m j * K) + layerRank F v m j * K :=
      Nat.lt_div_mul_add hdK
    have h2 : q < 2 * binSize F v m K j := by
      have := Nat.lt_pow_succ_log_self (b := 2) (by norm_num) q
      unfold binSize; rw [← hq]; rw [pow_succ] at this; linarith
    have h3 : unitCount F v m j < 2 * layerRank F v m j * K * binSize F v m K j := by
      have : (q + 1) * (layerRank F v m j * K) ≤
          2 * binSize F v m K j * (layerRank F v m j * K) :=
        Nat.mul_le_mul_right _ (by omega)
      nlinarith
    unfold numBins
    apply Nat.le_of_lt_succ
    rw [Nat.div_lt_iff_lt_mul hB]
    rw [Nat.succ_mul]
    omega

omit hv hm in
/-- A bin of size at least two in layer `j` satisfies `B_j · d_j · K ≤ w(U_j)`. -/
theorem binSize_big {j : ℕ} (hb : 2 ≤ binSize F v m K j) :
    binSize F v m K j * (layerRank F v m j * K) ≤ mass m (layer F v m j) := by
  set q := mass m (layer F v m j) / (layerRank F v m j * K) with hq
  have hB : binSize F v m K j = 2 ^ Nat.log 2 q := rfl
  have hq0 : q ≠ 0 := by
    intro h0; rw [hB, h0] at hb; simp at hb
  have hdK : 0 < layerRank F v m j * K := by
    rcases Nat.eq_zero_or_pos (layerRank F v m j * K) with h | h
    · exfalso; apply hq0; rw [hq, h, Nat.div_zero]
    · exact h
  have : binSize F v m K j ≤ q := by rw [hB]; exact Nat.pow_log_le_self 2 hq0
  exact (Nat.le_div_iff_mul_le hdK).1 this

omit hv hm in
/-- **Size-one bins are deterministic**: their tape coordinate has a single value. -/
theorem bin_deterministic {b : Bin F v m K} (hb : binSize F v m K b.1 = 1)
    (u u' : Fin (binSize F v m K b.1)) : u = u' := by
  apply Fin.ext
  have := u.isLt; have := u'.isLt
  omega

/-! ### Unbiasedness, support, positivity -/

omit hv hm in
theorem Ex_slot (b : Bin F v m K) (i : ι) :
    Ex (fun u : Fin (binSize F v m K b.1) =>
        ((if slotRec F v m K b.1 b.2 u = some i then binSize F v m K b.1 else 0 : ℕ) : ℝ))
      = ((∑ u : Fin (binSize F v m K b.1),
          (if slotRec F v m K b.1 b.2 u = some i then 1 else 0 : ℕ) : ℕ) : ℝ) := by
  unfold Ex
  rw [Fintype.card_fin]
  have hB : (binSize F v m K b.1 : ℝ) ≠ 0 := by exact_mod_cast (binSize_pos F v m K b.1).ne'
  rw [div_eq_iff hB]
  push_cast
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro u _
  split_ifs <;> simp

/-- **Unbiasedness**: every record's expected output weight equals its weight. -/
theorem Ex_out (i : ι) : Ex (fun ω : Tape F v m K => (out F v m K ω i : ℝ)) = m i := by
  have e : (fun ω : Tape F v m K => (out F v m K ω i : ℝ)) = fun ω =>
      ((if i ∈ pb F v then m i else 0 : ℕ) : ℝ) + ∑ b : Bin F v m K,
        ((if slotRec F v m K b.1 b.2 (ω b) = some i then binSize F v m K b.1 else 0 : ℕ) : ℝ) := by
    funext ω; unfold out; push_cast; rfl
  rw [e, Ex_add, Ex_const, Ex_sum]
  have hcoord : ∀ b : Bin F v m K, Ex (fun ω : Tape F v m K =>
      ((if slotRec F v m K b.1 b.2 (ω b) = some i then binSize F v m K b.1 else 0 : ℕ) : ℝ))
      = ((∑ u : Fin (binSize F v m K b.1),
          (if slotRec F v m K b.1 b.2 u = some i then 1 else 0 : ℕ) : ℕ) : ℝ) := fun b =>
    (Ex_pi_coord (T := fun b : Bin F v m K => Fin (binSize F v m K b.1)) b
      (fun u => ((if slotRec F v m K b.1 b.2 u = some i then
      binSize F v m K b.1 else 0 : ℕ) : ℝ))).trans (Ex_slot F K b i)
  rw [Finset.sum_congr rfl fun b _ => hcoord b]
  rw [← Nat.cast_sum, ← Nat.cast_add]
  congr 1
  rw [Fintype.sum_sigma]
  have hlayer : ∀ j : Fin (Fintype.card ι),
      ∑ k : Fin (numBins F v m K j), ∑ u : Fin (binSize F v m K j),
        (if slotRec F v m K j k u = some i then 1 else 0)
        = if i ∈ rem F v m j then m i else 0 := by
    intro j
    rw [← slot_count F v m K j i]
    exact (Fintype.sum_prod_type' (fun k u => if slotRec F v m K j k u = some i then 1 else 0)).symm
  simp only [hlayer]
  obtain ⟨j₀, ⟨hj₀, hi₀⟩, huniq⟩ := existsUnique_layer F v hv hm (m := m) i
  by_cases hpb : i ∈ pb F v
  · simp only [hpb, ↓reduceIte]
    have : ∀ j : Fin (Fintype.card ι), (if i ∈ rem F v m j then m i else 0) = 0 := by
      intro j
      have : i ∉ rem F v m j := fun h => (Finset.mem_sdiff.1 h).2 hpb
      simp [this]
    simp [this]
  · simp only [hpb, ↓reduceIte, zero_add]
    rw [Finset.sum_eq_single ⟨j₀, hj₀⟩]
    · have : i ∈ rem F v m j₀ := Finset.mem_sdiff.2 ⟨hi₀, hpb⟩
      simp [this]
    · intro j _ hj
      have : i ∉ rem F v m j := by
        intro h
        apply hj
        exact Fin.ext (huniq j ⟨j.isLt, (Finset.mem_sdiff.1 h).1⟩)
      simp [this]
    · simp

/-- **Support bound**: on every tape at most `(2K+1) · rank` records have nonzero output weight. -/
theorem support_card_le (hK : 1 ≤ K) (ω : Tape F v m K) :
    (univ.filter fun i => out F v m K ω i ≠ 0).card ≤ (2 * K + 1) * totalRank F v := by
  set S2 := (univ : Finset (Bin F v m K)).biUnion
    (fun b => (slotRec F v m K b.1 b.2 (ω b)).toFinset) with hS2
  have hsub : (univ.filter fun i => out F v m K ω i ≠ 0) ⊆ pb F v ∪ S2 := by
    intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    by_cases hpb : i ∈ pb F v
    · exact Finset.mem_union_left _ hpb
    · apply Finset.mem_union_right
      by_contra hn
      apply hi
      unfold out
      simp only [hpb, ↓reduceIte, zero_add]
      apply Finset.sum_eq_zero
      intro b _
      rw [ite_eq_right_iff]
      intro hb
      exfalso
      apply hn
      rw [hS2, Finset.mem_biUnion]
      exact ⟨b, Finset.mem_univ _, by rw [hb]; simp⟩
  have hS2card : S2.card ≤ Fintype.card (Bin F v m K) := by
    calc S2.card ≤ ∑ b : Bin F v m K, (slotRec F v m K b.1 b.2 (ω b)).toFinset.card :=
          Finset.card_biUnion_le
      _ ≤ ∑ _b : Bin F v m K, 1 := Finset.sum_le_sum fun b _ => by
          cases slotRec F v m K b.1 b.2 (ω b) <;> simp
      _ = Fintype.card (Bin F v m K) := by simp
  have hbins : Fintype.card (Bin F v m K) ≤ 2 * K * totalRank F v := by
    rw [Fintype.card_sigma]
    simp only [Fintype.card_fin]
    calc ∑ j : Fin (Fintype.card ι), numBins F v m K j
        ≤ ∑ j : Fin (Fintype.card ι), 2 * K * layerRank F v m j :=
          Finset.sum_le_sum fun j _ => by
            have := numBins_le F K hv hm hK j; nlinarith
      _ = 2 * K * ∑ j ∈ range (Fintype.card ι), layerRank F v m j := by
          rw [← Finset.mul_sum, Fin.sum_univ_eq_sum_range (fun j => layerRank F v m j)]
      _ = 2 * K * totalRank F v := by rw [sum_layerRank F v hv hm]
  calc (univ.filter fun i => out F v m K ω i ≠ 0).card ≤ (pb F v ∪ S2).card :=
        Finset.card_le_card hsub
    _ ≤ (pb F v).card + S2.card := Finset.card_union_le _ _
    _ ≤ totalRank F v + 2 * K * totalRank F v := by rw [pb_card]; omega
    _ = (2 * K + 1) * totalRank F v := by ring

omit [FiniteDimensional F V] [DecidableEq ι] hv in
theorem liveMass_pos_iff {W : Type*} [AddCommGroup W] [Module F W] (ℓ : V →ₗ[F] W) :
    0 < liveMass F v ℓ m ↔ ∃ i, ℓ (v i) ≠ 0 := by
  rw [liveMass_eq_liveSet, Nat.pos_iff_ne_zero, Ne, Finset.sum_eq_zero_iff]
  constructor
  · intro h
    by_contra hall
    push Not at hall
    exact h fun i hi => absurd (hall i) ((mem_liveSet F v).1 hi)
  · rintro ⟨i, hi⟩ h
    exact (hm i).ne' (h i ((mem_liveSet F v).2 hi))

omit hv in
/-- **Exact positivity on every tape**: the output live mass of a test is positive iff its true
live mass is. -/
theorem liveMass_out_pos_iff {W : Type*} [AddCommGroup W] [Module F W] (ℓ : V →ₗ[F] W)
    (ω : Tape F v m K) : 0 < liveMass F v ℓ (out F v m K ω) ↔ 0 < liveMass F v ℓ m := by
  rw [liveMass_pos_iff F hm ℓ]
  constructor
  · intro h
    rw [liveMass_eq_liveSet, Nat.pos_iff_ne_zero, Ne, Finset.sum_eq_zero_iff] at h
    push Not at h
    obtain ⟨i, hi, -⟩ := h
    exact ⟨i, (mem_liveSet F v).1 hi⟩
  · rintro ⟨i, hi⟩
    obtain ⟨p, hp, hlp⟩ : ∃ p ∈ pb F v, ℓ (v p) ≠ 0 := by
      by_contra hall
      push Not at hall
      apply hi
      have hle : Submodule.span F (Set.range v) ≤ LinearMap.ker ℓ := by
        rw [← pb_span F v, Submodule.span_le]
        rintro _ ⟨x, hx, rfl⟩
        exact hall x (by exact_mod_cast hx)
      exact hle (Submodule.subset_span ⟨i, rfl⟩)
    have hout : m p ≤ out F v m K ω p := by
      unfold out; simp only [hp, ↓reduceIte]; exact Nat.le_add_right _ _
    rw [liveMass_eq_liveSet]
    calc 0 < m p := hm p
      _ ≤ out F v m K ω p := hout
      _ ≤ ∑ i ∈ liveSet F v ℓ, out F v m K ω i :=
        Finset.single_le_sum (f := fun i => out F v m K ω i) (fun _ _ => Nat.zero_le _)
          ((mem_liveSet F v).2 hlp)

/-! ### A test's estimate: decomposition, mean, bin contributions -/

section Test

variable {W : Type*} [AddCommGroup W] [Module F W]

omit hv hm in
theorem liveMass_out_eq (ℓ : V →ₗ[F] W) (ω : Tape F v m K) :
    liveMass F v ℓ (out F v m K ω) = baseLive F v m ℓ + ∑ b, contrib F v m K ℓ b (ω b) := by
  rw [liveMass_eq_liveSet]
  unfold out baseLive contrib
  rw [Finset.sum_add_distrib, Finset.sum_comm]

/-- The estimate is unbiased for every test. -/
theorem Ex_liveMass_out (ℓ : V →ₗ[F] W) :
    Ex (fun ω : Tape F v m K => (liveMass F v ℓ (out F v m K ω) : ℝ)) = liveMass F v ℓ m := by
  simp only [liveMass_eq_liveSet, Nat.cast_sum]
  rw [Ex_sum]
  exact Finset.sum_congr rfl fun i _ => Ex_out F K hv hm i

omit hv hm in
theorem contrib_le_binSize (ℓ : V →ₗ[F] W) (b : Bin F v m K) (u : Fin (binSize F v m K b.1)) :
    contrib F v m K ℓ b u ≤ binSize F v m K b.1 := by
  unfold contrib
  rcases h : slotRec F v m K b.1 b.2 u with _ | i₀
  · simp
  · simp only [Option.some.injEq]
    rw [Finset.sum_ite_eq]
    split_ifs <;> omega

omit hv hm in
theorem contrib_ne_zero (ℓ : V →ₗ[F] W) {b : Bin F v m K} {u : Fin (binSize F v m K b.1)}
    (h : contrib F v m K ℓ b u ≠ 0) :
    ∃ i, slotRec F v m K b.1 b.2 u = some i ∧ ℓ (v i) ≠ 0 := by
  unfold contrib at h
  obtain ⟨i, hi, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  refine ⟨i, ?_, (mem_liveSet F v).1 hi⟩
  by_contra hs
  exact hne (by simp [hs])

/-- **Bin contribution bound** (multiplied form): a bin of size at least two contributes at most
`W(ℓ)/K` to the estimate of `ℓ`, i.e. `contribution · K ≤ W(ℓ)`. -/
theorem contrib_mul_le (ℓ : V →ₗ[F] W) {b : Bin F v m K} (hb : 2 ≤ binSize F v m K b.1)
    (u : Fin (binSize F v m K b.1)) :
    (contrib F v m K ℓ b u : ℝ) * K ≤ liveMass F v ℓ m := by
  by_cases h0 : contrib F v m K ℓ b u = 0
  · rw [h0]; simp
  obtain ⟨i, hs, hl⟩ := contrib_ne_zero F K ℓ h0
  have hiU : i ∈ layer F v m b.1 := (Finset.mem_sdiff.1 (slotRec_mem F v m K hs)).1
  have hW := density_le_liveMass F v hv hm ℓ hiU hl
  have hd := layerRank_pos F v hv hm ⟨i, hiU⟩
  have hbig := binSize_big F K hb
  have hBK : (binSize F v m K b.1 : ℝ) * K ≤ density F v m b.1 := by
    unfold density
    rw [le_div_iff₀ (by exact_mod_cast hd)]
    have : ((binSize F v m K b.1 * (layerRank F v m b.1 * K) : ℕ) : ℝ)
        ≤ (mass m (layer F v m b.1) : ℝ) := by exact_mod_cast hbig
    push_cast at this; nlinarith
  have hc : (contrib F v m K ℓ b u : ℝ) ≤ binSize F v m K b.1 := by
    exact_mod_cast contrib_le_binSize F K ℓ b u
  have hK0 : (0 : ℝ) ≤ K := Nat.cast_nonneg _
  nlinarith

/-- **Bin contribution bound**: every random bin contributes at most `W(ℓ)/K`. -/
theorem contrib_le_div (hK : 1 ≤ K) (ℓ : V →ₗ[F] W) {b : Bin F v m K}
    (hb : 2 ≤ binSize F v m K b.1) (u : Fin (binSize F v m K b.1)) :
    (contrib F v m K ℓ b u : ℝ) ≤ liveMass F v ℓ m / K := by
  rw [le_div_iff₀ (by exact_mod_cast hK)]
  exact contrib_mul_le F K hv hm ℓ hb u

/-- **Per-test Chernoff bound**: `Pr(|est(ℓ) - W(ℓ)| > ε W(ℓ)) ≤ 2 exp(-K ε²/3)`. -/
theorem test_failure_le (hK : 1 ≤ K) (ℓ : V →ₗ[F] W) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    Pr (fun ω : Tape F v m K => ε * liveMass F v ℓ m <
        |(liveMass F v ℓ (out F v m K ω) : ℝ) - liveMass F v ℓ m|)
      ≤ 2 * Real.exp (-(K * ε ^ 2 / 3)) := by
  rcases Nat.eq_zero_or_pos (liveMass F v ℓ m) with hW0 | hWpos
  · -- dead test: the estimate is zero on every tape
    have hzero : ∀ ω : Tape F v m K, liveMass F v ℓ (out F v m K ω) = 0 := by
      intro ω
      by_contra hne
      have := (liveMass_out_pos_iff F K hm ℓ ω).1 (Nat.pos_of_ne_zero hne)
      omega
    calc Pr (fun ω : Tape F v m K => ε * liveMass F v ℓ m <
          |(liveMass F v ℓ (out F v m K ω) : ℝ) - liveMass F v ℓ m|)
        ≤ Ex (fun _ : Tape F v m K => (0 : ℝ)) := by
          apply Pr_le_Ex (fun _ => le_rfl)
          intro ω hω
          rw [hzero ω, hW0] at hω; simp at hω
      _ = 0 := Ex_const 0
      _ ≤ _ := by positivity
  set Wr : ℝ := ((liveMass F v ℓ m : ℕ) : ℝ) with hWr
  have hWr0 : 0 < Wr := by rw [hWr]; exact_mod_cast hWpos
  have hKr : (0 : ℝ) < K := by exact_mod_cast hK
  set X : ∀ b : Bin F v m K, Fin (binSize F v m K b.1) → ℝ :=
    fun b u => (contrib F v m K ℓ b u : ℝ) * K / Wr with hX
  set c : ℝ := (baseLive F v m ℓ : ℝ) * K / Wr with hc
  have hc0 : 0 ≤ c := by positivity
  have hadm : ∀ b, Admissible (X b) := by
    intro b
    rcases Nat.lt_or_ge (binSize F v m K b.1) 2 with hb | hb
    · right
      have hb1 : binSize F v m K b.1 = 1 := by have := binSize_pos F v m K b.1; omega
      refine ⟨fun x y => by rw [bin_deterministic F K hb1 x y], fun x => by positivity⟩
    · left
      intro x
      refine ⟨by positivity, ?_⟩
      rw [hX, div_le_one hWr0]
      exact contrib_mul_le F K hv hm ℓ hb x
  have hS : ∀ ω : Tape F v m K, c + ∑ b, X b (ω b)
      = (K / Wr) * (liveMass F v ℓ (out F v m K ω) : ℝ) := by
    intro ω
    rw [liveMass_out_eq F K ℓ ω, hc, hX]
    push_cast
    rw [mul_add, Finset.mul_sum]
    congr 1
    · ring
    · exact Finset.sum_congr rfl fun b _ => by ring
  have hμ : c + ∑ b, Ex (X b) = K := by
    have e1 : c + ∑ b, Ex (X b) = Ex (fun ω : Tape F v m K => c + ∑ b, X b (ω b)) := by
      rw [Ex_add, Ex_const, Ex_sum]
      congr 1
      exact Finset.sum_congr rfl fun b _ => (Ex_pi_coord (T := fun b : Bin F v m K => Fin (binSize F v m K b.1)) b (X b)).symm
    rw [e1]
    simp only [hS]
    rw [Ex_const_mul, Ex_liveMass_out F K hv hm ℓ, ← hWr]
    field_simp
  have hch := chernoff X c hc0 hadm hε0 hε1.le
  rw [hμ] at hch
  calc Pr (fun ω : Tape F v m K => ε * liveMass F v ℓ m <
        |(liveMass F v ℓ (out F v m K ω) : ℝ) - liveMass F v ℓ m|)
      ≤ Pr (fun ω : Tape F v m K => ε * K < |c + ∑ b, X b (ω b) - K|) := by
        apply Pr_mono
        intro ω hω
        rw [hS ω]
        have e : (K / Wr) * (liveMass F v ℓ (out F v m K ω) : ℝ) - K
            = (K / Wr) * ((liveMass F v ℓ (out F v m K ω) : ℝ) - Wr) := by
          field_simp
        rw [e, abs_mul, abs_of_pos (div_pos hKr hWr0)]
        have : ε * K = (K / Wr) * (ε * Wr) := by field_simp
        rw [this]
        exact mul_lt_mul_of_pos_left hω (div_pos hKr hWr0)
    _ ≤ 2 * Real.exp (-(ε ^ 2 * K / 3)) := hch
    _ = 2 * Real.exp (-(K * ε ^ 2 / 3)) := by ring_nf

end Test

/-! ### Simultaneous accuracy and the final theorem -/

section Final

variable {W : Type*} [AddCommGroup W] [Module F W]

/-- **Union bound over a finite family of tests**: with
`K ≥ 3 ε⁻² ln (2 |Q| / δ)`, all tests of `Q` are estimated within relative error `ε`
simultaneously with probability at least `1 - δ`. -/
theorem all_tests_good (hK : 1 ≤ K) (Q : Finset (V →ₗ[F] W)) {ε δ : ℝ} (hε0 : 0 < ε)
    (hε1 : ε < 1) (hδ0 : 0 < δ) (hKb : 3 / ε ^ 2 * Real.log (2 * Q.card / δ) ≤ K) :
    1 - δ ≤ Pr (fun ω : Tape F v m K => ∀ ℓ ∈ Q,
      |(liveMass F v ℓ (out F v m K ω) : ℝ) - liveMass F v ℓ m| ≤ ε * liveMass F v ℓ m) := by
  have hbad : Pr (fun ω : Tape F v m K => ∃ ℓ ∈ Q, ε * liveMass F v ℓ m <
      |(liveMass F v ℓ (out F v m K ω) : ℝ) - liveMass F v ℓ m|) ≤ δ := by
    calc _ ≤ ∑ ℓ ∈ Q, Pr (fun ω : Tape F v m K => ε * liveMass F v ℓ m <
            |(liveMass F v ℓ (out F v m K ω) : ℝ) - liveMass F v ℓ m|) := Pr_exists_le Q _
      _ ≤ ∑ _ℓ ∈ Q, 2 * Real.exp (-(K * ε ^ 2 / 3)) :=
          Finset.sum_le_sum fun ℓ _ => test_failure_le F K hv hm hK ℓ hε0 hε1
      _ = Q.card * (2 * Real.exp (-(K * ε ^ 2 / 3))) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ δ := by
          rcases Nat.eq_zero_or_pos Q.card with h0 | hpos
          · rw [h0]; simpa using hδ0.le
          · have hc : (0 : ℝ) < Q.card := by exact_mod_cast hpos
            have harg : 0 < 2 * (Q.card : ℝ) / δ := by positivity
            have hL : Real.log (2 * Q.card / δ) ≤ K * ε ^ 2 / 3 := by
              have h1 := mul_le_mul_of_nonneg_right hKb (by positivity : (0 : ℝ) ≤ ε ^ 2 / 3)
              have hε2 : ε ^ 2 ≠ 0 := by positivity
              calc Real.log (2 * Q.card / δ)
                  = 3 / ε ^ 2 * Real.log (2 * Q.card / δ) * (ε ^ 2 / 3) := by field_simp
                _ ≤ K * (ε ^ 2 / 3) := h1
                _ = K * ε ^ 2 / 3 := by ring
            have hexp : Real.exp (-(K * ε ^ 2 / 3)) ≤ δ / (2 * Q.card) := by
              calc Real.exp (-(K * ε ^ 2 / 3)) ≤ Real.exp (-Real.log (2 * Q.card / δ)) :=
                    Real.exp_le_exp.2 (by linarith)
                _ = δ / (2 * Q.card) := by
                    rw [Real.exp_neg, Real.exp_log harg]; field_simp
            calc (Q.card : ℝ) * (2 * Real.exp (-(K * ε ^ 2 / 3)))
                ≤ Q.card * (2 * (δ / (2 * Q.card))) := by gcongr
              _ = δ := by field_simp
  calc 1 - δ ≤ 1 - Pr (fun ω : Tape F v m K => ∃ ℓ ∈ Q, ε * liveMass F v ℓ m <
        |(liveMass F v ℓ (out F v m K ω) : ℝ) - liveMass F v ℓ m|) := by linarith
    _ = Pr (fun ω : Tape F v m K => ¬ ∃ ℓ ∈ Q, ε * liveMass F v ℓ m <
        |(liveMass F v ℓ (out F v m K ω) : ℝ) - liveMass F v ℓ m|) := (Pr_not _).symm
    _ ≤ _ := Pr_mono fun ω h ℓ hℓ => not_lt.1 fun hlt => h ⟨ℓ, hℓ, hlt⟩

end Final

universe w

/-- **Layered counter** (note §6, "Bounded support without the layer logarithm"; integer form).
Records with nonzero vectors `v i` and positive integer weights `m i`; tests are linear maps
`ℓ : V →ₗ[F] W`, with live mass `W(ℓ) = ∑_{ℓ (v i) ≠ 0} m i`. For every integer `K ≥ 1` there is a
random scheme (a uniform tape `Ω`, integer output weights `out ω i`), not depending on the tests,
such that on every tape at most `(2K+2) · rank` records receive nonzero weight, every record's
expected output weight is its weight, a test's output live mass is positive iff its true live mass
is (on every tape, for every test), and for every finite family `Q` of tests, `0 < ε < 1`,
`δ > 0` and `K ≥ 3 ε⁻² ln (2|Q|/δ)`, all tests of `Q` are within relative error `ε` simultaneously
with probability at least `1 - δ`. (`rank` is the dimension of the span of all record vectors,
which is at most `finrank V`; the note applies this with wedge vectors, `rank ≤ binom(k,p)`.) -/
theorem layered_counter (hK : 1 ≤ K) :
    ∃ (Ω : Type) (_ : Fintype Ω) (_ : Nonempty Ω) (est : Ω → ι → ℕ),
      (∀ ω, (univ.filter fun i => est ω i ≠ 0).card ≤ (2 * K + 2) * totalRank F v) ∧
      (∀ i, Ex (fun ω => (est ω i : ℝ)) = m i) ∧
      (∀ (W : Type w) [AddCommGroup W] [Module F W] (ℓ : V →ₗ[F] W) (ω : Ω),
        0 < liveMass F v ℓ (est ω) ↔ 0 < liveMass F v ℓ m) ∧
      (∀ (W : Type w) [AddCommGroup W] [Module F W] (Q : Finset (V →ₗ[F] W)) (ε δ : ℝ),
        0 < ε → ε < 1 → 0 < δ → 3 / ε ^ 2 * Real.log (2 * Q.card / δ) ≤ K →
        1 - δ ≤ Pr (fun ω => ∀ ℓ ∈ Q,
          |(liveMass F v ℓ (est ω) : ℝ) - liveMass F v ℓ m| ≤ ε * liveMass F v ℓ m)) := by
  refine ⟨Tape F v m K, inferInstance, inferInstance, out F v m K, ?_, ?_, ?_, ?_⟩
  · intro ω
    calc _ ≤ (2 * K + 1) * totalRank F v := support_card_le F K hv hm hK ω
      _ ≤ (2 * K + 2) * totalRank F v := Nat.mul_le_mul_right _ (by omega)
  · exact Ex_out F K hv hm
  · intro W _ _ ℓ ω
    exact liveMass_out_pos_iff F K hm ℓ ω
  · intro W _ _ Q ε δ hε0 hε1 hδ0 hKb
    exact all_tests_good F K hv hm hK Q hε0 hε1 hδ0 hKb

omit hm in
/-- **Layered counter, rational weights**: scale positive rational weights by a common
denominator `D`, run the integer scheme, divide by `D`. Expectations, exact positivity, support
and simultaneous relative accuracy are as in `layered_counter`. -/
theorem layered_counter_rat (q : ι → ℚ) (hq : ∀ i, 0 < q i) (hK : 1 ≤ K) :
    ∃ (Ω : Type) (_ : Fintype Ω) (_ : Nonempty Ω) (D : ℕ) (est : Ω → ι → ℕ), 0 < D ∧
      (∀ ω, (univ.filter fun i => est ω i ≠ 0).card ≤ (2 * K + 2) * totalRank F v) ∧
      (∀ i, Ex (fun ω => (est ω i : ℝ) / D) = q i) ∧
      (∀ (W : Type w) [AddCommGroup W] [Module F W] (ℓ : V →ₗ[F] W) (ω : Ω),
        0 < liveMass F v ℓ (est ω) ↔ ∃ i, ℓ (v i) ≠ 0) ∧
      (∀ (W : Type w) [AddCommGroup W] [Module F W] (Q : Finset (V →ₗ[F] W)) (ε δ : ℝ),
        0 < ε → ε < 1 → 0 < δ → 3 / ε ^ 2 * Real.log (2 * Q.card / δ) ≤ K →
        1 - δ ≤ Pr (fun ω => ∀ ℓ ∈ Q,
          |(liveMass F v ℓ (est ω) : ℝ) / D - ∑ i ∈ liveSet F v ℓ, (q i : ℝ)|
            ≤ ε * ∑ i ∈ liveSet F v ℓ, (q i : ℝ))) := by
  classical
  set D : ℕ := ∏ i, (q i).den with hD
  have hDpos : 0 < D := Finset.prod_pos fun i _ => (q i).den_pos
  set mq : ι → ℕ := fun i => ((q i).num * ∏ j ∈ univ.erase i, ((q j).den : ℤ)).toNat with hmq
  have hmq_cast : ∀ i, ((mq i : ℕ) : ℚ) = q i * D := by
    intro i
    have hnum : 0 < (q i).num := Rat.num_pos.2 (hq i)
    have hprod : 0 ≤ ∏ j ∈ univ.erase i, ((q j).den : ℤ) :=
      Finset.prod_nonneg fun j _ => by positivity
    have h1 : ((mq i : ℕ) : ℤ) = (q i).num * ∏ j ∈ univ.erase i, ((q j).den : ℤ) :=
      Int.toNat_of_nonneg (mul_nonneg hnum.le hprod)
    have h2 : ((mq i : ℕ) : ℚ) = ((q i).num : ℚ) * ∏ j ∈ univ.erase i, ((q j).den : ℚ) := by
      have := congrArg (fun z : ℤ => (z : ℚ)) h1
      push_cast at this; exact this
    rw [h2, hD, Nat.cast_prod, ← Finset.mul_prod_erase univ (fun j => ((q j).den : ℚ))
      (Finset.mem_univ i), ← mul_assoc, Rat.mul_den_eq_num]
  have hmq_pos : ∀ i, 0 < mq i := by
    intro i
    have : (0 : ℚ) < mq i := by
      rw [hmq_cast]; exact mul_pos (hq i) (by exact_mod_cast hDpos)
    exact_mod_cast this
  have hmq_real : ∀ i, ((mq i : ℕ) : ℝ) / D = (q i : ℝ) := by
    intro i
    have hDR : (D : ℝ) ≠ 0 := by exact_mod_cast hDpos.ne'
    rw [div_eq_iff hDR]
    have := congrArg (fun x : ℚ => (x : ℝ)) (hmq_cast i)
    push_cast at this; exact this
  have hW : ∀ {W : Type w} [AddCommGroup W] [Module F W] (ℓ : V →ₗ[F] W),
      (liveMass F v ℓ mq : ℝ) / D = ∑ i ∈ liveSet F v ℓ, (q i : ℝ) := by
    intro W _ _ ℓ
    rw [liveMass_eq_liveSet, Nat.cast_sum, Finset.sum_div]
    exact Finset.sum_congr rfl fun i _ => hmq_real i
  refine ⟨Tape F v mq K, inferInstance, inferInstance, D, out F v mq K, hDpos, ?_, ?_, ?_, ?_⟩
  · intro ω
    calc _ ≤ (2 * K + 1) * totalRank F v := support_card_le F K hv hmq_pos hK ω
      _ ≤ (2 * K + 2) * totalRank F v := Nat.mul_le_mul_right _ (by omega)
  · intro i
    rw [show (fun ω : Tape F v mq K => ((out F v mq K ω i : ℕ) : ℝ) / D)
        = fun ω => (D : ℝ)⁻¹ * (out F v mq K ω i : ℝ) by funext ω; ring,
      Ex_const_mul, Ex_out F K hv hmq_pos i, ← hmq_real i]
    ring
  · intro W _ _ ℓ ω
    rw [liveMass_out_pos_iff F K hmq_pos ℓ ω, liveMass_pos_iff F hmq_pos ℓ]
  · intro W _ _ Q ε δ hε0 hε1 hδ0 hKb
    refine le_trans (all_tests_good F K hv hmq_pos hK Q hε0 hε1 hδ0 hKb) (Pr_mono ?_)
    intro ω h ℓ hℓ
    have hDR : (0 : ℝ) < D := by exact_mod_cast hDpos
    rw [← hW ℓ, ← sub_div, abs_div, abs_of_pos hDR, mul_div_assoc', div_le_div_iff_of_pos_right hDR]
    exact h ℓ hℓ

end Scheme

end Counter

end FilteredWords
