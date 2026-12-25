module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.Ring.Abs
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.GroupTheory.Perm.Fin
public import Mathlib.GroupTheory.Perm.Sign
public import Mathlib.Order.Partition.Finpartition
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

@[expose] public section
namespace AdaptiveMCSP
open Finset
open scoped Classical
noncomputable section

/-!
# Partition-Lattice Möbius Inversion and Binary-Character Expansion

Formalization of the partition-lattice Möbius inversion, rank-truncated coefficient bounds,
low-rank partition count, and binary-character expansion of within-class equality from
Section 3.1 ("Removing repeated queries") of `Paper.typ`:

1. Partition lattice `SlotPartition n₀ := Finpartition (univ : Finset (Fin n₀))`, rank
   `rank π = n₀ - #π.parts`, and Möbius function
   `μ(π, σ) = ∏_{B ∈ σ.parts} (-1)^(k_B - 1) * (k_B - 1)!`.
2. Exact Möbius inversion identity for the kernel partition `kerPartition g` of a tuple
   `g : Fin n₀ → β`, proved via cyclic orderings and even-odd permutation cancellation.
3. Rank-truncated Möbius coefficient bound `|μ(π, σ)| ≤ K!` for `rank σ ≤ K`, and low-rank
   partition count `#{π | rank π ≤ K} ≤ (1 + n₀^2)^K` (and `< K`).
4. Binary-character expansion of within-class equality on `Fin m → Bool`, showing that
   `[g i = g j]` and `[g constant on each block of σ]` are uniform averages of products of
   single-slot `±1` signs with total absolute coefficient `1`.
-/

/-! ### Section 1: Partition lattice, rank, Möbius function, and kernel partition -/

/-- Partitions of the slot index set `Fin n₀`. -/
abbrev SlotPartition (n₀ : ℕ) := Finpartition (univ : Finset (Fin n₀))

/-- The blocks of `π` contained in a block `B`. -/
def subBlocks {n₀ : ℕ} (π : SlotPartition n₀) (B : Finset (Fin n₀)) : Finset (Finset (Fin n₀)) :=
  π.parts.filter (· ⊆ B)

/-- The rank of a partition of `Fin n₀`: number of slots minus number of parts. -/
def rank {n₀ : ℕ} (π : SlotPartition n₀) : ℕ :=
  n₀ - π.parts.card

/-- The Möbius function on the partition lattice of `Fin n₀`:
`μ(π, σ) = ∏_{B ∈ σ} (-1)^(k_B - 1) * (k_B - 1)!` when `π ≤ σ`, and `0` otherwise. -/
def mobius {n₀ : ℕ} (π σ : SlotPartition n₀) : ℤ :=
  if π ≤ σ then
    ∏ B ∈ σ.parts, (-1 : ℤ) ^ ((subBlocks π B).card - 1) * (((subBlocks π B).card - 1).factorial : ℤ)
  else 0

/-- Predicate asserting that `g` is constant on every block of `σ`. -/
def isConstOn {n₀ : ℕ} {β : Type*} (g : Fin n₀ → β) (σ : SlotPartition n₀) : Prop :=
  ∀ B ∈ σ.parts, ∀ i ∈ B, ∀ j ∈ B, g i = g j

/-- The kernel partition of `g : Fin n₀ → β`, whose blocks are the fibers of `g`. -/
def kerPartition {n₀ : ℕ} {β : Type*} (g : Fin n₀ → β) : SlotPartition n₀ :=
  Finpartition.ofSetoid (Setoid.ker g)

lemma card_parts_le {n₀ : ℕ} (π : SlotPartition n₀) : π.parts.card ≤ n₀ := by
  simpa using π.card_parts_le_card

lemma rank_bot {n₀ : ℕ} : rank (⊥ : SlotPartition n₀) = 0 := by
  simp [rank]

lemma rank_mono {n₀ : ℕ} {π σ : SlotPartition n₀} (h : π ≤ σ) : rank π ≤ rank σ := by
  unfold rank
  exact Nat.sub_le_sub_left (Finpartition.card_mono h) n₀

lemma eq_bot_of_rank_eq_zero {n₀ : ℕ} {π : SlotPartition n₀} (h : rank π = 0) : π = ⊥ := by
  have hcard : π.parts.card = n₀ := by
    have hle := card_parts_le π
    unfold rank at h
    omega
  ext B
  constructor
  · intro hB
    rw [Finpartition.mem_bot_iff]
    have hcard_one : B.card = 1 := by
      have hsum : ∑ A ∈ π.parts, A.card = n₀ := by simpa using π.sum_card_parts
      have hpos : ∀ A ∈ π.parts, 1 ≤ A.card := fun A hA =>
        Finset.one_le_card.mpr (π.nonempty_of_mem_parts hA)
      by_contra hne
      have hge2 : 2 ≤ B.card := by
        have := hpos B hB
        omega
      have hsum_gt : π.parts.card < ∑ A ∈ π.parts, A.card := by
        rw [← Finset.add_sum_erase _ _ hB]
        have herase : (π.parts.erase B).card ≤ ∑ A ∈ π.parts.erase B, A.card := by
          calc
            (π.parts.erase B).card = ∑ _A ∈ π.parts.erase B, 1 := by simp
            _ ≤ ∑ A ∈ π.parts.erase B, A.card :=
              Finset.sum_le_sum fun A hA => hpos A (Finset.mem_of_mem_erase hA)
        have hcard_erase : (π.parts.erase B).card + 1 = π.parts.card :=
          Finset.card_erase_add_one hB
        omega
      omega
    obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp hcard_one
    exact ⟨a, mem_univ a, rfl⟩
  · intro hB
    rw [Finpartition.mem_bot_iff] at hB
    obtain ⟨a, _, rfl⟩ := hB
    have hmem := π.part_mem.mpr (mem_univ a)
    have ha : a ∈ π.part a := π.mem_part (mem_univ a)
    have hcard_one : (π.part a).card = 1 := by
      have hsum : ∑ A ∈ π.parts, A.card = n₀ := by simpa using π.sum_card_parts
      have hpos : ∀ A ∈ π.parts, 1 ≤ A.card := fun A hA =>
        Finset.one_le_card.mpr (π.nonempty_of_mem_parts hA)
      by_contra hne
      have hge2 : 2 ≤ (π.part a).card := by
        have := hpos _ hmem
        omega
      have hsum_gt : π.parts.card < ∑ A ∈ π.parts, A.card := by
        rw [← Finset.add_sum_erase _ _ hmem]
        have herase : (π.parts.erase (π.part a)).card ≤ ∑ A ∈ π.parts.erase (π.part a), A.card := by
          calc
            (π.parts.erase (π.part a)).card = ∑ _A ∈ π.parts.erase (π.part a), 1 := by simp
            _ ≤ ∑ A ∈ π.parts.erase (π.part a), A.card :=
              Finset.sum_le_sum fun A hA => hpos A (Finset.mem_of_mem_erase hA)
        have hcard_erase : (π.parts.erase (π.part a)).card + 1 = π.parts.card :=
          Finset.card_erase_add_one hmem
        omega
      omega
    obtain ⟨b, hb⟩ := Finset.card_eq_one.mp hcard_one
    rw [hb] at ha
    have hab : a = b := Finset.mem_singleton.mp ha
    subst hab
    rwa [← hb]

lemma subBlocks_nonempty {n₀ : ℕ} {π σ : SlotPartition n₀} (h : π ≤ σ)
    {B : Finset (Fin n₀)} (hB : B ∈ σ.parts) : (subBlocks π B).Nonempty := by
  obtain ⟨A, hA, hAB⟩ := Finpartition.exists_le_of_le h hB
  exact ⟨A, mem_filter.mpr ⟨hA, hAB⟩⟩

lemma one_le_card_subBlocks {n₀ : ℕ} {π σ : SlotPartition n₀} (h : π ≤ σ)
    {B : Finset (Fin n₀)} (hB : B ∈ σ.parts) : 1 ≤ (subBlocks π B).card :=
  Finset.one_le_card.mpr (subBlocks_nonempty h hB)

lemma biUnion_subBlocks {n₀ : ℕ} {π σ : SlotPartition n₀} (h : π ≤ σ)
    {B : Finset (Fin n₀)} (hB : B ∈ σ.parts) : (subBlocks π B).biUnion id = B := by
  ext x
  simp only [mem_biUnion, subBlocks, mem_filter, id_eq]
  constructor
  · rintro ⟨A, ⟨_, hAB⟩, hxA⟩
    exact hAB hxA
  · intro hxB
    refine ⟨π.part x, ⟨π.part_mem.mpr (mem_univ x), ?_⟩, π.mem_part (mem_univ x)⟩
    obtain ⟨B', hB', hsub⟩ := h (π.part_mem.mpr (mem_univ x))
    have hxB' : x ∈ B' := hsub (π.mem_part (mem_univ x))
    have hEq : B' = B := σ.eq_of_mem_parts hB' hB hxB' hxB
    exact hEq ▸ hsub

lemma subBlocks_pairwiseDisjoint {n₀ : ℕ} {π σ : SlotPartition n₀} :
    Set.PairwiseDisjoint (σ.parts : Set (Finset (Fin n₀))) (subBlocks π) := by
  intro B₁ hB₁ B₂ hB₂ hne
  change Disjoint (subBlocks π B₁) (subBlocks π B₂)
  rw [Finset.disjoint_left]
  intro A hA₁ hA₂
  simp only [subBlocks, mem_filter] at hA₁ hA₂
  obtain ⟨x, hxA⟩ := π.nonempty_of_mem_parts hA₁.1
  exact hne (σ.eq_of_mem_parts hB₁ hB₂ (hA₁.2 hxA) (hA₂.2 hxA))

lemma biUnion_sigma_subBlocks {n₀ : ℕ} {π σ : SlotPartition n₀} (h : π ≤ σ) :
    σ.parts.biUnion (subBlocks π) = π.parts := by
  ext A
  simp only [mem_biUnion, subBlocks, mem_filter]
  constructor
  · rintro ⟨B, _, hA, _⟩
    exact hA
  · intro hA
    obtain ⟨B, hB, hAB⟩ := h hA
    exact ⟨B, hB, hA, hAB⟩

lemma sum_card_subBlocks {n₀ : ℕ} {π σ : SlotPartition n₀} (h : π ≤ σ) :
    ∑ B ∈ σ.parts, (subBlocks π B).card = π.parts.card := by
  rw [← Finset.card_biUnion subBlocks_pairwiseDisjoint, biUnion_sigma_subBlocks h]

lemma sum_card_subBlocks_sub_one {n₀ : ℕ} {π σ : SlotPartition n₀} (h : π ≤ σ) :
    ∑ B ∈ σ.parts, ((subBlocks π B).card - 1) = rank σ - rank π := by
  have hsum := sum_card_subBlocks h
  have h1 : ∑ B ∈ σ.parts, ((subBlocks π B).card - 1) + σ.parts.card = π.parts.card := by
    calc
      ∑ B ∈ σ.parts, ((subBlocks π B).card - 1) + σ.parts.card
          = ∑ B ∈ σ.parts, ((subBlocks π B).card - 1 + 1) := by
            rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one]
      _ = ∑ B ∈ σ.parts, (subBlocks π B).card := by
            refine Finset.sum_congr rfl fun B hB => ?_
            have := one_le_card_subBlocks h hB
            omega
      _ = π.parts.card := hsum
  have hle1 : σ.parts.card ≤ π.parts.card := Finpartition.card_mono h
  have hle2 : π.parts.card ≤ n₀ := card_parts_le π
  unfold rank
  omega

lemma eq_of_le_of_card_subBlocks_le_one {n₀ : ℕ} {π σ : SlotPartition n₀} (h : π ≤ σ)
    (h1 : ∀ B ∈ σ.parts, (subBlocks π B).card ≤ 1) : π = σ := by
  ext B
  constructor
  · intro hB
    obtain ⟨C, hC, hBC⟩ := h hB
    have hcard : (subBlocks π C).card = 1 :=
      le_antisymm (h1 C hC) (one_le_card_subBlocks h hC)
    obtain ⟨A, hAeq⟩ := Finset.card_eq_one.mp hcard
    have hBmem : B ∈ subBlocks π C := mem_filter.mpr ⟨hB, hBC⟩
    rw [hAeq, mem_singleton] at hBmem
    have hCeq : C = B := by
      rw [← biUnion_subBlocks h hC, hAeq, Finset.singleton_biUnion, id_eq, hBmem]
    rwa [← hCeq]
  · intro hB
    have hcard : (subBlocks π B).card = 1 :=
      le_antisymm (h1 B hB) (one_le_card_subBlocks h hB)
    obtain ⟨A, hAeq⟩ := Finset.card_eq_one.mp hcard
    have hAmem : A ∈ subBlocks π B := by rw [hAeq]; exact mem_singleton_self A
    have hBeq : B = A := by
      rw [← biUnion_subBlocks h hB, hAeq, Finset.singleton_biUnion, id_eq]
    rw [hBeq]
    exact (mem_filter.mp hAmem).1

lemma mobius_self {n₀ : ℕ} (π : SlotPartition n₀) : mobius π π = 1 := by
  unfold mobius
  simp only [le_refl, ↓reduceIte]
  refine Finset.prod_eq_one fun B hB => ?_
  have hsub : subBlocks π B = {B} := by
    ext A
    simp only [subBlocks, mem_filter, mem_singleton]
    constructor
    · rintro ⟨hA, hAB⟩
      obtain ⟨x, hxA⟩ := π.nonempty_of_mem_parts hA
      exact π.eq_of_mem_parts hA hB hxA (hAB hxA)
    · rintro rfl
      exact ⟨hB, Subset.rfl⟩
  simp [hsub]

lemma isConstOn_iff_le_kerPartition {n₀ : ℕ} {β : Type*} (g : Fin n₀ → β) (σ : SlotPartition n₀) :
    isConstOn g σ ↔ σ ≤ kerPartition g := by
  constructor
  · intro hconst B hB
    obtain ⟨i, hiB⟩ := σ.nonempty_of_mem_parts hB
    refine ⟨(kerPartition g).part i, (kerPartition g).part_mem.mpr (mem_univ i), ?_⟩
    intro j hjB
    rw [kerPartition, Finpartition.mem_part_ofSetoid_iff_rel]
    exact hconst B hB i hiB j hjB
  · intro hle B hB i hiB j hjB
    obtain ⟨C, hC, hBC⟩ := hle hB
    have hiC : i ∈ C := hBC hiB
    have hjC : j ∈ C := hBC hjB
    have hpart : (kerPartition g).part i = C := (kerPartition g).part_eq_of_mem hC hiC
    rw [← hpart, kerPartition, Finpartition.mem_part_ofSetoid_iff_rel] at hjC
    exact hjC

/-! ### Section 2: Cyclic orderings, permutation cancellation, and exact Möbius inversion -/

/-- A permutation `c : Equiv.Perm α` consists of a single cycle (single orbit) if every element
is reachable from every other element by non-negative iterates of `c`. -/
def SingleOrbit {α : Type*} (c : Equiv.Perm α) : Prop :=
  ∀ x y : α, ∃ k : ℕ, (c ^ k) x = y

lemma sum_sign_perm {α : Type*} [Fintype α] [DecidableEq α] :
    ∑ p : Equiv.Perm α, (Equiv.Perm.sign p : ℤ) = if Fintype.card α ≤ 1 then 1 else 0 := by
  by_cases hcard : Fintype.card α ≤ 1
  · simp only [hcard, ↓reduceIte]
    have hsub : Subsingleton α := Fintype.card_le_one_iff_subsingleton.mp hcard
    have huniv : (univ : Finset (Equiv.Perm α)) = {1} := by
      ext p
      simp only [mem_univ, mem_singleton, true_iff]
      exact Equiv.ext fun x => Subsingleton.elim _ _
    rw [huniv]
    simp
  · simp only [hcard, ↓reduceIte]
    have hgt : 1 < Fintype.card α := by omega
    obtain ⟨a, b, hab⟩ := Fintype.one_lt_card_iff.mp hgt
    let t : Equiv.Perm α := Equiv.swap a b
    have ht : (Equiv.Perm.sign t : ℤ) = -1 := by
      simp [t, Equiv.Perm.sign_swap hab]
    have hsum : ∑ p : Equiv.Perm α, (Equiv.Perm.sign p : ℤ) =
        - ∑ p : Equiv.Perm α, (Equiv.Perm.sign p : ℤ) := by
      calc
        ∑ p : Equiv.Perm α, (Equiv.Perm.sign p : ℤ)
            = ∑ p : Equiv.Perm α, (Equiv.Perm.sign (t * p) : ℤ) :=
              (Equiv.sum_comp (Equiv.mulLeft t) fun p => (Equiv.Perm.sign p : ℤ)).symm
        _ = ∑ p : Equiv.Perm α, (-(Equiv.Perm.sign p : ℤ)) := by
              refine Finset.sum_congr rfl fun p _ => ?_
              rw [map_mul, Units.val_mul, ht]
              ring
        _ = - ∑ p : Equiv.Perm α, (Equiv.Perm.sign p : ℤ) := by
              rw [Finset.sum_neg_distrib]
    linarith

private lemma finRotate_apply_of_ne_last {n : ℕ} {k : Fin (n + 1)} (hk : k ≠ Fin.last n) :
    (finRotate (n + 1) k).val = k.val + 1 :=
  coe_finRotate_of_ne_last hk

private lemma finRotate_pow_zero (n : ℕ) (k : Fin (n + 1)) :
    ((finRotate (n + 1) ^ k.val) 0) = k := by
  obtain ⟨m, hm⟩ := k
  induction m with
  | zero => simp
  | succ m ih =>
    have hm' : m < n + 1 := Nat.lt_of_succ_lt hm
    rw [pow_succ', Equiv.Perm.mul_apply, ih hm']
    apply Fin.ext
    have hne : (⟨m, hm'⟩ : Fin (n + 1)) ≠ Fin.last n := by
      intro h
      have : m = n := congrArg Fin.val h
      omega
    exact finRotate_apply_of_ne_last hne

private lemma finRotate_pow_succ_id (n : ℕ) :
    finRotate (n + 1) ^ (n + 1) = 1 := by
  have hlast : (finRotate (n + 1) ^ n) 0 = Fin.last n := finRotate_pow_zero n (Fin.last n)
  have h0 : (finRotate (n + 1) ^ (n + 1)) 0 = 0 := by
    rw [pow_succ', Equiv.Perm.mul_apply, hlast, finRotate_last]
  apply Equiv.ext
  intro i
  rw [← finRotate_pow_zero n i, ← Equiv.Perm.mul_apply, ← pow_add,
    Nat.add_comm (n + 1) i.val, pow_add, Equiv.Perm.mul_apply, h0, Equiv.Perm.one_apply]

private lemma singleOrbit_fin_iff (n : ℕ) (c : Equiv.Perm (Fin (n + 1))) :
    SingleOrbit c ↔ ∃ g : Equiv.Perm (Fin (n + 1)), g 0 = 0 ∧ g * finRotate (n + 1) * g⁻¹ = c := by
  constructor
  · intro hc
    let f : Fin (n + 1) → Fin (n + 1) := fun k => (c ^ k.val) 0
    have hsurj : Function.Surjective f := by
      intro y
      have hex : ∃ k : ℕ, (c ^ k) 0 = y := hc 0 y
      let m := Nat.find hex
      have hm : (c ^ m) 0 = y := Nat.find_spec hex
      have hmlt : m < n + 1 := by
        by_contra hge
        push Not at hge
        let g' : Fin (n + 2) → Fin (n + 1) := fun j => (c ^ j.val) 0
        have hnotinj : ¬ Function.Injective g' := by
          intro hinj
          have := Fintype.card_le_of_injective g' hinj
          simp at this
        rw [Function.Injective] at hnotinj
        push Not at hnotinj
        obtain ⟨i, j, hij, hne⟩ := hnotinj
        wlog hlt : i.val < j.val generalizing i j
        · exact this j i hij.symm hne.symm (by omega)
        have hdiff : (c ^ (j.val - i.val)) 0 = 0 := by
          have h1 : (c ^ i.val) ((c ^ (j.val - i.val)) 0) = (c ^ i.val) 0 := by
            rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.add_sub_of_le (le_of_lt hlt)]
            exact hij.symm
          exact (c ^ i.val).injective h1
        have hle : j.val - i.val ≤ m := by omega
        have hlt_m : m - (j.val - i.val) < m := by omega
        have hsmaller : (c ^ (m - (j.val - i.val))) 0 = y := by
          calc
            (c ^ (m - (j.val - i.val))) 0
                = (c ^ (m - (j.val - i.val))) ((c ^ (j.val - i.val)) 0) := by rw [hdiff]
            _ = (c ^ m) 0 := by
                  rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.sub_add_cancel hle]
            _ = y := hm
        exact Nat.find_min hex hlt_m hsmaller
      exact ⟨⟨m, hmlt⟩, hm⟩
    have hbij : Function.Bijective f := ⟨Finite.injective_iff_surjective.mpr hsurj, hsurj⟩
    let g : Equiv.Perm (Fin (n + 1)) := Equiv.ofBijective f hbij
    have hg0 : g 0 = 0 := by simp [g, f]
    have hpow_wrap : (c ^ (n + 1)) 0 = 0 := by
      obtain ⟨j, hj⟩ := hsurj ((c ^ (n + 1)) 0)
      by_cases hj0 : j = 0
      · rw [hj0] at hj; simpa [f] using hj.symm
      · have hjpos : 0 < j.val := Nat.pos_of_ne_zero (fun h => hj0 (Fin.ext h))
        have hsub : (c ^ (n + 1 - j.val)) 0 = 0 := by
          have h1 : (c ^ j.val) ((c ^ (n + 1 - j.val)) 0) = (c ^ j.val) 0 := by
            rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.add_sub_of_le (le_of_lt j.isLt)]
            exact hj.symm
          exact (c ^ j.val).injective h1
        have hlt : n + 1 - j.val < n + 1 := by omega
        have heq : f ⟨n + 1 - j.val, hlt⟩ = f 0 := by simpa [f] using hsub
        have : (⟨n + 1 - j.val, hlt⟩ : Fin (n + 1)) = 0 := hbij.1 heq
        have : n + 1 - j.val = 0 := congrArg Fin.val this
        omega
    refine ⟨g, hg0, ?_⟩
    apply Equiv.ext
    intro x
    obtain ⟨k, rfl⟩ := g.surjective x
    simp only [Equiv.Perm.mul_apply, Equiv.Perm.inv_def, Equiv.symm_apply_apply]
    change f (finRotate (n + 1) k) = c (f k)
    by_cases hlast : k = Fin.last n
    · subst hlast
      rw [finRotate_last]
      change (c ^ 0) 0 = c ((c ^ n) 0)
      rw [pow_zero, Equiv.Perm.one_apply, ← Equiv.Perm.mul_apply, ← pow_succ', hpow_wrap]
    · have hval : (finRotate (n + 1) k).val = k.val + 1 := finRotate_apply_of_ne_last hlast
      change (c ^ (finRotate (n + 1) k).val) 0 = c ((c ^ k.val) 0)
      rw [hval, pow_succ', Equiv.Perm.mul_apply]
  · rintro ⟨g, hg0, rfl⟩ x y
    have h0 : ∀ z : Fin (n + 1), ∃ k : ℕ, ((g * finRotate (n + 1) * g⁻¹) ^ k) 0 = z := by
      intro z
      refine ⟨(g⁻¹ z).val, ?_⟩
      rw [conj_pow, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply]
      have hginv0 : g⁻¹ 0 = 0 := g.injective (by simp [hg0])
      rw [hginv0, finRotate_pow_zero, Equiv.Perm.inv_def, Equiv.apply_symm_apply]
    obtain ⟨kx, hkx⟩ := h0 x
    obtain ⟨ky, hky⟩ := h0 y
    have hpow_c : (g * finRotate (n + 1) * g⁻¹) ^ (n + 1) = 1 := by
      rw [conj_pow, finRotate_pow_succ_id n, mul_one, mul_inv_cancel]
    let d := (n + 1) * kx - kx
    refine ⟨ky + d, ?_⟩
    have hsum : d + kx = (n + 1) * kx := Nat.sub_add_cancel (Nat.le_mul_of_pos_left kx (Nat.succ_pos n))
    rw [← hkx, ← Equiv.Perm.mul_apply, ← pow_add, add_assoc, hsum, pow_add, Equiv.Perm.mul_apply,
      pow_mul, hpow_c, one_pow, Equiv.Perm.one_apply, hky]

private lemma card_singleOrbit_fin (n : ℕ) :
    (univ.filter (fun c : Equiv.Perm (Fin (n + 1)) => SingleOrbit c)).card = n.factorial := by
  let S := univ.filter (fun g : Equiv.Perm (Fin (n + 1)) => g 0 = 0)
  let T := univ.filter (fun c : Equiv.Perm (Fin (n + 1)) => SingleOrbit c)
  have hbij : S.card = T.card := by
    refine Finset.card_bij (fun g _ => g * finRotate (n + 1) * g⁻¹) ?_ ?_ ?_
    · intro g hg
      rw [mem_filter] at hg ⊢
      exact ⟨mem_univ _, (singleOrbit_fin_iff n _).mpr ⟨g, hg.2, rfl⟩⟩
    · intro g₁ hg₁ g₂ hg₂ heq
      rw [mem_filter] at hg₁ hg₂
      apply Equiv.ext
      intro k
      have h1 : ((g₁ * finRotate (n + 1) * g₁⁻¹) ^ k.val) 0 = g₁ k := by
        rw [conj_pow, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply]
        have : g₁⁻¹ 0 = 0 := g₁.injective (by simp [hg₁.2])
        rw [this, finRotate_pow_zero]
      have h2 : ((g₂ * finRotate (n + 1) * g₂⁻¹) ^ k.val) 0 = g₂ k := by
        rw [conj_pow, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply]
        have : g₂⁻¹ 0 = 0 := g₂.injective (by simp [hg₂.2])
        rw [this, finRotate_pow_zero]
      rw [← h1, ← h2, heq]
    · intro c hc
      rw [mem_filter] at hc
      obtain ⟨g, hg0, rfl⟩ := (singleOrbit_fin_iff n c).mp hc.2
      exact ⟨g, mem_filter.mpr ⟨mem_univ _, hg0⟩, rfl⟩
  rw [← hbij]
  have hS : S.card = Fintype.card (Equiv.Perm (Fin n)) := by
    rw [← Finset.card_univ]
    refine Finset.card_bij (fun g _ => (Equiv.Perm.decomposeFin g).2) ?_ ?_ ?_
    · intro _ _; exact mem_univ _
    · intro g₁ hg₁ g₂ hg₂ heq
      rw [mem_filter] at hg₁ hg₂
      apply Equiv.Perm.decomposeFin.injective
      apply Prod.ext
      · simp [Equiv.Perm.decomposeFin, hg₁.2, hg₂.2]
      · exact heq
    · intro q _
      refine ⟨Equiv.Perm.decomposeFin.symm (0, q), ?_, by simp⟩
      rw [mem_filter]
      refine ⟨mem_univ _, ?_⟩
      simp
  rw [hS, Fintype.card_perm, Fintype.card_fin]

private lemma sign_singleOrbit_fin (n : ℕ) {c : Equiv.Perm (Fin (n + 1))} (hc : SingleOrbit c) :
    (Equiv.Perm.sign c : ℤ) = (-1 : ℤ) ^ n := by
  obtain ⟨g, _, rfl⟩ := (singleOrbit_fin_iff n c).mp hc
  rw [map_mul, map_mul, map_inv, Units.val_mul, Units.val_mul,
    mul_comm (Equiv.Perm.sign g : ℤ), mul_assoc, ← Units.val_mul, mul_inv_cancel,
    Units.val_one, mul_one, sign_finRotate]
  simp

private lemma permCongr_pow_apply {α β : Type*} (e : α ≃ β) (c : Equiv.Perm α) (x : α) (k : ℕ) :
    ((e.permCongr c) ^ k) (e x) = e ((c ^ k) x) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, ih, pow_succ', Equiv.Perm.mul_apply]
    simp [Equiv.permCongr_apply]

lemma singleOrbit_equiv_iff {α β : Type*} (e : α ≃ β) (c : Equiv.Perm α) :
    SingleOrbit (e.permCongr c) ↔ SingleOrbit c := by
  constructor
  · intro h x y
    obtain ⟨k, hk⟩ := h (e x) (e y)
    refine ⟨k, e.injective ?_⟩
    rw [← permCongr_pow_apply e c x k, hk]
  · intro h x y
    obtain ⟨k, hk⟩ := h (e.symm x) (e.symm y)
    refine ⟨k, ?_⟩
    have h1 := permCongr_pow_apply e c (e.symm x) k
    rw [e.apply_symm_apply, hk, e.apply_symm_apply] at h1
    exact h1

lemma sum_sign_singleOrbit {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α] :
    ∑ c ∈ univ.filter (fun c : Equiv.Perm α => SingleOrbit c), (Equiv.Perm.sign c : ℤ) =
      (-1 : ℤ) ^ (Fintype.card α - 1) * ((Fintype.card α - 1).factorial : ℤ) := by
  have hpos : 0 < Fintype.card α := Fintype.card_pos
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hpos)
  have e : α ≃ Fin (n + 1) := Fintype.equivFinOfCardEq hn
  have hsum :
      ∑ c ∈ univ.filter (fun c : Equiv.Perm α => SingleOrbit c), (Equiv.Perm.sign c : ℤ) =
      ∑ c ∈ univ.filter (fun c : Equiv.Perm (Fin (n + 1)) => SingleOrbit c), (Equiv.Perm.sign c : ℤ) := by
    refine Finset.sum_bij (fun c _ => e.permCongr c) ?_ ?_ ?_ ?_
    · intro c hc
      rw [mem_filter] at hc ⊢
      exact ⟨mem_univ _, (singleOrbit_equiv_iff e c).mpr hc.2⟩
    · intro c₁ _ c₂ _ h
      exact e.permCongr.injective h
    · intro c hc
      rw [mem_filter] at hc
      refine ⟨e.permCongr.symm c, mem_filter.mpr ⟨mem_univ _, ?_⟩, e.permCongr.apply_symm_apply c⟩
      rw [← singleOrbit_equiv_iff e, e.permCongr.apply_symm_apply]
      exact hc.2
    · intro c _
      rw [Equiv.Perm.sign_permCongr]
  rw [hsum]
  have hconst :
      ∑ c ∈ univ.filter (fun c : Equiv.Perm (Fin (n + 1)) => SingleOrbit c), (Equiv.Perm.sign c : ℤ) =
      ∑ _c ∈ univ.filter (fun c : Equiv.Perm (Fin (n + 1)) => SingleOrbit c), (-1 : ℤ) ^ n :=
    Finset.sum_congr rfl fun c hc => sign_singleOrbit_fin n (mem_filter.mp hc).2
  rw [hconst, Finset.sum_const, card_singleOrbit_fin n, nsmul_eq_mul, mul_comm, hn]
  simp

/-- The orbit equivalence relation of a permutation `p` on a finite type `α`. -/
def orbitSetoid {α : Type*} [Fintype α] (p : Equiv.Perm α) : Setoid α where
  r x y := ∃ k : ℕ, (p ^ k) x = y
  iseqv := by
    refine ⟨fun x => ⟨0, rfl⟩, ?_, ?_⟩
    · rintro x y ⟨k, rfl⟩
      have hfin : IsOfFinOrder p := isOfFinOrder_of_finite p
      have hord_pos : 0 < orderOf p := hfin.orderOf_pos
      let d := orderOf p
      have hpow : p ^ d = 1 := pow_orderOf_eq_one p
      refine ⟨d * k - k, ?_⟩
      rw [← Equiv.Perm.mul_apply, ← pow_add,
        Nat.sub_add_cancel (Nat.le_mul_of_pos_left k hord_pos),
        pow_mul, hpow, one_pow, Equiv.Perm.one_apply]
    · rintro x y z ⟨k₁, rfl⟩ ⟨k₂, rfl⟩
      exact ⟨k₂ + k₁, by rw [pow_add, Equiv.Perm.mul_apply]⟩

/-- The orbit partition of a permutation `p : Equiv.Perm α`. -/
def orbitPartition {α : Type*} [Fintype α] [DecidableEq α] (p : Equiv.Perm α) :
    Finpartition (univ : Finset α) :=
  Finpartition.ofSetoid (orbitSetoid p)

/-- Glue a family of permutations on the parts of `ρ` into a permutation of `α`. -/
def gluePerm {α : Type*} [Fintype α] [DecidableEq α] (ρ : Finpartition (univ : Finset α))
    (c : ∀ B : ρ.parts, Equiv.Perm B.1) : Equiv.Perm α where
  toFun x := (c ⟨ρ.part x, ρ.part_mem.mpr (mem_univ x)⟩ ⟨x, ρ.mem_part (mem_univ x)⟩).1
  invFun x := ((c ⟨ρ.part x, ρ.part_mem.mpr (mem_univ x)⟩).symm ⟨x, ρ.mem_part (mem_univ x)⟩).1
  left_inv x := by
    set B : ρ.parts := ⟨ρ.part x, ρ.part_mem.mpr (mem_univ x)⟩
    set y : B.1 := c B ⟨x, ρ.mem_part (mem_univ x)⟩
    have hpart : ρ.part y.1 = B.1 := ρ.part_eq_of_mem B.2 y.2
    have hB : (⟨ρ.part y.1, ρ.part_mem.mpr (mem_univ y.1)⟩ : ρ.parts) = B := Subtype.ext hpart
    dsimp only
    change ((c ⟨ρ.part y.1, ρ.part_mem.mpr (mem_univ y.1)⟩).symm ⟨y.1, ρ.mem_part (mem_univ y.1)⟩).1 = x
    have haux : ∀ (B' : ρ.parts) (hy' : y.1 ∈ B'.1), B' = B →
        ((c B').symm ⟨y.1, hy'⟩).1 = x := by
      rintro B' hy' rfl
      have : (⟨y.1, hy'⟩ : B.1) = y := Subtype.ext rfl
      rw [this]
      exact congrArg Subtype.val ((c B).symm_apply_apply ⟨x, ρ.mem_part (mem_univ x)⟩)
    exact haux _ _ hB
  right_inv x := by
    set B : ρ.parts := ⟨ρ.part x, ρ.part_mem.mpr (mem_univ x)⟩
    set y : B.1 := (c B).symm ⟨x, ρ.mem_part (mem_univ x)⟩
    have hpart : ρ.part y.1 = B.1 := ρ.part_eq_of_mem B.2 y.2
    have hB : (⟨ρ.part y.1, ρ.part_mem.mpr (mem_univ y.1)⟩ : ρ.parts) = B := Subtype.ext hpart
    dsimp only
    change (c ⟨ρ.part y.1, ρ.part_mem.mpr (mem_univ y.1)⟩ ⟨y.1, ρ.mem_part (mem_univ y.1)⟩).1 = x
    have haux : ∀ (B' : ρ.parts) (hy' : y.1 ∈ B'.1), B' = B →
        (c B' ⟨y.1, hy'⟩).1 = x := by
      rintro B' hy' rfl
      have : (⟨y.1, hy'⟩ : B.1) = y := Subtype.ext rfl
      rw [this]
      exact congrArg Subtype.val ((c B).apply_symm_apply ⟨x, ρ.mem_part (mem_univ x)⟩)
    exact haux _ _ hB

private lemma gluePerm_apply_mem {α : Type*} [Fintype α] [DecidableEq α]
    (ρ : Finpartition (univ : Finset α)) (c : ∀ B : ρ.parts, Equiv.Perm B.1)
    (B : ρ.parts) (x : B.1) :
    gluePerm ρ c x.1 = (c B x).1 := by
  have hpart : ρ.part x.1 = B.1 := ρ.part_eq_of_mem B.2 x.2
  have hB : (⟨ρ.part x.1, ρ.part_mem.mpr (mem_univ x.1)⟩ : ρ.parts) = B := Subtype.ext hpart
  have haux : ∀ (B' : ρ.parts) (hx' : x.1 ∈ B'.1), B' = B →
      (c B' ⟨x.1, hx'⟩).1 = (c B x).1 := by
    rintro B' hx' rfl
    rfl
  exact haux _ _ hB

private lemma gluePerm_pow_apply_mem {α : Type*} [Fintype α] [DecidableEq α]
    (ρ : Finpartition (univ : Finset α)) (c : ∀ B : ρ.parts, Equiv.Perm B.1)
    (B : ρ.parts) (x : B.1) (k : ℕ) :
    ((gluePerm ρ c) ^ k) x.1 = ((c B ^ k) x).1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, ih, gluePerm_apply_mem, pow_succ', Equiv.Perm.mul_apply]

private lemma orbitPartition_gluePerm {α : Type*} [Fintype α] [DecidableEq α]
    (ρ : Finpartition (univ : Finset α)) (c : ∀ B : ρ.parts, Equiv.Perm B.1)
    (hc : ∀ B : ρ.parts, SingleOrbit (c B)) :
    orbitPartition (gluePerm ρ c) = ρ := by
  ext B
  constructor
  · intro hB
    obtain ⟨x, hxB⟩ := (orbitPartition (gluePerm ρ c)).nonempty_of_mem_parts hB
    have hpart_eq : (orbitPartition (gluePerm ρ c)).part x = B :=
      (orbitPartition (gluePerm ρ c)).part_eq_of_mem hB hxB
    rw [← hpart_eq]
    have hEq : (orbitPartition (gluePerm ρ c)).part x = ρ.part x := by
      ext y
      rw [orbitPartition, Finpartition.mem_part_ofSetoid_iff_rel]
      change (∃ k : ℕ, ((gluePerm ρ c) ^ k) x = y) ↔ y ∈ ρ.part x
      set Bx : ρ.parts := ⟨ρ.part x, ρ.part_mem.mpr (mem_univ x)⟩
      constructor
      · rintro ⟨k, rfl⟩
        rw [gluePerm_pow_apply_mem ρ c Bx ⟨x, ρ.mem_part (mem_univ x)⟩ k]
        exact ((c Bx ^ k) ⟨x, ρ.mem_part (mem_univ x)⟩).2
      · intro hy
        obtain ⟨k, hk⟩ := hc Bx ⟨x, ρ.mem_part (mem_univ x)⟩ ⟨y, hy⟩
        refine ⟨k, ?_⟩
        rw [gluePerm_pow_apply_mem ρ c Bx ⟨x, ρ.mem_part (mem_univ x)⟩ k, hk]
    rw [hEq]
    exact ρ.part_mem.mpr (mem_univ x)
  · intro hB
    obtain ⟨x, hxB⟩ := ρ.nonempty_of_mem_parts hB
    have hEq : (orbitPartition (gluePerm ρ c)).part x = B := by
      ext y
      rw [orbitPartition, Finpartition.mem_part_ofSetoid_iff_rel]
      change (∃ k : ℕ, ((gluePerm ρ c) ^ k) x = y) ↔ y ∈ B
      constructor
      · rintro ⟨k, rfl⟩
        rw [gluePerm_pow_apply_mem ρ c ⟨B, hB⟩ ⟨x, hxB⟩ k]
        exact ((c ⟨B, hB⟩ ^ k) ⟨x, hxB⟩).2
      · intro hy
        obtain ⟨k, hk⟩ := hc ⟨B, hB⟩ ⟨x, hxB⟩ ⟨y, hy⟩
        refine ⟨k, ?_⟩
        rw [gluePerm_pow_apply_mem ρ c ⟨B, hB⟩ ⟨x, hxB⟩ k, hk]
    rw [← hEq]
    exact (orbitPartition (gluePerm ρ c)).part_mem.mpr (mem_univ x)

private lemma sign_gluePerm {α : Type*} [Fintype α] [DecidableEq α]
    (ρ : Finpartition (univ : Finset α)) (c : ∀ B : ρ.parts, Equiv.Perm B.1) :
    (Equiv.Perm.sign (gluePerm ρ c) : ℤ) = ∏ B : ρ.parts, (Equiv.Perm.sign (c B) : ℤ) := by
  let partialGlue (S : Finset ρ.parts) : Equiv.Perm α :=
    gluePerm ρ (fun B => if B ∈ S then c B else 1)
  have hpartial : ∀ S : Finset ρ.parts,
      (Equiv.Perm.sign (partialGlue S) : ℤ) = ∏ B ∈ S, (Equiv.Perm.sign (c B) : ℤ) := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      have h1 : partialGlue ∅ = 1 := by
        ext x
        simp [partialGlue, gluePerm]
      simp [h1]
    | insert B S hBS ih =>
      have hmul : partialGlue (insert B S) = Equiv.Perm.ofSubtype (c B) * partialGlue S := by
        ext x
        by_cases hxB : x ∈ B.1
        · have hSfix : partialGlue S x = x := by
            have := gluePerm_apply_mem ρ (fun B' => if B' ∈ S then c B' else 1) B ⟨x, hxB⟩
            simpa [partialGlue, hBS] using this
          rw [Equiv.Perm.mul_apply, hSfix, Equiv.Perm.ofSubtype_apply_of_mem (c B) hxB]
          have := gluePerm_apply_mem ρ (fun B' => if B' ∈ insert B S then c B' else 1) B ⟨x, hxB⟩
          simpa [partialGlue] using this
        · set Bx : ρ.parts := ⟨ρ.part x, ρ.part_mem.mpr (mem_univ x)⟩
          have hne : Bx ≠ B := fun h => hxB (by rw [← congrArg Subtype.val h]; exact ρ.mem_part (mem_univ x))
          have hmem_part : partialGlue S x ∈ Bx.1 := by
            have := gluePerm_apply_mem ρ (fun B' => if B' ∈ S then c B' else 1) Bx ⟨x, ρ.mem_part (mem_univ x)⟩
            change partialGlue S x = _ at this
            rw [this]
            exact ((if Bx ∈ S then c Bx else 1) ⟨x, ρ.mem_part (mem_univ x)⟩).2
          have hnotB : partialGlue S x ∉ B.1 := fun h =>
            hne (Subtype.ext (ρ.eq_of_mem_parts Bx.2 B.2 hmem_part h))
          rw [Equiv.Perm.mul_apply, Equiv.Perm.ofSubtype_apply_of_not_mem (c B) hnotB]
          have h1 := gluePerm_apply_mem ρ (fun B' => if B' ∈ insert B S then c B' else 1) Bx ⟨x, ρ.mem_part (mem_univ x)⟩
          have h2 := gluePerm_apply_mem ρ (fun B' => if B' ∈ S then c B' else 1) Bx ⟨x, ρ.mem_part (mem_univ x)⟩
          change partialGlue (insert B S) x = _ at h1
          change partialGlue S x = _ at h2
          rw [h1, h2]
          simp [hne]
      rw [hmul, map_mul, Units.val_mul, Equiv.Perm.sign_ofSubtype, ih, Finset.prod_insert hBS]
  have huniv : partialGlue univ = gluePerm ρ c := by
    ext x
    simp [partialGlue, gluePerm]
  rw [← huniv, hpartial univ]

/-- Summing the Möbius weights over all partitions of a finite type `α` equals the sum of signs
of all permutations of `α`, which is `1` if `|α| ≤ 1` and `0` otherwise. -/
lemma sum_finpartition_mobius_weight {α : Type*} [Fintype α] [DecidableEq α] :
    ∑ ρ : Finpartition (univ : Finset α),
      ∏ B ∈ ρ.parts, (-1 : ℤ) ^ (B.card - 1) * ((B.card - 1).factorial : ℤ) =
    if Fintype.card α ≤ 1 then 1 else 0 := by
  rw [← sum_sign_perm (α := α)]
  rw [← Finset.sum_fiberwise_of_maps_to (g := orbitPartition) (t := univ) (fun _ _ => mem_univ _)]
  refine Finset.sum_congr rfl fun ρ _ => ?_
  have hprod :
      ∏ B ∈ ρ.parts, (-1 : ℤ) ^ (B.card - 1) * ((B.card - 1).factorial : ℤ) =
      ∏ B : ρ.parts, ∑ c ∈ univ.filter (fun c : Equiv.Perm B.1 => SingleOrbit c),
        (Equiv.Perm.sign c : ℤ) := by
    rw [← Finset.prod_attach]
    refine Finset.prod_congr rfl fun B _ => ?_
    have : Nonempty B.1 := (ρ.nonempty_of_mem_parts B.2).to_subtype
    rw [sum_sign_singleOrbit (α := B.1), Fintype.card_coe]
  rw [hprod, Finset.prod_univ_sum]
  refine Finset.sum_bij (fun c _ => gluePerm ρ c) ?_ ?_ ?_ ?_
  · intro c hc
    rw [mem_filter]
    refine ⟨mem_univ _, orbitPartition_gluePerm ρ c fun B => ?_⟩
    exact (mem_filter.mp (Fintype.mem_piFinset.mp hc B)).2
  · intro c₁ _ c₂ _ heq
    funext B
    apply Equiv.ext
    intro x
    apply Subtype.ext
    rw [← gluePerm_apply_mem ρ c₁ B x, ← gluePerm_apply_mem ρ c₂ B x, heq]
  · intro p hp
    rw [mem_filter] at hp
    have hmem_orbit : ∀ (B : ρ.parts) (x : B.1), p x.1 ∈ B.1 := by
      intro B x
      have hB : B.1 ∈ (orbitPartition p).parts := hp.2 ▸ B.2
      have hpart : (orbitPartition p).part x.1 = B.1 :=
        (orbitPartition p).part_eq_of_mem hB x.2
      have hrel : p x.1 ∈ (orbitPartition p).part x.1 := by
        rw [orbitPartition, Finpartition.mem_part_ofSetoid_iff_rel]
        exact ⟨1, by simp⟩
      rw [hpart] at hrel
      exact hrel
    have hmem_orbit_symm : ∀ (B : ρ.parts) (x : B.1), p.symm x.1 ∈ B.1 := by
      intro B x
      have hB : B.1 ∈ (orbitPartition p).parts := hp.2 ▸ B.2
      have hpart : (orbitPartition p).part x.1 = B.1 :=
        (orbitPartition p).part_eq_of_mem hB x.2
      have hrel : p.symm x.1 ∈ (orbitPartition p).part x.1 := by
        rw [orbitPartition, Finpartition.mem_part_ofSetoid_iff_rel]
        exact (orbitSetoid p).symm ⟨1, by simp⟩
      rw [hpart] at hrel
      exact hrel
    let c : ∀ B : ρ.parts, Equiv.Perm B.1 := fun B =>
      { toFun := fun x => ⟨p x.1, hmem_orbit B x⟩
        invFun := fun x => ⟨p.symm x.1, hmem_orbit_symm B x⟩
        left_inv := fun x => Subtype.ext (p.symm_apply_apply x.1)
        right_inv := fun x => Subtype.ext (p.apply_symm_apply x.1) }
    have hc_single : ∀ B : ρ.parts, SingleOrbit (c B) := by
      intro B x y
      have hB : B.1 ∈ (orbitPartition p).parts := hp.2 ▸ B.2
      have hpart : (orbitPartition p).part x.1 = B.1 :=
        (orbitPartition p).part_eq_of_mem hB x.2
      have hy : y.1 ∈ (orbitPartition p).part x.1 := hpart.symm ▸ y.2
      rw [orbitPartition, Finpartition.mem_part_ofSetoid_iff_rel] at hy
      obtain ⟨k, hk⟩ := hy
      refine ⟨k, Subtype.ext ?_⟩
      have hpow : ∀ m : ℕ, ((c B ^ m) x).1 = (p ^ m) x.1 := by
        intro m
        induction m with
        | zero => simp
        | succ m ih =>
          rw [pow_succ', Equiv.Perm.mul_apply, pow_succ', Equiv.Perm.mul_apply]
          exact congrArg p ih
      rw [hpow k, hk]
    refine ⟨c, Fintype.mem_piFinset.mpr fun B => mem_filter.mpr ⟨mem_univ _, hc_single B⟩, ?_⟩
    apply Equiv.ext
    intro x
    set Bx : ρ.parts := ⟨ρ.part x, ρ.part_mem.mpr (mem_univ x)⟩
    have := gluePerm_apply_mem ρ c Bx ⟨x, ρ.mem_part (mem_univ x)⟩
    simpa [c] using this
  · intro c _
    rw [sign_gluePerm]

/-- Coarsen a family of partitions on `subBlocks π C` (for each `C ∈ τ.parts`) into a partition
`σ` of `Fin n₀` satisfying `π ≤ σ ≤ τ`. -/
private def liftInterval {n₀ : ℕ} {π τ : SlotPartition n₀} (h : π ≤ τ)
    (ρ : ∀ C : τ.parts, Finpartition (univ : Finset (subBlocks π C.1))) :
    SlotPartition n₀ :=
  Finpartition.ofExistsUnique
    (Finset.univ.biUnion fun C : τ.parts =>
      (ρ C).parts.image fun D => D.biUnion fun A => A.1)
    (fun _ _ => subset_univ _)
    (by
      intro x _
      set A : Finset (Fin n₀) := π.part x
      have hA : A ∈ π.parts := π.part_mem.mpr (mem_univ x)
      obtain ⟨C, hC, hAC⟩ := h hA
      have hAsub : A ∈ subBlocks π C := mem_filter.mpr ⟨hA, hAC⟩
      set D := (ρ ⟨C, hC⟩).part ⟨A, hAsub⟩
      have hD : D ∈ (ρ ⟨C, hC⟩).parts := (ρ ⟨C, hC⟩).part_mem.mpr (mem_univ _)
      have hAD : ⟨A, hAsub⟩ ∈ D := (ρ ⟨C, hC⟩).mem_part (mem_univ _)
      refine ⟨D.biUnion fun E => E.1, ⟨?_, ?_⟩, ?_⟩
      · exact mem_biUnion.mpr ⟨⟨C, hC⟩, mem_univ _, mem_image.mpr ⟨D, hD, rfl⟩⟩
      · exact mem_biUnion.mpr ⟨⟨A, hAsub⟩, hAD, π.mem_part (mem_univ x)⟩
      · rintro B ⟨hBmem, hxB⟩
        obtain ⟨C', _, hBim⟩ := mem_biUnion.mp hBmem
        obtain ⟨D', hD', rfl⟩ := mem_image.mp hBim
        obtain ⟨A', hA'D', hxA'⟩ := mem_biUnion.mp hxB
        have hA'mem : A'.1 ∈ subBlocks π C'.1 := A'.2
        have hA'eq : A'.1 = A := π.eq_of_mem_parts (mem_filter.mp hA'mem).1 hA hxA' (π.mem_part (mem_univ x))
        have hC'eq : C'.1 = C := τ.eq_of_mem_parts C'.2 hC
          ((mem_filter.mp hA'mem).2 hxA') (hAC (π.mem_part (mem_univ x)))
        have hC'sub : C' = ⟨C, hC⟩ := Subtype.ext hC'eq
        subst hC'sub
        have hA'sub : A' = ⟨A, hAsub⟩ := Subtype.ext hA'eq
        subst hA'sub
        have hD'eq : D' = D := (ρ ⟨C, hC⟩).eq_of_mem_parts hD' hD hA'D' hAD
        rw [hD'eq])
    (by
      intro hempty
      obtain ⟨C, _, hBim⟩ := mem_biUnion.mp hempty
      obtain ⟨D, hD, hDeq⟩ := mem_image.mp hBim
      obtain ⟨A, hAD⟩ := (ρ C).nonempty_of_mem_parts hD
      obtain ⟨x, hxA⟩ := π.nonempty_of_mem_parts (mem_filter.mp A.2).1
      have : x ∈ D.biUnion fun E => E.1 := mem_biUnion.mpr ⟨A, hAD, hxA⟩
      rw [hDeq] at this
      exact notMem_empty x this)

private lemma liftInterval_mem_interval {n₀ : ℕ} {π τ : SlotPartition n₀} (h : π ≤ τ)
    (ρ : ∀ C : τ.parts, Finpartition (univ : Finset (subBlocks π C.1))) :
    π ≤ liftInterval h ρ ∧ liftInterval h ρ ≤ τ := by
  constructor
  · intro A hA
    obtain ⟨C, hC, hAC⟩ := h hA
    have hAsub : A ∈ subBlocks π C := mem_filter.mpr ⟨hA, hAC⟩
    set D := (ρ ⟨C, hC⟩).part ⟨A, hAsub⟩
    refine ⟨D.biUnion fun E => E.1, ?_, ?_⟩
    · exact mem_biUnion.mpr ⟨⟨C, hC⟩, mem_univ _,
        mem_image.mpr ⟨D, (ρ ⟨C, hC⟩).part_mem.mpr (mem_univ _), rfl⟩⟩
    · intro x hxA
      exact mem_biUnion.mpr ⟨⟨A, hAsub⟩, (ρ ⟨C, hC⟩).mem_part (mem_univ _), hxA⟩
  · intro B hB
    obtain ⟨C, _, hBim⟩ := mem_biUnion.mp hB
    obtain ⟨D, _, rfl⟩ := mem_image.mp hBim
    refine ⟨C.1, C.2, ?_⟩
    intro x hx
    obtain ⟨A, _, hxA⟩ := mem_biUnion.mp hx
    exact (mem_filter.mp A.2).2 hxA

private lemma subBlocks_liftInterval_block {n₀ : ℕ} {π τ : SlotPartition n₀}
    (C : τ.parts) {D : Finset (subBlocks π C.1)} :
    subBlocks π (D.biUnion fun E => E.1) = D.image Subtype.val := by
  ext A
  rw [subBlocks, mem_filter, mem_image]
  constructor
  · rintro ⟨hA, hsub⟩
    obtain ⟨x, hxA⟩ := π.nonempty_of_mem_parts hA
    obtain ⟨E, hED, hxE⟩ := mem_biUnion.mp (hsub hxA)
    have hEq : E.1 = A := π.eq_of_mem_parts (mem_filter.mp E.2).1 hA hxE hxA
    exact ⟨E, hED, hEq⟩
  · rintro ⟨E, hED, rfl⟩
    refine ⟨(mem_filter.mp E.2).1, ?_⟩
    intro x hxE
    exact mem_biUnion.mpr ⟨E, hED, hxE⟩

private lemma mobius_liftInterval {n₀ : ℕ} {π τ : SlotPartition n₀} (h : π ≤ τ)
    (ρ : ∀ C : τ.parts, Finpartition (univ : Finset (subBlocks π C.1))) :
    mobius π (liftInterval h ρ) =
      ∏ C : τ.parts, ∏ D ∈ (ρ C).parts,
        (-1 : ℤ) ^ (D.card - 1) * ((D.card - 1).factorial : ℤ) := by
  have hle := (liftInterval_mem_interval h ρ).1
  unfold mobius
  simp only [hle, ↓reduceIte]
  change ∏ B ∈ Finset.univ.biUnion (fun C : τ.parts =>
      (ρ C).parts.image fun D => D.biUnion fun E => E.1), _ = _
  rw [Finset.prod_biUnion]
  · refine Finset.prod_congr rfl fun C _ => ?_
    rw [Finset.prod_image]
    · refine Finset.prod_congr rfl fun D _ => ?_
      rw [subBlocks_liftInterval_block C, Finset.card_image_of_injective _ Subtype.val_injective]
    · intro D₁ _ D₂ _ heq
      dsimp only at heq
      have h1 := subBlocks_liftInterval_block (π := π) (τ := τ) C (D := D₁)
      have h2 := subBlocks_liftInterval_block (π := π) (τ := τ) C (D := D₂)
      rw [heq] at h1
      have him : D₁.image Subtype.val = D₂.image Subtype.val := h1.symm.trans h2
      ext E
      constructor <;> intro hE
      · have : E.1 ∈ D₂.image Subtype.val := him ▸ mem_image_of_mem Subtype.val hE
        obtain ⟨E', hE', hEq⟩ := mem_image.mp this
        exact Subtype.ext hEq ▸ hE'
      · have : E.1 ∈ D₁.image Subtype.val := him.symm ▸ mem_image_of_mem Subtype.val hE
        obtain ⟨E', hE', hEq⟩ := mem_image.mp this
        exact Subtype.ext hEq ▸ hE'
  · intro C₁ _ C₂ _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro B hB₁ hB₂
    obtain ⟨D₁, hD₁, rfl⟩ := mem_image.mp hB₁
    obtain ⟨D₂, hD₂, hDeq⟩ := mem_image.mp hB₂
    obtain ⟨E₁, hE₁⟩ := (ρ C₁).nonempty_of_mem_parts hD₁
    obtain ⟨x, hxE₁⟩ := π.nonempty_of_mem_parts (mem_filter.mp E₁.2).1
    have hx1 : x ∈ C₁.1 := (mem_filter.mp E₁.2).2 hxE₁
    have hxB : x ∈ D₂.biUnion fun E => E.1 := hDeq ▸ mem_biUnion.mpr ⟨E₁, hE₁, hxE₁⟩
    obtain ⟨E₂, _, hxE₂⟩ := mem_biUnion.mp hxB
    have hx2 : x ∈ C₂.1 := (mem_filter.mp E₂.2).2 hxE₂
    exact hne (Subtype.ext (τ.eq_of_mem_parts C₁.2 C₂.2 hx1 hx2))

/-- Fundamental Möbius inversion sum on an interval `[π, τ]` of the partition lattice:
`∑_{π ≤ σ ≤ τ} μ(π, σ) = [π = τ]`. -/
theorem sum_mobius_interval {n₀ : ℕ} {π τ : SlotPartition n₀} (h : π ≤ τ) :
    ∑ σ ∈ univ.filter (fun σ : SlotPartition n₀ => π ≤ σ ∧ σ ≤ τ), mobius π σ =
      if π = τ then 1 else 0 := by
  have hprod :
      ∏ C : τ.parts, (if (subBlocks π C.1).card ≤ 1 then (1 : ℤ) else 0) =
        if π = τ then 1 else 0 := by
    by_cases hEq : π = τ
    · subst hEq
      simp only [↓reduceIte]
      refine Finset.prod_eq_one fun C _ => ?_
      have hsub : subBlocks π C.1 = {C.1} := by
        ext A
        simp only [subBlocks, mem_filter, mem_singleton]
        constructor
        · rintro ⟨hA, hAC⟩
          obtain ⟨x, hxA⟩ := π.nonempty_of_mem_parts hA
          exact π.eq_of_mem_parts hA C.2 hxA (hAC hxA)
        · rintro rfl
          exact ⟨C.2, Subset.rfl⟩
      simp [hsub]
    · simp only [hEq, ↓reduceIte]
      have hex : ∃ C : τ.parts, ¬ (subBlocks π C.1).card ≤ 1 := by
        by_contra hall
        push Not at hall
        exact hEq (eq_of_le_of_card_subBlocks_le_one h fun C hC => hall ⟨C, hC⟩)
      obtain ⟨C, hC⟩ := hex
      exact Finset.prod_eq_zero (mem_univ C) (by simp [hC])
  rw [← hprod]
  have hrew :
      ∏ C : τ.parts, (if (subBlocks π C.1).card ≤ 1 then (1 : ℤ) else 0) =
      ∏ C : τ.parts, ∑ ρ : Finpartition (univ : Finset (subBlocks π C.1)),
        ∏ D ∈ ρ.parts, (-1 : ℤ) ^ (D.card - 1) * ((D.card - 1).factorial : ℤ) := by
    refine Finset.prod_congr rfl fun C _ => ?_
    rw [sum_finpartition_mobius_weight, Fintype.card_coe]
  rw [hrew, Fintype.prod_sum]
  symm
  refine Finset.sum_bij (fun ρ _ => liftInterval h ρ) ?_ ?_ ?_ ?_
  · intro ρ _
    rw [mem_filter]
    exact ⟨mem_univ _, liftInterval_mem_interval h ρ⟩
  · intro ρ₁ _ ρ₂ _ heq
    funext C
    ext D
    have hmem_iff : ∀ (ρ : ∀ C' : τ.parts, Finpartition (univ : Finset (subBlocks π C'.1))),
        D ∈ (ρ C).parts ↔ D.biUnion (fun E => E.1) ∈ (liftInterval h ρ).parts := by
      intro ρ
      constructor
      · intro hD
        exact mem_biUnion.mpr ⟨C, mem_univ _, mem_image.mpr ⟨D, hD, rfl⟩⟩
      · intro hB
        obtain ⟨C', _, hBim⟩ := mem_biUnion.mp hB
        obtain ⟨D', hD', hDeq⟩ := mem_image.mp hBim
        obtain ⟨E', hE'⟩ := (ρ C').nonempty_of_mem_parts hD'
        obtain ⟨x, hxE'⟩ := π.nonempty_of_mem_parts (mem_filter.mp E'.2).1
        have hxB : x ∈ D.biUnion fun E => E.1 := hDeq ▸ mem_biUnion.mpr ⟨E', hE', hxE'⟩
        obtain ⟨E, _, hxE⟩ := mem_biUnion.mp hxB
        have hCeq : C' = C := Subtype.ext (τ.eq_of_mem_parts C'.2 C.2
          ((mem_filter.mp E'.2).2 hxE') ((mem_filter.mp E.2).2 hxE))
        subst hCeq
        have h1 := subBlocks_liftInterval_block (π := π) (τ := τ) C' (D := D')
        have h2 := subBlocks_liftInterval_block (π := π) (τ := τ) C' (D := D)
        rw [hDeq] at h1
        have him : D'.image Subtype.val = D.image Subtype.val := h1.symm.trans h2
        have hD'eq : D' = D := by
          ext E₀
          constructor <;> intro hE₀
          · have : E₀.1 ∈ D.image Subtype.val := him ▸ mem_image_of_mem Subtype.val hE₀
            obtain ⟨E₁, hE₁, hEq⟩ := mem_image.mp this
            exact Subtype.ext hEq ▸ hE₁
          · have : E₀.1 ∈ D'.image Subtype.val := him.symm ▸ mem_image_of_mem Subtype.val hE₀
            obtain ⟨E₁, hE₁, hEq⟩ := mem_image.mp this
            exact Subtype.ext hEq ▸ hE₁
        rwa [← hD'eq]
    rw [hmem_iff ρ₁, hmem_iff ρ₂, heq]
  · intro σ hσ
    rw [mem_filter] at hσ
    obtain ⟨hπσ, hστ⟩ := hσ.2
    let ρ : ∀ C : τ.parts, Finpartition (univ : Finset (subBlocks π C.1)) := fun C =>
      Finpartition.ofExistsUnique
        ((subBlocks σ C.1).image fun B =>
          univ.filter fun A : subBlocks π C.1 => A.1 ⊆ B)
        (fun _ _ => subset_univ _)
        (by
          intro A _
          obtain ⟨B, hB, hAB⟩ := hπσ (mem_filter.mp A.2).1
          obtain ⟨x, hxA⟩ := π.nonempty_of_mem_parts (mem_filter.mp A.2).1
          have hBC : B ⊆ C.1 := by
            obtain ⟨C', hC', hBC'⟩ := hστ hB
            have hEq : C' = C.1 := τ.eq_of_mem_parts hC' C.2 (hBC' (hAB hxA)) ((mem_filter.mp A.2).2 hxA)
            exact hEq ▸ hBC'
          refine ⟨univ.filter fun E : subBlocks π C.1 => E.1 ⊆ B,
            ⟨mem_image.mpr ⟨B, mem_filter.mpr ⟨hB, hBC⟩, rfl⟩, mem_filter.mpr ⟨mem_univ _, hAB⟩⟩, ?_⟩
          rintro D ⟨hDim, hAD⟩
          obtain ⟨B', hB', rfl⟩ := mem_image.mp hDim
          have hAB' : A.1 ⊆ B' := (mem_filter.mp hAD).2
          have hBeq : B' = B := σ.eq_of_mem_parts (mem_filter.mp hB').1 hB (hAB' hxA) (hAB hxA)
          rw [hBeq])
        (by
          intro hempty
          obtain ⟨B, hB, hBeq⟩ := mem_image.mp hempty
          obtain ⟨A, hA⟩ := subBlocks_nonempty hπσ (mem_filter.mp hB).1
          have hAsubC : A ∈ subBlocks π C.1 :=
            mem_filter.mpr ⟨(mem_filter.mp hA).1, (mem_filter.mp hA).2.trans (mem_filter.mp hB).2⟩
          have : (⟨A, hAsubC⟩ : subBlocks π C.1) ∈ univ.filter fun E : subBlocks π C.1 => E.1 ⊆ B :=
            mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hA).2⟩
          rw [hBeq] at this
          exact notMem_empty _ this)
    refine ⟨ρ, mem_univ _, ?_⟩
    ext B
    constructor
    · intro hB
      obtain ⟨C, _, hBim⟩ := mem_biUnion.mp hB
      obtain ⟨D, hD, rfl⟩ := mem_image.mp hBim
      obtain ⟨B', hB', rfl⟩ := mem_image.mp hD
      have hEq : (univ.filter fun E : subBlocks π C.1 => E.1 ⊆ B').biUnion (fun E => E.1) = B' := by
        have hB'eq := biUnion_subBlocks hπσ (mem_filter.mp hB').1
        ext x
        constructor
        · intro hx
          obtain ⟨E, hE, hxE⟩ := mem_biUnion.mp hx
          exact (mem_filter.mp hE).2 hxE
        · intro hx
          rw [← hB'eq] at hx
          obtain ⟨A, hA, hxA⟩ := mem_biUnion.mp hx
          have hA' := mem_filter.mp hA
          have hAC : A ∈ subBlocks π C.1 := mem_filter.mpr ⟨hA'.1, hA'.2.trans (mem_filter.mp hB').2⟩
          exact mem_biUnion.mpr ⟨⟨A, hAC⟩, mem_filter.mpr ⟨mem_univ _, hA'.2⟩, hxA⟩
      rw [hEq]
      exact (mem_filter.mp hB').1
    · intro hB
      obtain ⟨C, hC, hBC⟩ := hστ hB
      refine mem_biUnion.mpr ⟨⟨C, hC⟩, mem_univ _, mem_image.mpr ?_⟩
      refine ⟨univ.filter fun E : subBlocks π C => E.1 ⊆ B,
        mem_image.mpr ⟨B, mem_filter.mpr ⟨hB, hBC⟩, rfl⟩, ?_⟩
      have hBeq := biUnion_subBlocks hπσ hB
      ext x
      constructor
      · intro hx
        obtain ⟨E, hE, hxE⟩ := mem_biUnion.mp hx
        exact (mem_filter.mp hE).2 hxE
      · intro hx
        rw [← hBeq] at hx
        obtain ⟨A, hA, hxA⟩ := mem_biUnion.mp hx
        have hA' := mem_filter.mp hA
        have hAC : A ∈ subBlocks π C := mem_filter.mpr ⟨hA'.1, hA'.2.trans hBC⟩
        exact mem_biUnion.mpr ⟨⟨A, hAC⟩, mem_filter.mpr ⟨mem_univ _, hA'.2⟩, hxA⟩
  · intro ρ _
    rw [mobius_liftInterval h ρ]

/-- Exact Möbius inversion identity (over `ℤ`) for the kernel partition of `g : Fin n₀ → β`:
`∑_{σ ≥ π} μ(π, σ) * [g constant on each block of σ] = [kerPartition g = π]`. -/
theorem mobius_inversion_kerPartition_int {n₀ : ℕ} {β : Type*}
    (π : SlotPartition n₀) (g : Fin n₀ → β) :
    ∑ σ ∈ univ.filter (fun σ : SlotPartition n₀ => π ≤ σ),
      mobius π σ * (if isConstOn g σ then (1 : ℤ) else 0) =
    if kerPartition g = π then (1 : ℤ) else 0 := by
  have hrew :
      ∑ σ ∈ univ.filter (fun σ : SlotPartition n₀ => π ≤ σ),
        mobius π σ * (if isConstOn g σ then (1 : ℤ) else 0) =
      ∑ σ ∈ univ.filter (fun σ : SlotPartition n₀ => π ≤ σ ∧ σ ≤ kerPartition g),
        mobius π σ := by
    have h1 :
        ∑ σ ∈ univ.filter (fun σ : SlotPartition n₀ => π ≤ σ),
          mobius π σ * (if isConstOn g σ then (1 : ℤ) else 0) =
        ∑ σ ∈ univ.filter (fun σ : SlotPartition n₀ => π ≤ σ),
          if isConstOn g σ then mobius π σ else 0 := by
      refine Finset.sum_congr rfl fun σ _ => ?_
      split_ifs <;> simp
    rw [h1, ← Finset.sum_filter]
    congr 1
    ext σ
    simp [isConstOn_iff_le_kerPartition]
  rw [hrew]
  by_cases hle : π ≤ kerPartition g
  · rw [sum_mobius_interval hle]
    by_cases hEq : π = kerPartition g
    · simp [hEq]
    · have hne : kerPartition g ≠ π := Ne.symm hEq
      simp [hEq, hne]
  · have hempty : univ.filter (fun σ : SlotPartition n₀ => π ≤ σ ∧ σ ≤ kerPartition g) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro σ _ h
      exact hle (h.1.trans h.2)
    have hne : kerPartition g ≠ π := fun hEq => hle (hEq ▸ le_rfl)
    rw [hempty, Finset.sum_empty]
    simp [hne]

/-- Exact Möbius inversion identity (over `ℝ`) for the kernel partition of `g : Fin n₀ → β`:
`∑_{σ ≥ π} μ(π, σ) * [g constant on each block of σ] = [kerPartition g = π]`. -/
theorem mobius_inversion_kerPartition {n₀ : ℕ} {β : Type*}
    (π : SlotPartition n₀) (g : Fin n₀ → β) :
    ∑ σ ∈ univ.filter (fun σ : SlotPartition n₀ => π ≤ σ),
      (mobius π σ : ℝ) * (if isConstOn g σ then (1 : ℝ) else 0) =
    if kerPartition g = π then (1 : ℝ) else 0 := by
  have h := congrArg (Int.cast (R := ℝ)) (mobius_inversion_kerPartition_int π g)
  push_cast at h
  exact h

/-! ### Section 3: Rank-truncated Möbius coefficient bound and low-rank partition count -/

private lemma factorial_mul_factorial_le_factorial_add (a b : ℕ) :
    a.factorial * b.factorial ≤ (a + b).factorial := by
  have h := Nat.factorial_mul_factorial_dvd_factorial_add a b
  exact Nat.le_of_dvd (Nat.factorial_pos (a + b)) h

private lemma prod_factorial_le_factorial_sum {ι : Type*} (s : Finset ι) (f : ι → ℕ) :
    ∏ i ∈ s, (f i).factorial ≤ (∑ i ∈ s, f i).factorial := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    calc
      (f a).factorial * ∏ i ∈ s, (f i).factorial
          ≤ (f a).factorial * (∑ i ∈ s, f i).factorial :=
            Nat.mul_le_mul_left _ ih
      _ ≤ (f a + ∑ i ∈ s, f i).factorial :=
            factorial_mul_factorial_le_factorial_add _ _

/-- Rank-truncated Möbius coefficient bound (over `ℤ`):
if `rank σ ≤ K`, then `|μ(π, σ)| ≤ K!`. -/
theorem abs_mobius_le_factorial_int {n₀ K : ℕ} {π σ : SlotPartition n₀}
    (hK : rank σ ≤ K) :
    |mobius π σ| ≤ (K.factorial : ℤ) := by
  unfold mobius
  split_ifs with hle
  · rw [Finset.abs_prod]
    have hterm : ∀ B ∈ σ.parts,
        |(-1 : ℤ) ^ ((subBlocks π B).card - 1) * (((subBlocks π B).card - 1).factorial : ℤ)| =
        (((subBlocks π B).card - 1).factorial : ℤ) := by
      intro B _
      rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, Nat.abs_cast]
    rw [Finset.prod_congr rfl hterm]
    norm_cast
    calc
      ∏ B ∈ σ.parts, ((subBlocks π B).card - 1).factorial
          ≤ (∑ B ∈ σ.parts, ((subBlocks π B).card - 1)).factorial :=
            prod_factorial_le_factorial_sum _ _
      _ = (rank σ - rank π).factorial := by rw [sum_card_subBlocks_sub_one hle]
      _ ≤ K.factorial := Nat.factorial_le ((Nat.sub_le _ _).trans hK)
  · simp

/-- Rank-truncated Möbius coefficient bound (over `ℝ`):
if `rank σ ≤ K`, then `|(μ(π, σ) : ℝ)| ≤ (K! : ℝ)`. -/
theorem abs_mobius_le_factorial {n₀ K : ℕ} {π σ : SlotPartition n₀}
    (hK : rank σ ≤ K) :
    |(mobius π σ : ℝ)| ≤ (K.factorial : ℝ) := by
  have h := abs_mobius_le_factorial_int (π := π) hK
  exact_mod_cast h

/-- Merge the blocks of `π` containing `i` and `j` into a single block. -/
def mergePair {n₀ : ℕ} (π : SlotPartition n₀) (i j : Fin n₀) : SlotPartition n₀ :=
  let A := π.part i
  let B := π.part j
  if hAB : A = B then π
  else
    Finpartition.ofExistsUnique
      (insert (A ∪ B) ((π.parts.erase A).erase B))
      (fun _ _ => subset_univ _)
      (by
        intro x _
        by_cases hx : x ∈ A ∪ B
        · refine ⟨A ∪ B, ⟨mem_insert_self _ _, hx⟩, ?_⟩
          rintro C ⟨hC, hxC⟩
          rcases mem_insert.mp hC with rfl | hC'
          · rfl
          · exfalso
            have hCneB : C ≠ B := (mem_erase.mp hC').1
            have hC'2 := (mem_erase.mp hC').2
            have hCneA : C ≠ A := (mem_erase.mp hC'2).1
            have hCmem : C ∈ π.parts := (mem_erase.mp hC'2).2
            rcases mem_union.mp hx with hxA | hxB
            · exact hCneA (π.eq_of_mem_parts hCmem (π.part_mem.mpr (mem_univ i)) hxC hxA)
            · exact hCneB (π.eq_of_mem_parts hCmem (π.part_mem.mpr (mem_univ j)) hxC hxB)
        · have hxA : x ∉ A := fun h => hx (mem_union_left B h)
          have hxB : x ∉ B := fun h => hx (mem_union_right A h)
          have hneA : π.part x ≠ A := fun h => hxA (h ▸ π.mem_part (mem_univ x))
          have hneB : π.part x ≠ B := fun h => hxB (h ▸ π.mem_part (mem_univ x))
          refine ⟨π.part x,
            ⟨mem_insert_of_mem (mem_erase.mpr ⟨hneB, mem_erase.mpr ⟨hneA, π.part_mem.mpr (mem_univ x)⟩⟩),
             π.mem_part (mem_univ x)⟩, ?_⟩
          rintro C ⟨hC, hxC⟩
          rcases mem_insert.mp hC with rfl | hC'
          · exact absurd hxC hx
          · have hCmem : C ∈ π.parts := (mem_erase.mp (mem_erase.mp hC').2).2
            exact π.eq_of_mem_parts hCmem (π.part_mem.mpr (mem_univ x)) hxC (π.mem_part (mem_univ x)))
      (by
        intro hempty
        rcases mem_insert.mp hempty with hU | hE
        · have hi : i ∈ A ∪ B := mem_union_left B (π.mem_part (mem_univ i))
          rw [← hU] at hi
          exact notMem_empty i hi
        · exact π.empty_notMem_parts (mem_erase.mp (mem_erase.mp hE).2).2)

/-- Single step in a merger sequence: `none` leaves `π` unchanged, `some (i, j)` merges the
blocks of `i` and `j`. -/
def mergeStep {n₀ : ℕ} (π : SlotPartition n₀) : Option (Fin n₀ × Fin n₀) → SlotPartition n₀
  | none => π
  | some (i, j) => mergePair π i j

/-- Apply a sequence of `K` merger steps starting from the discrete partition `⊥`. -/
def applyMerges {n₀ : ℕ} : ∀ {K : ℕ}, (Fin K → Option (Fin n₀ × Fin n₀)) → SlotPartition n₀
  | 0, _ => ⊥
  | _ + 1, seq => mergeStep (applyMerges (fun k => seq k.castSucc)) (seq (Fin.last _))

private lemma exists_preMerge {n₀ : ℕ} {π : SlotPartition n₀} (hpos : 0 < rank π) :
    ∃ (π' : SlotPartition n₀) (i j : Fin n₀), rank π' = rank π - 1 ∧ mergePair π' i j = π := by
  have hlt : π.parts.card < n₀ := by
    unfold rank at hpos
    omega
  have hexB : ∃ B ∈ π.parts, 2 ≤ B.card := by
    by_contra hall
    push Not at hall
    have hsum : ∑ B ∈ π.parts, B.card ≤ π.parts.card := by
      calc
        ∑ B ∈ π.parts, B.card ≤ ∑ _B ∈ π.parts, 1 :=
          Finset.sum_le_sum fun B hB => Nat.lt_succ_iff.mp (hall B hB)
        _ = π.parts.card := by simp
    have htot : ∑ B ∈ π.parts, B.card = n₀ := by simpa using π.sum_card_parts
    omega
  obtain ⟨B, hB, hBcard⟩ := hexB
  obtain ⟨i, hiB⟩ := π.nonempty_of_mem_parts hB
  have herase_ne : (B.erase i).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    have h1 : (B.erase i).card = 0 := by rw [hemp]; simp
    have h2 : (B.erase i).card + 1 = B.card := Finset.card_erase_add_one hiB
    omega
  obtain ⟨j, hjB⟩ := herase_ne
  have hji : j ≠ i := (mem_erase.mp hjB).1
  have hsing_ne : ({i} : Finset (Fin n₀)) ≠ B.erase i := fun h =>
    hji (mem_singleton.mp (h.symm ▸ hjB))
  let π' : SlotPartition n₀ :=
    Finpartition.ofExistsUnique
      (insert ({i} : Finset (Fin n₀)) (insert (B.erase i) (π.parts.erase B)))
      (fun _ _ => subset_univ _)
      (by
        intro x _
        by_cases hxB : x ∈ B
        · by_cases hxi : x = i
          · subst hxi
            refine ⟨{x}, ⟨mem_insert_self _ _, mem_singleton_self x⟩, ?_⟩
            rintro C ⟨hC, hxC⟩
            rcases mem_insert.mp hC with rfl | hC'
            · rfl
            · rcases mem_insert.mp hC' with rfl | hC''
              · exact absurd hxC (notMem_erase x B)
              · exfalso
                exact (mem_erase.mp hC'').1 (π.eq_of_mem_parts (mem_erase.mp hC'').2 hB hxC hxB)
          · refine ⟨B.erase i, ⟨mem_insert_of_mem (mem_insert_self _ _), mem_erase.mpr ⟨hxi, hxB⟩⟩, ?_⟩
            rintro C ⟨hC, hxC⟩
            rcases mem_insert.mp hC with rfl | hC'
            · exact absurd (mem_singleton.mp hxC) hxi
            · rcases mem_insert.mp hC' with rfl | hC''
              · rfl
              · exfalso
                exact (mem_erase.mp hC'').1 (π.eq_of_mem_parts (mem_erase.mp hC'').2 hB hxC hxB)
        · have hneB : π.part x ≠ B := fun h => hxB (h ▸ π.mem_part (mem_univ x))
          refine ⟨π.part x,
            ⟨mem_insert_of_mem (mem_insert_of_mem (mem_erase.mpr ⟨hneB, π.part_mem.mpr (mem_univ x)⟩)),
             π.mem_part (mem_univ x)⟩, ?_⟩
          rintro C ⟨hC, hxC⟩
          rcases mem_insert.mp hC with rfl | hC'
          · exact absurd (mem_singleton.mp hxC ▸ hiB) hxB
          · rcases mem_insert.mp hC' with rfl | hC''
            · exact absurd (mem_erase.mp hxC).2 hxB
            · exact π.eq_of_mem_parts (mem_erase.mp hC'').2 (π.part_mem.mpr (mem_univ x))
                hxC (π.mem_part (mem_univ x)))
      (by
        intro hempty
        rcases mem_insert.mp hempty with h1 | h2
        · exact singleton_ne_empty i h1.symm
        · rcases mem_insert.mp h2 with h3 | h4
          · exact Finset.Nonempty.ne_empty ⟨j, hjB⟩ h3.symm
          · exact π.empty_notMem_parts (mem_erase.mp h4).2)
  have hsing_notMem : ({i} : Finset (Fin n₀)) ∉ π.parts.erase B := fun h =>
    (mem_erase.mp h).1 (π.eq_of_mem_parts (mem_erase.mp h).2 hB (mem_singleton_self i) hiB)
  have herase_notMem : B.erase i ∉ π.parts.erase B := fun h =>
    (mem_erase.mp h).1 (π.eq_of_mem_parts (mem_erase.mp h).2 hB hjB (mem_erase.mp hjB).2)
  have hcard' : π'.parts.card = π.parts.card + 1 := by
    change (insert ({i} : Finset (Fin n₀)) (insert (B.erase i) (π.parts.erase B))).card = _
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem herase_notMem]
    · have := Finset.card_erase_add_one hB
      omega
    · intro h
      rcases mem_insert.mp h with h1 | h2
      · exact hsing_ne h1
      · exact hsing_notMem h2
  have hrank' : rank π' = rank π - 1 := by
    unfold rank
    omega
  have hparti : π'.part i = {i} :=
    π'.part_eq_of_mem (mem_insert_self _ _) (mem_singleton_self i)
  have hpartj : π'.part j = B.erase i :=
    π'.part_eq_of_mem (mem_insert_of_mem (mem_insert_self _ _)) hjB
  have hmerge : mergePair π' i j = π := by
    unfold mergePair
    dsimp only
    split_ifs with hAB
    · exact absurd (hparti.symm.trans (hAB.trans hpartj)) hsing_ne
    · ext C
      change C ∈ insert (π'.part i ∪ π'.part j) ((π'.parts.erase (π'.part i)).erase (π'.part j)) ↔
        C ∈ π.parts
      rw [hparti, hpartj]
      have hunion : ({i} : Finset (Fin n₀)) ∪ B.erase i = B := by
        ext x
        simp only [mem_union, mem_singleton, mem_erase]
        by_cases hxi : x = i
        · subst hxi; simp [hiB]
        · simp [hxi]
      rw [hunion]
      have herase_parts : (π'.parts.erase {i}).erase (B.erase i) = π.parts.erase B := by
        change ((insert ({i} : Finset (Fin n₀)) (insert (B.erase i) (π.parts.erase B))).erase {i}).erase
          (B.erase i) = π.parts.erase B
        rw [Finset.erase_insert, Finset.erase_insert herase_notMem]
        intro h
        rcases mem_insert.mp h with h1 | h2
        · exact hsing_ne h1
        · exact hsing_notMem h2
      rw [herase_parts, Finset.insert_erase hB]
  exact ⟨π', i, j, hrank', hmerge⟩

private lemma exists_applyMerges_of_rank_le {n₀ K : ℕ} {π : SlotPartition n₀}
    (h : rank π ≤ K) :
    ∃ seq : Fin K → Option (Fin n₀ × Fin n₀), applyMerges seq = π := by
  induction K generalizing π with
  | zero =>
    have h0 : rank π = 0 := Nat.eq_zero_of_le_zero h
    exact ⟨Fin.elim0, (eq_bot_of_rank_eq_zero h0).symm⟩
  | succ K ih =>
    by_cases hle : rank π ≤ K
    · obtain ⟨seq, hseq⟩ := ih hle
      let seq' : Fin (K + 1) → Option (Fin n₀ × Fin n₀) :=
        Fin.snoc (α := fun _ => Option (Fin n₀ × Fin n₀)) seq none
      refine ⟨seq', ?_⟩
      simp only [applyMerges, mergeStep, seq', Fin.snoc_last]
      have hcast : (fun k : Fin K => Fin.snoc (α := fun _ => Option (Fin n₀ × Fin n₀)) seq none k.castSucc) = seq := by
        funext k; simp
      rw [hcast, hseq]
    · have hpos : 0 < rank π := by omega
      obtain ⟨π', i, j, hrank', hmerge⟩ := exists_preMerge hpos
      have hle' : rank π' ≤ K := by omega
      obtain ⟨seq, hseq⟩ := ih hle'
      let seq' : Fin (K + 1) → Option (Fin n₀ × Fin n₀) :=
        Fin.snoc (α := fun _ => Option (Fin n₀ × Fin n₀)) seq (some (i, j))
      refine ⟨seq', ?_⟩
      simp only [applyMerges, mergeStep, seq', Fin.snoc_last]
      have hcast : (fun k : Fin K => Fin.snoc (α := fun _ => Option (Fin n₀ × Fin n₀)) seq (some (i, j)) k.castSucc) = seq := by
        funext k; simp
      rw [hcast, hseq, hmerge]

/-- Low-rank partition count (`rank π ≤ K`):
the number of partitions of `Fin n₀` of rank at most `K` is at most `(1 + n₀^2)^K`. -/
theorem card_rank_le_bound (n₀ K : ℕ) :
    (univ.filter (fun π : SlotPartition n₀ => rank π ≤ K)).card ≤ (1 + n₀ ^ 2) ^ K := by
  have hsub : univ.filter (fun π : SlotPartition n₀ => rank π ≤ K) ⊆
      univ.image (applyMerges (n₀ := n₀) (K := K)) := by
    intro π hπ
    obtain ⟨seq, hseq⟩ := exists_applyMerges_of_rank_le (mem_filter.mp hπ).2
    exact mem_image.mpr ⟨seq, mem_univ _, hseq⟩
  calc
    (univ.filter (fun π : SlotPartition n₀ => rank π ≤ K)).card
        ≤ (univ.image (applyMerges (n₀ := n₀) (K := K))).card := Finset.card_le_card hsub
    _ ≤ (univ : Finset (Fin K → Option (Fin n₀ × Fin n₀))).card := Finset.card_image_le
    _ = (1 + n₀ ^ 2) ^ K := by
          rw [Finset.card_univ, Fintype.card_fun, Fintype.card_option, Fintype.card_prod,
            Fintype.card_fin, Fintype.card_fin]
          ring

/-- Low-rank partition count (`rank π < K`):
the number of partitions of `Fin n₀` of rank strictly less than `K` is at most `(1 + n₀^2)^K`. -/
theorem card_rank_lt_bound (n₀ K : ℕ) :
    (univ.filter (fun π : SlotPartition n₀ => rank π < K)).card ≤ (1 + n₀ ^ 2) ^ K := by
  refine (Finset.card_le_card ?_).trans (card_rank_le_bound n₀ K)
  intro π hπ
  exact mem_filter.mpr ⟨mem_univ _, Nat.le_of_lt (mem_filter.mp hπ).2⟩

/-! ### Section 4: Binary-character expansion of within-class equality -/

/-- Binary character `(-1)^(⟨χ, x⟩)` on `Fin m → Bool`. -/
def binChar {m : ℕ} (χ x : Fin m → Bool) : ℝ :=
  ∏ k : Fin m, if χ k && x k then (-1 : ℝ) else 1

lemma binChar_eq_neg_one_pow {m : ℕ} (χ x : Fin m → Bool) :
    binChar χ x = (-1 : ℝ) ^ (univ.filter fun k : Fin m => χ k && x k).card := by
  unfold binChar
  rw [← Finset.prod_filter_mul_prod_filter_not univ (fun k : Fin m => χ k && x k)]
  have h1 : ∏ k ∈ univ.filter (fun k : Fin m => χ k && x k),
      (if χ k && x k then (-1 : ℝ) else 1) =
      (-1 : ℝ) ^ (univ.filter fun k : Fin m => χ k && x k).card := by
    rw [Finset.prod_congr rfl (g := fun _ => (-1 : ℝ)) (fun k hk => by simp [(mem_filter.mp hk).2]),
      Finset.prod_const]
  have h2 : ∏ k ∈ univ.filter (fun k : Fin m => ¬ (χ k && x k)),
      (if χ k && x k then (-1 : ℝ) else 1) = 1 :=
    Finset.prod_eq_one fun k hk => by simp [(mem_filter.mp hk).2]
  rw [h1, h2, mul_one]

lemma binChar_eq_one_or_neg_one {m : ℕ} (χ x : Fin m → Bool) :
    binChar χ x = 1 ∨ binChar χ x = -1 := by
  rw [binChar_eq_neg_one_pow]
  exact neg_one_pow_eq_or ℝ _

lemma abs_binChar {m : ℕ} (χ x : Fin m → Bool) : |binChar χ x| = 1 := by
  rcases binChar_eq_one_or_neg_one χ x with h | h <;> simp [h]

lemma binChar_mul {m : ℕ} (χ x y : Fin m → Bool) :
    binChar χ x * binChar χ y =
      ∏ k : Fin m, if χ k && (x k != y k) then (-1 : ℝ) else 1 := by
  unfold binChar
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun k _ => ?_
  cases χ k <;> cases x k <;> cases y k <;> norm_num

/-- Binary-character expansion of pairwise equality `[x = y]` on `Fin m → Bool`:
`[x = y] = (1 / 2^m) * ∑_{χ : Fin m → Bool} (-1)^⟨χ, x⟩ * (-1)^⟨χ, y⟩`. -/
theorem eq_indicator_binChar_expansion {m : ℕ} (x y : Fin m → Bool) :
    ((2 : ℝ) ^ m)⁻¹ * ∑ χ : Fin m → Bool, binChar χ x * binChar χ y =
      if x = y then (1 : ℝ) else 0 := by
  have hsum : ∑ χ : Fin m → Bool, binChar χ x * binChar χ y =
      ∏ k : Fin m, ∑ b : Bool, (if b && (x k != y k) then (-1 : ℝ) else 1) := by
    simp_rw [binChar_mul]
    rw [Fintype.prod_sum]
  rw [hsum]
  by_cases hxy : x = y
  · subst hxy
    simp only [↓reduceIte]
    have hprod : ∏ k : Fin m, ∑ b : Bool, (if b && (x k != x k) then (-1 : ℝ) else 1) =
        (2 : ℝ) ^ m := by
      simp
    rw [hprod, inv_mul_cancel₀ (by positivity)]
  · simp only [hxy, ↓reduceIte]
    have hex : ∃ k : Fin m, x k ≠ y k := by
      by_contra hall
      push Not at hall
      exact hxy (funext hall)
    obtain ⟨k, hk⟩ := hex
    have hk0 : ∑ b : Bool, (if b && (x k != y k) then (-1 : ℝ) else 1) = 0 := by
      cases hx : x k <;> cases hy : y k
      · exact absurd (hx.trans hy.symm) hk
      · norm_num
      · norm_num
      · exact absurd (hx.trans hy.symm) hk
    rw [Finset.prod_eq_zero (mem_univ k) hk0, mul_zero]

/-- Total absolute coefficient of the binary-character expansion of pairwise equality is `1`. -/
theorem sum_abs_binChar_coeff (m : ℕ) :
    ∑ _χ : Fin m → Bool, |((2 : ℝ) ^ m)⁻¹| = 1 := by
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
    nsmul_eq_mul, abs_of_nonneg (by positivity)]
  push_cast
  exact mul_inv_cancel₀ (by positivity)

/-- Canonical representative of the block of `σ` containing `i` (the minimum element of the block). -/
def blockRep {n₀ : ℕ} (σ : SlotPartition n₀) (i : Fin n₀) : Fin n₀ :=
  (σ.part i).min' (σ.part_nonempty.mpr (mem_univ i))

lemma blockRep_mem_part {n₀ : ℕ} (σ : SlotPartition n₀) (i : Fin n₀) :
    blockRep σ i ∈ σ.part i :=
  Finset.min'_mem _ _

lemma blockRep_eq_of_mem {n₀ : ℕ} (σ : SlotPartition n₀) {B : Finset (Fin n₀)}
    (hB : B ∈ σ.parts) {i j : Fin n₀} (hi : i ∈ B) (hj : j ∈ B) :
    blockRep σ i = blockRep σ j := by
  unfold blockRep
  have h1 : σ.part i = B := σ.part_eq_of_mem hB hi
  have h2 : σ.part j = B := σ.part_eq_of_mem hB hj
  simp [h1, h2]

lemma isConstOn_iff_eq_blockRep {n₀ : ℕ} {β : Type*} (g : Fin n₀ → β) (σ : SlotPartition n₀) :
    isConstOn g σ ↔ ∀ i : Fin n₀, g i = g (blockRep σ i) := by
  constructor
  · intro h i
    exact h (σ.part i) (σ.part_mem.mpr (mem_univ i)) i (σ.mem_part (mem_univ i))
      (blockRep σ i) (blockRep_mem_part σ i)
  · intro h B hB i hi j hj
    rw [h i, h j, blockRep_eq_of_mem σ hB hi hj]

/-- Single-slot sign factor for slot `j` in the binary-character expansion of `[isConstOn g σ]`. -/
def slotSign {n₀ m : ℕ} (σ : SlotPartition n₀) (χ : Fin n₀ → Fin m → Bool)
    (j : Fin n₀) (x : Fin m → Bool) : ℝ :=
  binChar (χ j) x * ∏ i ∈ univ.filter (fun i : Fin n₀ => blockRep σ i = j), binChar (χ i) x

lemma slotSign_eq_one_or_neg_one {n₀ m : ℕ} (σ : SlotPartition n₀) (χ : Fin n₀ → Fin m → Bool)
    (j : Fin n₀) (x : Fin m → Bool) :
    slotSign σ χ j x = 1 ∨ slotSign σ χ j x = -1 := by
  unfold slotSign
  have hprod : ∀ s : Finset (Fin n₀),
      (∏ i ∈ s, binChar (χ i) x) = 1 ∨ (∏ i ∈ s, binChar (χ i) x) = -1 := by
    intro s
    induction s using Finset.induction_on with
    | empty => left; simp
    | insert a s ha ih =>
      rw [Finset.prod_insert ha]
      rcases binChar_eq_one_or_neg_one (χ a) x with h1 | h1 <;>
        rcases ih with h2 | h2 <;> simp [h1, h2]
  rcases binChar_eq_one_or_neg_one (χ j) x with h1 | h1 <;>
    rcases hprod (univ.filter fun i => blockRep σ i = j) with h2 | h2 <;>
    simp [h1, h2]

lemma abs_slotSign {n₀ m : ℕ} (σ : SlotPartition n₀) (χ : Fin n₀ → Fin m → Bool)
    (j : Fin n₀) (x : Fin m → Bool) :
    |slotSign σ χ j x| = 1 := by
  rcases slotSign_eq_one_or_neg_one σ χ j x with h | h <;> simp [h]

/-- Binary-character expansion of `[isConstOn g σ]` as a uniform average of products of
single-slot `±1` signs. -/
theorem isConstOn_binChar_expansion {n₀ m : ℕ}
    (σ : SlotPartition n₀) (g : Fin n₀ → Fin m → Bool) :
    (if isConstOn g σ then (1 : ℝ) else 0) =
      ((2 : ℝ) ^ (n₀ * m))⁻¹ *
        ∑ χ : Fin n₀ → Fin m → Bool, ∏ j : Fin n₀, slotSign σ χ j (g j) := by
  have hind : (if isConstOn g σ then (1 : ℝ) else 0) =
      ∏ i : Fin n₀, (if g i = g (blockRep σ i) then (1 : ℝ) else 0) := by
    rw [isConstOn_iff_eq_blockRep]
    split_ifs with h
    · exact (Finset.prod_eq_one fun i _ => by simp [h i]).symm
    · push Not at h
      obtain ⟨i, hi⟩ := h
      exact (Finset.prod_eq_zero (mem_univ i) (by simp [hi])).symm
  rw [hind]
  simp_rw [← eq_indicator_binChar_expansion]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    inv_pow ((2 : ℝ) ^ m) n₀, ← pow_mul, mul_comm m n₀, Fintype.prod_sum]
  congr 1
  refine Finset.sum_congr rfl fun χ _ => ?_
  rw [Finset.prod_mul_distrib]
  have hgroup :
      ∏ i : Fin n₀, binChar (χ i) (g (blockRep σ i)) =
      ∏ j : Fin n₀, ∏ i ∈ univ.filter (fun i : Fin n₀ => blockRep σ i = j),
        binChar (χ i) (g j) := by
    rw [← Finset.prod_fiberwise_of_maps_to (g := blockRep σ) (t := univ) (fun _ _ => mem_univ _)]
    refine Finset.prod_congr rfl fun j _ => ?_
    refine Finset.prod_congr rfl fun i hi => ?_
    rw [(mem_filter.mp hi).2]
  rw [hgroup, ← Finset.prod_mul_distrib]
  rfl

/-- Total absolute coefficient of the binary-character expansion of `[isConstOn g σ]` is `1`. -/
theorem sum_abs_isConstOn_binChar_coeff (n₀ m : ℕ) :
    ∑ _χ : Fin n₀ → Fin m → Bool, |((2 : ℝ) ^ (n₀ * m))⁻¹| = 1 := by
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fun,
    Fintype.card_bool, Fintype.card_fin, Fintype.card_fin, nsmul_eq_mul,
    abs_of_nonneg (by positivity)]
  push_cast
  rw [← pow_mul, mul_comm m n₀]
  exact mul_inv_cancel₀ (by positivity)

/-! ### Section 5: Rank-truncated Möbius inversion + character expansion -/

/-- When `rank (kerPartition g) < K`, the Möbius inversion sum for `[kerPartition g = π]`
truncates exactly to coarsenings `σ ≥ π` of rank `< K`. -/
theorem mobius_inversion_kerPartition_rank_lt {n₀ K : ℕ} {β : Type*}
    (π : SlotPartition n₀) (g : Fin n₀ → β) (hg : rank (kerPartition g) < K) :
    ∑ σ ∈ univ.filter (fun σ : SlotPartition n₀ => π ≤ σ ∧ rank σ < K),
      (mobius π σ : ℝ) * (if isConstOn g σ then (1 : ℝ) else 0) =
    if kerPartition g = π then (1 : ℝ) else 0 := by
  rw [← mobius_inversion_kerPartition π g]
  refine Finset.sum_subset ?_ ?_
  · intro σ hσ
    exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hσ).2.1⟩
  · intro σ hσ hnot
    have hnot_const : ¬ isConstOn g σ := by
      intro hconst
      have hle : σ ≤ kerPartition g := (isConstOn_iff_le_kerPartition g σ).mp hconst
      have hrank : rank σ < K := (rank_mono hle).trans_lt hg
      exact hnot (mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hσ).2, hrank⟩)
    simp [hnot_const]

/-- Combined rank-truncated Möbius and binary-character expansion of `[kerPartition g = π]`
for `g : Fin n₀ → Fin m → Bool` with `rank (kerPartition g) < K`. -/
theorem kerPartition_indicator_expansion {n₀ m K : ℕ}
    (π : SlotPartition n₀) (g : Fin n₀ → Fin m → Bool) (hg : rank (kerPartition g) < K) :
    (if kerPartition g = π then (1 : ℝ) else 0) =
      ∑ σ ∈ univ.filter (fun σ : SlotPartition n₀ => π ≤ σ ∧ rank σ < K),
        (mobius π σ : ℝ) * (((2 : ℝ) ^ (n₀ * m))⁻¹ *
          ∑ χ : Fin n₀ → Fin m → Bool, ∏ j : Fin n₀, slotSign σ χ j (g j)) := by
  rw [← mobius_inversion_kerPartition_rank_lt π g hg]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [isConstOn_binChar_expansion σ g]

end
end AdaptiveMCSP
