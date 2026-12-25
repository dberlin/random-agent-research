module

public import ColumnHitsSeed
public import PartitionInversion
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section
namespace AdaptiveMCSP
open Finset
open scoped Classical
noncomputable section

/-!
# Schedule Existence via Probabilistic Union Bounds

Formalization of the two schedule-existence union bounds from Section 3.1 ("Schedules")
of `Paper.typ`:

1. `exists_good_group_schedule`: existence of a group table `grp : Fin w → Fin M₀ → Fin b → Fin G`
   such that (a) for every time `t` and every heavy group subset `H ⊆ Fin G` of size `≥ G / (2a)`,
   at most `δ * M₀ / 2` indices `z` have fewer than `b / (4a)` slots landing in `H`, and
   (b) for every `w`-tuple `zs : Fin w → Fin M₀`, fewer than `2w` of the `w * b` chronologically
   ordered slots repeat an earlier group name (equivalently, `rank (kerPartition ...) < 2 * w`).
2. `exists_good_slot_schedule`: given a good group table `grp`, existence of per-`(t, z, y, s)`
   column-and-mask draws `(J, mask) : Fin L × (Fin h → Bool)` such that for every time `t` and
   every marking of `d` cells in `Fin G × Fin L` by nonzero `h`-bit vectors, at most `δ * M₀ * M₁`
   pairs `(z, y)` have `≤ a` hitting slots.
-/

/-! ### Section 1: Union bound and independent binomial lower tail -/

private theorem finset_union_bound {α β : Type*} [DecidableEq β] (s : Finset α)
    (f : α → Finset β) (b : ℝ) (hf : ∀ i ∈ s, ((f i).card : ℝ) ≤ b) :
    ((s.biUnion f).card : ℝ) ≤ s.card * b := by
  have hc : ((s.biUnion f).card : ℝ) ≤ ((∑ i ∈ s, (f i).card : ℕ) : ℝ) :=
    Nat.cast_le.mpr card_biUnion_le
  rw [Nat.cast_sum] at hc
  exact hc.trans ((sum_le_sum hf).trans_eq (by rw [sum_const, nsmul_eq_mul]))

/-- General Chernoff lower tail for independent Bernoulli indicators on a finite product space. -/
theorem binomial_lower_tail_chernoff {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α : ι → Type*} [∀ i, Fintype (α i)] (hα : ∀ i, 0 < Fintype.card (α i))
    (P : ∀ i, α i → Prop) [∀ i, DecidablePred (P i)]
    (lam tau : ℝ) (hlam : 0 ≤ lam) :
    ((univ.filter fun f : ∀ i, α i =>
        ((univ.filter fun i => P i (f i)).card : ℝ) ≤ tau).card : ℝ) ≤
      (Fintype.card (∀ i, α i) : ℝ) *
        Real.exp (lam * tau - (1 - Real.exp (-lam)) *
          ∑ i : ι, ((univ.filter (P i)).card : ℝ) / (Fintype.card (α i) : ℝ)) := by
  let B : Finset (∀ i, α i) :=
    univ.filter fun f => ((univ.filter fun i => P i (f i)).card : ℝ) ≤ tau
  let p : ι → ℝ := fun i => ((univ.filter (P i)).card : ℝ) / (Fintype.card (α i) : ℝ)
  have hcoord : ∀ i : ι,
      (∑ x : α i, Real.exp (if P i x then -lam else 0)) ≤
        (Fintype.card (α i) : ℝ) * Real.exp (-(1 - Real.exp (-lam)) * p i) := by
    intro i
    have hcard : ((univ.filter (P i)).card : ℝ) + ((univ.filter fun x => ¬ P i x).card : ℝ) =
        (Fintype.card (α i) : ℝ) := by
      exact_mod_cast Finset.card_filter_add_card_filter_not (s := (univ : Finset (α i))) (p := P i)
    have hsum : (∑ x : α i, Real.exp (if P i x then -lam else 0)) =
        ((univ.filter (P i)).card : ℝ) * Real.exp (-lam) +
        ((univ.filter fun x => ¬ P i x).card : ℝ) := by
      have h1 : ∀ x : α i, Real.exp (if P i x then -lam else 0) =
          (if P i x then Real.exp (-lam) else 0) + (if ¬ P i x then 1 else 0) := by
        intro x
        by_cases hx : P i x <;> simp [hx]
      simp_rw [h1]
      rw [sum_add_distrib, sum_ite, sum_const_zero, add_zero, sum_const, nsmul_eq_mul,
        sum_boole]
    have hpos : (0 : ℝ) < (Fintype.card (α i) : ℝ) := Nat.cast_pos.mpr (hα i)
    have heq : (∑ x : α i, Real.exp (if P i x then -lam else 0)) =
        (Fintype.card (α i) : ℝ) * (-(1 - Real.exp (-lam)) * p i + 1) := by
      rw [hsum]
      dsimp only [p]
      have hne : (Fintype.card (α i) : ℝ) ≠ 0 := ne_of_gt hpos
      field_simp
      linarith
    rw [heq]
    exact mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) hpos.le
  have hmgf :
      (∑ f : ∀ i, α i, Real.exp (-lam * ((univ.filter fun i => P i (f i)).card : ℝ))) ≤
        (Fintype.card (∀ i, α i) : ℝ) * Real.exp (-(1 - Real.exp (-lam)) * ∑ i : ι, p i) := by
    have hprod_eq :
        (∑ f : ∀ i, α i, Real.exp (-lam * ((univ.filter fun i => P i (f i)).card : ℝ))) =
          ∏ i : ι, ∑ x : α i, Real.exp (if P i x then -lam else 0) := by
      rw [Fintype.prod_sum]
      refine sum_congr rfl fun f _ => ?_
      rw [← Real.exp_sum]
      congr 1
      rw [sum_ite, sum_const_zero, add_zero, sum_const, nsmul_eq_mul]
      ring
    rw [hprod_eq]
    calc
      ∏ i : ι, ∑ x : α i, Real.exp (if P i x then -lam else 0)
          ≤ ∏ i : ι, ((Fintype.card (α i) : ℝ) * Real.exp (-(1 - Real.exp (-lam)) * p i)) :=
        prod_le_prod₀ (fun i _ => sum_nonneg fun x _ => (Real.exp_pos _).le) fun i _ => hcoord i
      _ = (∏ i : ι, (Fintype.card (α i) : ℝ)) *
            ∏ i : ι, Real.exp (-(1 - Real.exp (-lam)) * p i) := prod_mul_distrib
      _ = (Fintype.card (∀ i, α i) : ℝ) *
            Real.exp (-(1 - Real.exp (-lam)) * ∑ i : ι, p i) := by
        rw [← Real.exp_sum, ← mul_sum, ← Nat.cast_prod, ← Fintype.card_pi]
  have hmarkov : (B.card : ℝ) * Real.exp (-lam * tau) ≤
      (Fintype.card (∀ i, α i) : ℝ) * Real.exp (-(1 - Real.exp (-lam)) * ∑ i : ι, p i) := by
    calc
      (B.card : ℝ) * Real.exp (-lam * tau)
          = ∑ _f ∈ B, Real.exp (-lam * tau) := by rw [sum_const, nsmul_eq_mul]
      _ ≤ ∑ f ∈ B, Real.exp (-lam * ((univ.filter fun i => P i (f i)).card : ℝ)) := by
        refine sum_le_sum fun f hf => Real.exp_le_exp.mpr ?_
        have hle : ((univ.filter fun i => P i (f i)).card : ℝ) ≤ tau := (mem_filter.mp hf).2
        nlinarith
      _ ≤ ∑ f : ∀ i, α i, Real.exp (-lam * ((univ.filter fun i => P i (f i)).card : ℝ)) :=
        sum_le_univ_sum_of_nonneg fun _ => (Real.exp_pos _).le
      _ ≤ _ := hmgf
  have hmul := mul_le_mul_of_nonneg_right hmarkov (Real.exp_pos (lam * tau)).le
  calc
    (B.card : ℝ) = (B.card : ℝ) * Real.exp (-lam * tau) * Real.exp (lam * tau) := by
      rw [mul_assoc, ← Real.exp_add]
      simp
    _ ≤ (Fintype.card (∀ i, α i) : ℝ) * Real.exp (-(1 - Real.exp (-lam)) * ∑ i : ι, p i) *
          Real.exp (lam * tau) := hmul
    _ = (Fintype.card (∀ i, α i) : ℝ) *
          Real.exp (lam * tau - (1 - Real.exp (-lam)) * ∑ i : ι, p i) := by
      rw [mul_assoc, ← Real.exp_add]
      congr 2
      ring

private lemma one_sub_exp_neg_half_ge : (3 : ℝ) / 8 ≤ 1 - Real.exp (-(1 / 2 : ℝ)) := by
  have hsum := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) 3
  simp [Finset.sum_range_succ, Nat.factorial] at hsum
  have hpos : (0 : ℝ) < Real.exp (1 / 2) := Real.exp_pos _
  have hinv : Real.exp (-(1 / 2 : ℝ)) ≤ 5 / 8 := by
    rw [Real.exp_neg, inv_le_iff_one_le_mul₀ hpos]
    linarith
  linarith

private lemma one_sub_exp_neg_one_ge : (3 : ℝ) / 5 ≤ 1 - Real.exp (-1) := by
  have hsum := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 1) 3
  simp [Finset.sum_range_succ, Nat.factorial] at hsum
  have hpos : (0 : ℝ) < Real.exp 1 := Real.exp_pos _
  have hinv : Real.exp (-1) ≤ 2 / 5 := by
    rw [Real.exp_neg, inv_le_iff_one_le_mul₀ hpos]
    linarith
  linarith

/-- Multiplicative lower tail at half the mean: `P(X ≤ μ/2) ≤ exp(-μ/8)`. -/
theorem binomial_lower_tail_half {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α : ι → Type*} [∀ i, Fintype (α i)] (hα : ∀ i, 0 < Fintype.card (α i))
    (P : ∀ i, α i → Prop) [∀ i, DecidablePred (P i)]
    (tau mu : ℝ) (hmu : mu ≤ ∑ i : ι, ((univ.filter (P i)).card : ℝ) / (Fintype.card (α i) : ℝ))
    (htau : tau ≤ mu / 2) :
    ((univ.filter fun f : ∀ i, α i =>
        ((univ.filter fun i => P i (f i)).card : ℝ) ≤ tau).card : ℝ) ≤
      (Fintype.card (∀ i, α i) : ℝ) * Real.exp (-mu / 8) := by
  refine (binomial_lower_tail_chernoff hα P (1 / 2) tau (by norm_num)).trans ?_
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (Nat.cast_nonneg _)
  have h1 := one_sub_exp_neg_half_ge
  have hsum_nonneg : (0 : ℝ) ≤ ∑ i : ι, ((univ.filter (P i)).card : ℝ) / (Fintype.card (α i) : ℝ) :=
    sum_nonneg fun i _ => by positivity
  have h2 : (3 / 8 : ℝ) * mu ≤
      (1 - Real.exp (-(1 / 2 : ℝ))) *
        ∑ i : ι, ((univ.filter (P i)).card : ℝ) / (Fintype.card (α i) : ℝ) := by
    calc
      (3 / 8 : ℝ) * mu ≤ (3 / 8 : ℝ) *
          ∑ i : ι, ((univ.filter (P i)).card : ℝ) / (Fintype.card (α i) : ℝ) := by nlinarith
      _ ≤ (1 - Real.exp (-(1 / 2 : ℝ))) *
          ∑ i : ι, ((univ.filter (P i)).card : ℝ) / (Fintype.card (α i) : ℝ) :=
        mul_le_mul_of_nonneg_right h1 hsum_nonneg
  linarith

/-- Lower tail at tilting parameter `λ = 1`: `P(X ≤ τ) ≤ exp(τ - (3/5) μ)`. -/
theorem binomial_lower_tail_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α : ι → Type*} [∀ i, Fintype (α i)] (hα : ∀ i, 0 < Fintype.card (α i))
    (P : ∀ i, α i → Prop) [∀ i, DecidablePred (P i)]
    (tau mu : ℝ) (hmu : mu ≤ ∑ i : ι, ((univ.filter (P i)).card : ℝ) / (Fintype.card (α i) : ℝ)) :
    ((univ.filter fun f : ∀ i, α i =>
        ((univ.filter fun i => P i (f i)).card : ℝ) ≤ tau).card : ℝ) ≤
      (Fintype.card (∀ i, α i) : ℝ) * Real.exp (tau - (3 / 5) * mu) := by
  refine (binomial_lower_tail_chernoff hα P 1 tau (by norm_num)).trans ?_
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (Nat.cast_nonneg _)
  have h1 := one_sub_exp_neg_one_ge
  have hsum_nonneg : (0 : ℝ) ≤ ∑ i : ι, ((univ.filter (P i)).card : ℝ) / (Fintype.card (α i) : ℝ) :=
    sum_nonneg fun i _ => by positivity
  have h2 : (3 / 5 : ℝ) * mu ≤
      (1 - Real.exp (-1)) *
        ∑ i : ι, ((univ.filter (P i)).card : ℝ) / (Fintype.card (α i) : ℝ) := by
    calc
      (3 / 5 : ℝ) * mu ≤ (3 / 5 : ℝ) *
          ∑ i : ι, ((univ.filter (P i)).card : ℝ) / (Fintype.card (α i) : ℝ) := by nlinarith
      _ ≤ (1 - Real.exp (-1)) *
          ∑ i : ι, ((univ.filter (P i)).card : ℝ) / (Fintype.card (α i) : ℝ) :=
        mul_le_mul_of_nonneg_right h1 hsum_nonneg
  linarith

/-! ### Section 2: Repeat slots and rank of `kerPartition` -/

/-- The chronologically repeated positions of a sequence `g : Fin n₀ → β`. -/
def repeatSlots {n₀ : ℕ} {β : Type*} [DecidableEq β] (g : Fin n₀ → β) : Finset (Fin n₀) :=
  univ.filter fun i => ∃ j : Fin n₀, j < i ∧ g j = g i

/-- The parts of `kerPartition g` are in bijection with the image of `g`. -/
theorem card_kerPartition_parts_eq_card_image {n₀ : ℕ} {β : Type*}
    (g : Fin n₀ → β) :
    (kerPartition g).parts.card = (univ.image g).card := by
  have hpart_eq (i : Fin n₀) :
      (kerPartition g).part i = univ.filter fun j : Fin n₀ => g j = g i := by
    ext j
    rw [kerPartition, Finpartition.mem_part_ofSetoid_iff_rel]
    simp [eq_comm]
  have hparts : (kerPartition g).parts =
      (univ.image g).image (fun y => univ.filter fun i : Fin n₀ => g i = y) := by
    ext B
    simp only [mem_image, mem_univ, true_and]
    constructor
    · intro hB
      obtain ⟨i, hiB⟩ := (kerPartition g).nonempty_of_mem_parts hB
      have hEq : (kerPartition g).part i = B := (kerPartition g).part_eq_of_mem hB hiB
      exact ⟨g i, ⟨i, rfl⟩, by rw [← hpart_eq i, hEq]⟩
    · rintro ⟨y, ⟨i, rfl⟩, rfl⟩
      rw [← hpart_eq i]
      exact (kerPartition g).part_mem.mpr (mem_univ i)
  rw [hparts]
  refine Finset.card_image_of_injOn fun y₁ hy₁ y₂ hy₂ hEq => ?_
  obtain ⟨i, _, rfl⟩ := mem_image.mp hy₁
  have hi : i ∈ univ.filter fun j : Fin n₀ => g j = g i := by simp
  rw [hEq] at hi
  exact (mem_filter.mp hi).2

/-- The number of chronologically repeated slots equals `rank (kerPartition g)`. -/
theorem card_repeatSlots_eq_rank_kerPartition {n₀ : ℕ} {β : Type*} [DecidableEq β]
    (g : Fin n₀ → β) :
    (repeatSlots g).card = rank (kerPartition g) := by
  let firstSlots : Finset (Fin n₀) := univ.filter fun i => ¬ ∃ j : Fin n₀, j < i ∧ g j = g i
  have hsum : (repeatSlots g).card + firstSlots.card = n₀ := by
    simpa [repeatSlots, firstSlots] using
      Finset.card_filter_add_card_filter_not (s := (univ : Finset (Fin n₀)))
        (p := fun i => ∃ j : Fin n₀, j < i ∧ g j = g i)
  have hfirst_img : firstSlots.image g = univ.image g := by
    ext y
    simp only [mem_image, mem_univ, true_and, firstSlots, mem_filter]
    constructor
    · rintro ⟨i, ⟨_, rfl⟩⟩
      exact ⟨i, rfl⟩
    · rintro ⟨i, rfl⟩
      let F := univ.filter fun j : Fin n₀ => g j = g i
      have hF : F.Nonempty := ⟨i, by simp [F]⟩
      let m := F.min' hF
      have hmF : m ∈ F := F.min'_mem hF
      refine ⟨m, fun h => ?_, (mem_filter.mp hmF).2⟩
      rcases h with ⟨j, hjm, hjg⟩
      have hjF : j ∈ F := by
        simp only [F, mem_filter, mem_univ, true_and]
        exact hjg.trans (mem_filter.mp hmF).2
      exact absurd (F.min'_le j hjF) (not_le_of_gt hjm)
  have hinj : Set.InjOn g (firstSlots : Set (Fin n₀)) := by
    intro i₁ hi₁ i₂ hi₂ hEq
    have h1 := (mem_filter.mp hi₁).2
    have h2 := (mem_filter.mp hi₂).2
    rcases lt_trichotomy i₁ i₂ with hlt | rfl | hgt
    · exact absurd ⟨i₁, hlt, hEq⟩ h2
    · rfl
    · exact absurd ⟨i₂, hgt, hEq.symm⟩ h1
  have hfirst_card : firstSlots.card = (kerPartition g).parts.card := by
    rw [card_kerPartition_parts_eq_card_image, ← Finset.card_image_of_injOn hinj, hfirst_img]
    congr 1
    ext
    simp
  unfold rank
  omega

/-- Union bound on functions `Fin n₀ → Fin G` whose kernel partition has rank at least `K`. -/
theorem card_high_rank_functions (n₀ G K : ℕ) (hG : 0 < G) :
    ((univ.filter fun g : Fin n₀ → Fin G => K ≤ rank (kerPartition g)).card : ℝ) ≤
      (Fintype.card (Fin n₀ → Fin G) : ℝ) * ((n₀ : ℝ) ^ 2 / G) ^ K := by
  by_cases hKn : n₀ < K
  · have hemp : (univ.filter fun g : Fin n₀ → Fin G => K ≤ rank (kerPartition g)) = ∅ := by
      ext g
      simp only [mem_filter, mem_univ, true_and, notMem_empty, iff_false, not_le]
      have hle : rank (kerPartition g) ≤ n₀ := Nat.sub_le n₀ _
      omega
    rw [hemp, card_empty, Nat.cast_zero]
    positivity
  · push Not at hKn
    let matchEvent (R : Finset (Fin n₀)) (prev : R → Fin n₀) : Finset (Fin n₀ → Fin G) :=
      univ.filter fun g => ∀ i : R, prev i < i.val ∧ g (prev i) = g i.val
    have hmatch_card : ∀ R ∈ powersetCard K (univ : Finset (Fin n₀)), ∀ prev : R → Fin n₀,
        ((matchEvent R prev).card : ℝ) ≤ (G : ℝ) ^ (n₀ - K) := by
      intro R hR prev
      have hRcard : R.card = K := (mem_powersetCard.mp hR).2
      by_cases hvalid : ∀ i : R, prev i < i.val
      · have hinj : Set.InjOn (fun (g : Fin n₀ → Fin G) (j : {x : Fin n₀ // x ∉ R}) => g j.val)
            (matchEvent R prev : Set (Fin n₀ → Fin G)) := by
          intro g₁ hg₁ g₂ hg₂ hEq
          have h1 := (mem_filter.mp hg₁).2
          have h2 := (mem_filter.mp hg₂).2
          funext i
          suffices ∀ m : ℕ, ∀ j : Fin n₀, j.val = m → g₁ j = g₂ j from this i.val i rfl
          intro m
          induction m using Nat.strongRecOn with
          | ind m ih =>
            intro j hj
            by_cases hjR : j ∈ R
            · have hp := hvalid ⟨j, hjR⟩
              have hlt : (prev ⟨j, hjR⟩).val < m := hj ▸ hp
              have hprev := ih (prev ⟨j, hjR⟩).val hlt (prev ⟨j, hjR⟩) rfl
              rw [← (h1 ⟨j, hjR⟩).2, ← (h2 ⟨j, hjR⟩).2, hprev]
            · exact congrFun hEq ⟨j, hjR⟩
        have hle : (matchEvent R prev).card ≤ Fintype.card ({x : Fin n₀ // x ∉ R} → Fin G) := by
          calc
            (matchEvent R prev).card
                = ((matchEvent R prev).image
                    (fun (g : Fin n₀ → Fin G) (j : {x : Fin n₀ // x ∉ R}) => g j.val)).card :=
              (Finset.card_image_of_injOn hinj).symm
            _ ≤ (univ : Finset ({x : Fin n₀ // x ∉ R} → Fin G)).card :=
              Finset.card_le_card (subset_univ _)
            _ = Fintype.card ({x : Fin n₀ // x ∉ R} → Fin G) := card_univ
        have hcard_compl : Fintype.card {x : Fin n₀ // x ∉ R} = n₀ - K := by
          rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe, hRcard]
        rw [Fintype.card_fun, Fintype.card_fin, hcard_compl] at hle
        exact_mod_cast hle
      · have hemp : matchEvent R prev = ∅ := by
          ext g
          simp only [matchEvent, mem_filter, mem_univ, true_and, notMem_empty, iff_false]
          intro h
          exact hvalid fun i => (h i).1
        rw [hemp, card_empty, Nat.cast_zero]
        positivity
    have hsub : (univ.filter fun g : Fin n₀ → Fin G => K ≤ rank (kerPartition g)) ⊆
        (powersetCard K (univ : Finset (Fin n₀))).biUnion fun R =>
          (univ : Finset (R → Fin n₀)).biUnion (matchEvent R) := by
      intro g hg
      have hrank : K ≤ (repeatSlots g).card := by
        rw [card_repeatSlots_eq_rank_kerPartition]
        exact (mem_filter.mp hg).2
      obtain ⟨R, hR⟩ := powersetCard_nonempty.mpr hrank
      obtain ⟨hRsub, hRcard⟩ := mem_powersetCard.mp hR
      have hex : ∀ i : R, ∃ j : Fin n₀, j < i.val ∧ g j = g i.val := fun i =>
        (mem_filter.mp (hRsub i.property)).2
      let prev : R → Fin n₀ := fun i => Classical.choose (hex i)
      refine mem_biUnion.mpr ⟨R, mem_powersetCard.mpr ⟨subset_univ _, hRcard⟩, ?_⟩
      refine mem_biUnion.mpr ⟨prev, mem_univ _, ?_⟩
      exact mem_filter.mpr ⟨mem_univ _, fun i => Classical.choose_spec (hex i)⟩
    have hbound :
        ((univ.filter fun g : Fin n₀ → Fin G => K ≤ rank (kerPartition g)).card : ℝ) ≤
          ((n₀.choose K : ℝ) * (n₀ : ℝ) ^ K) * (G : ℝ) ^ (n₀ - K) := by
      calc
        ((univ.filter fun g : Fin n₀ → Fin G => K ≤ rank (kerPartition g)).card : ℝ)
            ≤ (((powersetCard K (univ : Finset (Fin n₀))).biUnion fun R =>
                (univ : Finset (R → Fin n₀)).biUnion (matchEvent R)).card : ℝ) :=
          Nat.cast_le.mpr (Finset.card_le_card hsub)
        _ ≤ ((powersetCard K (univ : Finset (Fin n₀))).card : ℝ) *
              ((n₀ : ℝ) ^ K * (G : ℝ) ^ (n₀ - K)) := by
          apply finset_union_bound
          intro R hR
          have hRcard : R.card = K := (mem_powersetCard.mp hR).2
          have hprev_card : ((univ : Finset (R → Fin n₀)).card : ℝ) = (n₀ : ℝ) ^ K := by
            rw [card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_coe, hRcard,
              Nat.cast_pow]
          rw [← hprev_card]
          exact finset_union_bound _ _ _ fun prev _ => hmatch_card R hR prev
        _ = ((n₀.choose K : ℝ) * (n₀ : ℝ) ^ K) * (G : ℝ) ^ (n₀ - K) := by
          simp [card_powersetCard, mul_assoc]
    have hchoose : (n₀.choose K : ℝ) ≤ (n₀ : ℝ) ^ K := by
      exact_mod_cast Nat.choose_le_pow n₀ K
    have hGpos : (0 : ℝ) < (G : ℝ) := Nat.cast_pos.mpr hG
    have hGne : (G : ℝ) ≠ 0 := ne_of_gt hGpos
    have hGpow : (G : ℝ) ^ (n₀ - K) = (G : ℝ) ^ n₀ / (G : ℝ) ^ K := by
      rw [eq_div_iff (pow_ne_zero K hGne), ← pow_add, Nat.sub_add_cancel hKn]
    refine hbound.trans ?_
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, Nat.cast_pow, hGpow]
    calc
      ((n₀.choose K : ℝ) * (n₀ : ℝ) ^ K) * ((G : ℝ) ^ n₀ / (G : ℝ) ^ K)
          ≤ ((n₀ : ℝ) ^ K * (n₀ : ℝ) ^ K) * ((G : ℝ) ^ n₀ / (G : ℝ) ^ K) := by
        gcongr
      _ = (G : ℝ) ^ n₀ * ((n₀ : ℝ) ^ 2 / (G : ℝ)) ^ K := by
        rw [div_pow, ← pow_mul, two_mul, pow_add]
        ring

/-! ### Section 3: Group-table existence (`exists_good_group_schedule`) -/

/-- A group schedule assigns to each time `t`, selector `z`, and slot `s` a group name. -/
abbrev GroupSchedule (w M₀ b G : ℕ) := Fin w → Fin M₀ → Fin b → Fin G

/-- The slots at time `t` and selector `z` whose group lands in `H`. -/
def groupHits {w M₀ b G : ℕ} (grp : GroupSchedule w M₀ b G) (t : Fin w) (z : Fin M₀)
    (H : Finset (Fin G)) : Finset (Fin b) :=
  univ.filter fun s => grp t z s ∈ H

/-- Selector indices `z` at time `t` with fewer than `tau` slots landing in `H`. -/
def badGroupIndices {w M₀ b G : ℕ} (grp : GroupSchedule w M₀ b G) (t : Fin w)
    (H : Finset (Fin G)) (tau : ℝ) : Finset (Fin M₀) :=
  univ.filter fun z => ((groupHits grp t z H).card : ℝ) < tau

/-- The chronological sequence of `w * b` group names visited along a `w`-tuple `zs`. -/
def walkGroups {w M₀ b G : ℕ} (grp : GroupSchedule w M₀ b G) (zs : Fin w → Fin M₀) :
    Fin (w * b) → Fin G :=
  fun i => let p := finProdFinEquiv.symm i; grp p.1 (zs p.1) p.2

private def groupBadEvent {w M₀ G : ℕ} (b : ℕ) (t : Fin w) (H : Finset (Fin G))
    (T : Finset (Fin M₀)) (tau : ℝ) : Finset (GroupSchedule w M₀ b G) :=
  Fintype.piFinset fun t' =>
    if t' = t then
      Fintype.piFinset fun z =>
        if z ∈ T then
          univ.filter fun f : Fin b → Fin G => ((univ.filter fun s => f s ∈ H).card : ℝ) < tau
        else univ
    else univ

private theorem groupBadEvent_card {w M₀ b G a : ℕ} (hG : 0 < G) (ha : 0 < a)
    (t : Fin w) (H : Finset (Fin G)) (hH : (G : ℝ) / (2 * a) ≤ H.card)
    (T : Finset (Fin M₀)) :
    ((groupBadEvent b t H T ((b : ℝ) / (4 * a))).card : ℝ) ≤
      (Fintype.card (GroupSchedule w M₀ b G) : ℝ) *
        Real.exp (-(T.card : ℝ) * b / (16 * a)) := by
  let badSlots : Finset (Fin b → Fin G) :=
    univ.filter fun f => ((univ.filter fun s => f s ∈ H).card : ℝ) < (b : ℝ) / (4 * a)
  have hsingle : (badSlots.card : ℝ) ≤
      (Fintype.card (Fin b → Fin G) : ℝ) * Real.exp (-(b : ℝ) / (16 * a)) := by
    have hsub : badSlots ⊆
        univ.filter fun f : Fin b → Fin G =>
          ((univ.filter fun s => f s ∈ H).card : ℝ) ≤ (b : ℝ) / (4 * a) := by
      intro f hf
      exact mem_filter.mpr ⟨mem_univ _, le_of_lt (mem_filter.mp hf).2⟩
    have hmu : (b : ℝ) / (2 * a) ≤
        ∑ _s : Fin b, ((univ.filter fun g : Fin G => g ∈ H).card : ℝ) / (Fintype.card (Fin G) : ℝ) := by
      have hfilt : (univ.filter fun g : Fin G => g ∈ H) = H := by ext; simp
      rw [hfilt, sum_const, card_univ, Fintype.card_fin, Fintype.card_fin, nsmul_eq_mul]
      have hGpos : (0 : ℝ) < (G : ℝ) := Nat.cast_pos.mpr hG
      have hapos : (0 : ℝ) < (a : ℝ) := Nat.cast_pos.mpr ha
      calc
        (b : ℝ) / (2 * a) = (b : ℝ) * (((G : ℝ) / (2 * a)) / G) := by field_simp
        _ ≤ (b : ℝ) * ((H.card : ℝ) / G) := by gcongr
    have htail := binomial_lower_tail_half (ι := Fin b) (α := fun _ => Fin G)
      (fun _ => by simpa using hG) (fun _ g => g ∈ H) ((b : ℝ) / (4 * a)) ((b : ℝ) / (2 * a))
      hmu (by ring_nf; rfl)
    refine (Nat.cast_le.mpr (Finset.card_le_card hsub)).trans (htail.trans_eq ?_)
    congr 2
    ring
  rw [groupBadEvent, Fintype.card_piFinset, Nat.cast_prod]
  let rowCard : ℝ := Fintype.card (Fin M₀ → Fin b → Fin G)
  have hrow : ∀ t' : Fin w,
      ((if t' = t then
          Fintype.piFinset fun z : Fin M₀ => if z ∈ T then badSlots else univ
        else (univ : Finset (Fin M₀ → Fin b → Fin G))).card : ℝ) ≤
        rowCard * (if t' = t then Real.exp (-(T.card : ℝ) * b / (16 * a)) else 1) := by
    intro t'
    by_cases ht' : t' = t
    · simp only [ht', ↓reduceIte, Fintype.card_piFinset, Nat.cast_prod]
      calc
        ∏ z : Fin M₀, ((if z ∈ T then badSlots else univ).card : ℝ)
            ≤ ∏ z : Fin M₀, ((Fintype.card (Fin b → Fin G) : ℝ) *
                (if z ∈ T then Real.exp (-(b : ℝ) / (16 * a)) else 1)) := by
          apply prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _)
          intro z _
          by_cases hz : z ∈ T
          · simp only [hz, ↓reduceIte]; exact hsingle
          · simp [hz]
        _ = (∏ _z : Fin M₀, (Fintype.card (Fin b → Fin G) : ℝ)) *
              ∏ z : Fin M₀, (if z ∈ T then Real.exp (-(b : ℝ) / (16 * a)) else 1) :=
          prod_mul_distrib
        _ = rowCard * Real.exp (-(T.card : ℝ) * b / (16 * a)) := by
          rw [prod_const, card_univ, ← prod_filter (fun z => z ∈ T),
            show univ.filter (fun z => z ∈ T) = T by ext; simp, prod_const]
          have hrc : rowCard = (Fintype.card (Fin b → Fin G) : ℝ) ^ Fintype.card (Fin M₀) := by
            simp [rowCard]
          rw [hrc, ← Real.exp_nat_mul]
          congr 2
          ring
    · simp [ht', rowCard]
  calc
    _ ≤ ∏ t' : Fin w, (rowCard * (if t' = t then Real.exp (-(T.card : ℝ) * b / (16 * a)) else 1)) :=
      prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) fun t' _ => hrow t'
    _ = (∏ _t' : Fin w, rowCard) *
          ∏ t' : Fin w, (if t' = t then Real.exp (-(T.card : ℝ) * b / (16 * a)) else 1) :=
      prod_mul_distrib
    _ = (Fintype.card (GroupSchedule w M₀ b G) : ℝ) * Real.exp (-(T.card : ℝ) * b / (16 * a)) := by
      rw [prod_const, card_univ, prod_ite_eq', ite_eq_left (mem_univ t)]
      congr 1
      simp [rowCard, GroupSchedule]

private theorem walkRepeatEvent_card {w M₀ b G : ℕ} (hG : 0 < G) (zs : Fin w → Fin M₀) :
    ((univ.filter fun grp : GroupSchedule w M₀ b G =>
        2 * w ≤ rank (kerPartition (walkGroups grp zs))).card : ℝ) ≤
      (Fintype.card (GroupSchedule w M₀ b G) : ℝ) *
        (((w * b : ℕ) : ℝ) ^ 2 / G) ^ (2 * w) := by
  let Rest := {p : Fin w × Fin M₀ // p.2 ≠ zs p.1} → Fin b → Fin G
  let e : GroupSchedule w M₀ b G ≃ (Fin (w * b) → Fin G) × Rest :=
    { toFun := fun grp => (walkGroups grp zs, fun p s => grp p.val.1 p.val.2 s)
      invFun := fun ⟨g, r⟩ t z s =>
        if h : z = zs t then g (finProdFinEquiv (t, s)) else r ⟨(t, z), h⟩ s
      left_inv := fun grp => by
        funext t z s
        by_cases h : z = zs t
        · subst h
          simp [walkGroups]
        · simp [h]
      right_inv := fun ⟨g, r⟩ => by
        ext i
        · dsimp only [walkGroups]
          simp only [↓reduceDIte, Prod.mk.eta, Equiv.apply_symm_apply]
        · rename_i s
          simp [i.property] }
  let Sbad : Finset (Fin (w * b) → Fin G) :=
    univ.filter fun g => 2 * w ≤ rank (kerPartition g)
  have hcard_eq :
      (univ.filter fun grp : GroupSchedule w M₀ b G =>
          2 * w ≤ rank (kerPartition (walkGroups grp zs))).card =
        Sbad.card * Fintype.card Rest := by
    have hbij :
        (univ.filter fun grp : GroupSchedule w M₀ b G =>
            2 * w ≤ rank (kerPartition (walkGroups grp zs))).map e.toEmbedding =
          Sbad ×ˢ (univ : Finset Rest) := by
      ext ⟨g, r⟩
      simp only [mem_map, mem_filter, mem_univ, true_and, Equiv.toEmbedding_apply, mem_product,
        Sbad]
      constructor
      · rintro ⟨grp, hrank, hEq⟩
        have hg : walkGroups grp zs = g := congrArg Prod.fst hEq
        exact ⟨hg ▸ hrank, trivial⟩
      · rintro ⟨hrank, _⟩
        refine ⟨e.symm (g, r), ?_, e.apply_symm_apply (g, r)⟩
        have hg : walkGroups (e.symm (g, r)) zs = g := congrArg Prod.fst (e.apply_symm_apply (g, r))
        rwa [hg]
    rw [← card_map e.toEmbedding, hbij, card_product, card_univ]
  have htotal : Fintype.card (GroupSchedule w M₀ b G) =
      Fintype.card (Fin (w * b) → Fin G) * Fintype.card Rest := by
    rw [Fintype.card_congr e, Fintype.card_prod]
  rw [hcard_eq, Nat.cast_mul, htotal, Nat.cast_mul]
  have hhr := card_high_rank_functions (w * b) G (2 * w) hG
  calc
    (Sbad.card : ℝ) * (Fintype.card Rest : ℝ)
        ≤ ((Fintype.card (Fin (w * b) → Fin G) : ℝ) *
            (((w * b : ℕ) : ℝ) ^ 2 / G) ^ (2 * w)) * (Fintype.card Rest : ℝ) :=
      mul_le_mul_of_nonneg_right hhr (Nat.cast_nonneg _)
    _ = (Fintype.card (Fin (w * b) → Fin G) : ℝ) * (Fintype.card Rest : ℝ) *
          (((w * b : ℕ) : ℝ) ^ 2 / G) ^ (2 * w) := by ring

/-- Integer-threshold group-schedule existence via the union bound of Paper.typ Section 3.1. -/
theorem exists_good_group_schedule_nat (w M₀ b G a m₀ : ℕ) (hG : 0 < G) (ha : 0 < a)
    (hu : (w : ℝ) * 2 ^ G * (M₀.choose m₀ : ℝ) * Real.exp (-(m₀ : ℝ) * b / (16 * a)) +
      (M₀ : ℝ) ^ w * (((w * b : ℕ) : ℝ) ^ 2 / G) ^ (2 * w) < 1) :
    ∃ grp : GroupSchedule w M₀ b G,
      (∀ t : Fin w, ∀ H : Finset (Fin G), (G : ℝ) / (2 * a) ≤ H.card →
        (badGroupIndices grp t H ((b : ℝ) / (4 * a))).card < m₀) ∧
      (∀ zs : Fin w → Fin M₀, rank (kerPartition (walkGroups grp zs)) < 2 * w) := by
  let N : ℝ := Fintype.card (GroupSchedule w M₀ b G)
  have hN : 0 < N := by
    dsimp only [N, GroupSchedule]
    simp only [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow]
    positivity
  let heavySets : Finset (Finset (Fin G)) :=
    univ.filter fun H => (G : ℝ) / (2 * a) ≤ H.card
  let Tsets : Finset (Finset (Fin M₀)) := powersetCard m₀ (univ : Finset (Fin M₀))
  let badA : Finset (GroupSchedule w M₀ b G) :=
    (univ : Finset (Fin w)).biUnion fun t =>
      heavySets.biUnion fun H =>
        Tsets.biUnion fun T => groupBadEvent b t H T ((b : ℝ) / (4 * a))
  let badB : Finset (GroupSchedule w M₀ b G) :=
    (univ : Finset (Fin w → Fin M₀)).biUnion fun zs =>
      univ.filter fun grp => 2 * w ≤ rank (kerPartition (walkGroups grp zs))
  let bad := badA ∪ badB
  have hbadA : (badA.card : ℝ) ≤
      (w : ℝ) * 2 ^ G * (M₀.choose m₀ : ℝ) * Real.exp (-(m₀ : ℝ) * b / (16 * a)) * N := by
    have hstep1 : (badA.card : ℝ) ≤
        ((univ : Finset (Fin w)).card : ℝ) *
          ((2 : ℝ) ^ G * ((M₀.choose m₀ : ℝ) * (N * Real.exp (-(m₀ : ℝ) * b / (16 * a))))) := by
      apply finset_union_bound
      intro t _
      have hHcard : (heavySets.card : ℝ) ≤ (2 : ℝ) ^ G := by
        have hle : heavySets.card ≤ (univ : Finset (Finset (Fin G))).card :=
          Finset.card_le_card (subset_univ _)
        simp only [card_univ, Fintype.card_finset, Fintype.card_fin] at hle
        exact_mod_cast hle
      refine le_trans ?_ (mul_le_mul_of_nonneg_right hHcard (by positivity))
      apply finset_union_bound
      intro H hH
      have hHge : (G : ℝ) / (2 * a) ≤ H.card := (mem_filter.mp hH).2
      have hTcard : (Tsets.card : ℝ) = (M₀.choose m₀ : ℝ) := by
        simp [Tsets, card_powersetCard]
      rw [← hTcard]
      apply finset_union_bound
      intro T hT
      have hTc : T.card = m₀ := (mem_powersetCard.mp hT).2
      rw [← hTc]
      exact groupBadEvent_card hG ha t H hHge T
    refine hstep1.trans_eq ?_
    simp only [card_univ, Fintype.card_fin]
    ring
  have hbadB : (badB.card : ℝ) ≤
      (M₀ : ℝ) ^ w * (((w * b : ℕ) : ℝ) ^ 2 / G) ^ (2 * w) * N := by
    have hstep : (badB.card : ℝ) ≤
        ((univ : Finset (Fin w → Fin M₀)).card : ℝ) *
          (N * (((w * b : ℕ) : ℝ) ^ 2 / G) ^ (2 * w)) := by
      apply finset_union_bound
      intro zs _
      exact walkRepeatEvent_card hG zs
    refine hstep.trans_eq ?_
    simp only [card_univ, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow]
    ring
  have hsmall : bad.card < (univ : Finset (GroupSchedule w M₀ b G)).card := by
    rw [card_univ, ← Nat.cast_lt (α := ℝ)]
    calc
      (bad.card : ℝ) ≤ (badA.card : ℝ) + (badB.card : ℝ) := by
        exact_mod_cast Finset.card_union_le badA badB
      _ ≤ (w : ℝ) * 2 ^ G * (M₀.choose m₀ : ℝ) * Real.exp (-(m₀ : ℝ) * b / (16 * a)) * N +
          (M₀ : ℝ) ^ w * (((w * b : ℕ) : ℝ) ^ 2 / G) ^ (2 * w) * N := add_le_add hbadA hbadB
      _ = ((w : ℝ) * 2 ^ G * (M₀.choose m₀ : ℝ) * Real.exp (-(m₀ : ℝ) * b / (16 * a)) +
          (M₀ : ℝ) ^ w * (((w * b : ℕ) : ℝ) ^ 2 / G) ^ (2 * w)) * N := by ring
      _ < 1 * N := mul_lt_mul_of_pos_right hu hN
      _ = N := one_mul N
  obtain ⟨grp, _, hgrp⟩ := exists_mem_notMem_of_card_lt_card hsmall
  refine ⟨grp, ?_, ?_⟩
  · intro t H hH
    by_contra! hmany
    obtain ⟨T, hT⟩ := powersetCard_nonempty.mpr hmany
    obtain ⟨hTsub, hTcard⟩ := mem_powersetCard.mp hT
    apply hgrp
    apply mem_union_left
    refine mem_biUnion.mpr ⟨t, mem_univ _, ?_⟩
    refine mem_biUnion.mpr ⟨H, mem_filter.mpr ⟨mem_univ _, hH⟩, ?_⟩
    refine mem_biUnion.mpr ⟨T, mem_powersetCard.mpr ⟨subset_univ _, hTcard⟩, ?_⟩
    rw [groupBadEvent, Fintype.mem_piFinset]
    intro t'
    by_cases ht' : t' = t
    · subst ht'
      simp only [↓reduceIte, Fintype.mem_piFinset]
      intro z
      by_cases hz : z ∈ T
      · simp only [hz, ↓reduceIte, mem_filter, mem_univ, true_and]
        exact (mem_filter.mp (hTsub hz)).2
      · simp [hz]
    · simp [ht']
  · intro zs
    by_contra! hrank
    apply hgrp
    apply mem_union_right
    exact mem_biUnion.mpr ⟨zs, mem_univ _, mem_filter.mpr ⟨mem_univ _, hrank⟩⟩

/-- Real-rate group-schedule existence: at most `δ * M₀ / 2` bad indices per `(t, H)` and
fewer than `2 * w` repeated group names along every walk `zs`. -/
theorem exists_good_group_schedule (w M₀ b G a : ℕ) (δ : ℝ)
    (hG : 0 < G) (ha : 0 < a) (hδ : 0 ≤ δ)
    (hu : let m₀ := ⌊δ * M₀ / 2⌋₊ + 1
      (w : ℝ) * 2 ^ G * (M₀.choose m₀ : ℝ) * Real.exp (-(m₀ : ℝ) * b / (16 * a)) +
        (M₀ : ℝ) ^ w * (((w * b : ℕ) : ℝ) ^ 2 / G) ^ (2 * w) < 1) :
    ∃ grp : GroupSchedule w M₀ b G,
      (∀ t : Fin w, ∀ H : Finset (Fin G), (G : ℝ) / (2 * a) ≤ H.card →
        ((badGroupIndices grp t H ((b : ℝ) / (4 * a))).card : ℝ) ≤ δ * M₀ / 2) ∧
      (∀ zs : Fin w → Fin M₀, rank (kerPartition (walkGroups grp zs)) < 2 * w) := by
  obtain ⟨grp, hA, hB⟩ := exists_good_group_schedule_nat w M₀ b G a (⌊δ * M₀ / 2⌋₊ + 1) hG ha hu
  refine ⟨grp, fun t H hH => ?_, hB⟩
  have hlt := hA t H hH
  have hle : (badGroupIndices grp t H ((b : ℝ) / (4 * a))).card ≤ ⌊δ * M₀ / 2⌋₊ :=
    Nat.lt_succ_iff.mp hlt
  exact (Nat.le_floor_iff (by positivity)).mp hle

/-! ### Section 4: Column/mask-table existence (`exists_good_slot_schedule`) -/

/-- A slot schedule assigns to each time `t`, selector pair `(z, y)`, and slot `s`
a column index and `h`-bit mask. -/
abbrev SlotSchedule (w M₀ M₁ b L h : ℕ) :=
  Fin w → Fin M₀ → Fin M₁ → Fin b → ColumnChoice L h

instance instFintypeSlotSchedule (w M₀ M₁ b L h : ℕ) : Fintype (SlotSchedule w M₀ M₁ b L h) :=
  Pi.instFintype

/-- The marked columns in group `g`. -/
def groupMarks {G L : ℕ} (S : ColumnMarks G L) (g : Fin G) : Finset (Fin L) :=
  univ.filter fun l => (g, l) ∈ S

/-- Groups containing at least `L / (2a)` marked columns. -/
def heavyGroups {G L : ℕ} (S : ColumnMarks G L) (a : ℕ) : Finset (Fin G) :=
  univ.filter fun g => (L : ℝ) / (2 * a) ≤ (groupMarks S g).card

/-- Counting cells: if `|S| ≥ G * L / a`, at least `G / (2a)` groups have `≥ L / (2a)` marks. -/
theorem card_heavyGroups_ge {G L a : ℕ} (S : ColumnMarks G L)
    (hL : 0 < L) (ha : 0 < a) (hd : G * L ≤ a * S.card) :
    (G : ℝ) / (2 * a) ≤ (heavyGroups S a).card := by
  have hLpos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL
  have hapos : (0 : ℝ) < (a : ℝ) := Nat.cast_pos.mpr ha
  have hsum_eq : (∑ g : Fin G, ((groupMarks S g).card : ℝ)) = (S.card : ℝ) := by
    simp only [groupMarks, ← sum_boole]
    rw [← Fintype.sum_prod_type (fun p : Fin G × Fin L => if p ∈ S then (1 : ℝ) else 0), sum_boole]
    simp
  have hsplit : (S.card : ℝ) =
      (∑ g ∈ heavyGroups S a, ((groupMarks S g).card : ℝ)) +
      (∑ g ∈ (heavyGroups S a)ᶜ, ((groupMarks S g).card : ℝ)) := by
    rw [← hsum_eq, sum_add_sum_compl]
  have hheavy : (∑ g ∈ heavyGroups S a, ((groupMarks S g).card : ℝ)) ≤
      ((heavyGroups S a).card : ℝ) * (L : ℝ) := by
    calc
      ∑ g ∈ heavyGroups S a, ((groupMarks S g).card : ℝ)
          ≤ ∑ _g ∈ heavyGroups S a, (L : ℝ) := by
        refine sum_le_sum fun g _ => ?_
        have hle : (groupMarks S g).card ≤ (univ : Finset (Fin L)).card :=
          Finset.card_le_card (subset_univ _)
        simpa using (Nat.cast_le (α := ℝ)).mpr hle
      _ = ((heavyGroups S a).card : ℝ) * (L : ℝ) := by rw [sum_const, nsmul_eq_mul]
  have hlight : (∑ g ∈ (heavyGroups S a)ᶜ, ((groupMarks S g).card : ℝ)) ≤
      (G : ℝ) * ((L : ℝ) / (2 * a)) := by
    calc
      ∑ g ∈ (heavyGroups S a)ᶜ, ((groupMarks S g).card : ℝ)
          ≤ ∑ _g ∈ (heavyGroups S a)ᶜ, ((L : ℝ) / (2 * a)) := by
        refine sum_le_sum fun g hg => ?_
        have hnot : ¬ ((L : ℝ) / (2 * a) ≤ (groupMarks S g).card) := by
          simpa [heavyGroups] using hg
        linarith
      _ = (((heavyGroups S a)ᶜ).card : ℝ) * ((L : ℝ) / (2 * a)) := by rw [sum_const, nsmul_eq_mul]
      _ ≤ (G : ℝ) * ((L : ℝ) / (2 * a)) := by
        have hle : ((heavyGroups S a)ᶜ).card ≤ (univ : Finset (Fin G)).card :=
          Finset.card_le_card (subset_univ _)
        have hle' : (((heavyGroups S a)ᶜ).card : ℝ) ≤ (G : ℝ) := by simpa using hle
        exact mul_le_mul_of_nonneg_right hle' (by positivity)
  have hd' : (G : ℝ) * L / a ≤ (S.card : ℝ) := by
    rw [div_le_iff₀ hapos]
    have : (G : ℝ) * L ≤ (a : ℝ) * S.card := by exact_mod_cast hd
    linarith
  have hineq : (G : ℝ) * L / (2 * a) ≤ ((heavyGroups S a).card : ℝ) * L := by
    have : (G : ℝ) * L / a - (G : ℝ) * ((L : ℝ) / (2 * a)) = (G : ℝ) * L / (2 * a) := by
      field_simp
      ring
    linarith
  have hdiv := (div_le_iff₀ hLpos).mpr hineq
  refine le_trans ?_ hdiv
  field_simp
  rfl

/-- The slots at `(t, z, y)` that hit the marked cells `(S, lbl)`. -/
def slotHits {w M₀ M₁ b G L h : ℕ} (grp : GroupSchedule w M₀ b G)
    (slot : SlotSchedule w M₀ M₁ b L h) (t : Fin w) (S : ColumnMarks G L)
    (lbl : S → ColumnLabel h) (z : Fin M₀) (y : Fin M₁) : Finset (Fin b) :=
  univ.filter fun s => ¬ columnPass S lbl (grp t z s) (slot t z y s)

/-- Selector pairs `(z, y)` at time `t` with at most `a` hitting slots. -/
def badSlotPairs {w M₀ M₁ b G L h : ℕ} (grp : GroupSchedule w M₀ b G)
    (slot : SlotSchedule w M₀ M₁ b L h) (t : Fin w) (S : ColumnMarks G L)
    (lbl : S → ColumnLabel h) (a : ℕ) : Finset (Fin M₀ × Fin M₁) :=
  univ.filter fun zy => (slotHits grp slot t S lbl zy.1 zy.2).card ≤ a

private theorem columnHit_card {G L h : ℕ} (S : ColumnMarks G L) (lbl : S → ColumnLabel h)
    (g : Fin G) :
    ((univ.filter fun c : ColumnChoice L h => ¬ columnPass S lbl g c).card : ℝ) =
      ((groupMarks S g).card : ℝ) * ((2 : ℝ) ^ h / 2) := by
  have hcol (l : Fin L) :
      (∑ m : ColumnWord h, if ¬ columnPass S lbl g (l, m) then (1 : ℝ) else 0) =
        (if (g, l) ∈ S then (1 : ℝ) else 0) * ((2 : ℝ) ^ h / 2) := by
    by_cases p : (g, l) ∈ S
    · simp only [columnPass, dite_eq_left p, ite_eq_left p, one_mul]
      have hfair := columnSign_fair (lbl ⟨(g, l), p⟩)
      have hsplit :
          (∑ m : ColumnWord h, if columnSign (lbl ⟨(g, l), p⟩).val m = 1 then (1 : ℝ) else 0) +
          (∑ m : ColumnWord h, if ¬ columnSign (lbl ⟨(g, l), p⟩).val m = 1 then (1 : ℝ) else 0) =
          (2 : ℝ) ^ h := by
        rw [← sum_add_distrib]
        have h1 : ∀ m : ColumnWord h,
            (if columnSign (lbl ⟨(g, l), p⟩).val m = 1 then (1 : ℝ) else 0) +
            (if ¬ columnSign (lbl ⟨(g, l), p⟩).val m = 1 then (1 : ℝ) else 0) = 1 := by
          intro m; by_cases hm : columnSign (lbl ⟨(g, l), p⟩).val m = 1 <;> simp [hm]
        simp_rw [h1]
        simp [ColumnWord]
      linarith
    · simp [columnPass, p]
  rw [← sum_boole, Fintype.sum_prod_type]
  simp_rw [hcol]
  rw [← sum_mul, sum_boole]
  rfl

private theorem good_z_slot_tail {w M₀ b G L h a : ℕ}
    (grp : GroupSchedule w M₀ b G) (hL : 0 < L) (ha : 0 < a)
    (t : Fin w) (S : ColumnMarks G L) (lbl : S → ColumnLabel h) (z : Fin M₀)
    (hz : (b : ℝ) / (4 * a) ≤ (groupHits grp t z (heavyGroups S a)).card) :
    ((univ.filter fun f : Fin b → ColumnChoice L h =>
        (univ.filter fun s => ¬ columnPass S lbl (grp t z s) (f s)).card ≤ a).card : ℝ) ≤
      (Fintype.card (Fin b → ColumnChoice L h) : ℝ) *
        Real.exp ((a : ℝ) - 3 * (b : ℝ) / (80 * (a : ℝ) ^ 2)) := by
  have hLpos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL
  have hapos : (0 : ℝ) < (a : ℝ) := Nat.cast_pos.mpr ha
  have hcard_pos : 0 < Fintype.card (ColumnChoice L h) := by
    simp only [ColumnChoice, ColumnWord, Fintype.card_prod, Fintype.card_fun,
      Fintype.card_bool, Fintype.card_fin]
    positivity
  have hmu : (b : ℝ) / (16 * (a : ℝ) ^ 2) ≤
      ∑ s : Fin b,
        ((univ.filter fun c : ColumnChoice L h => ¬ columnPass S lbl (grp t z s) c).card : ℝ) /
          (Fintype.card (ColumnChoice L h) : ℝ) := by
    have hprob (s : Fin b) :
        ((univ.filter fun c : ColumnChoice L h => ¬ columnPass S lbl (grp t z s) c).card : ℝ) /
            (Fintype.card (ColumnChoice L h) : ℝ) =
          ((groupMarks S (grp t z s)).card : ℝ) / (2 * L) := by
      rw [columnHit_card]
      simp only [ColumnChoice, ColumnWord, Fintype.card_prod, Fintype.card_fun,
        Fintype.card_bool, Fintype.card_fin, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
      have h2 : (2 : ℝ) ^ h ≠ 0 := by positivity
      field_simp
    simp_rw [hprob]
    calc
      (b : ℝ) / (16 * (a : ℝ) ^ 2)
          = ((b : ℝ) / (4 * a)) * (1 / (4 * a)) := by ring
      _ ≤ ((groupHits grp t z (heavyGroups S a)).card : ℝ) * (1 / (4 * a)) :=
        mul_le_mul_of_nonneg_right hz (by positivity)
      _ = ∑ _s ∈ groupHits grp t z (heavyGroups S a), (1 / (4 * (a : ℝ))) := by
        rw [sum_const, nsmul_eq_mul]
      _ ≤ ∑ s ∈ groupHits grp t z (heavyGroups S a),
            ((groupMarks S (grp t z s)).card : ℝ) / (2 * L) := by
        refine sum_le_sum fun s hs => ?_
        have hmem : grp t z s ∈ heavyGroups S a := (mem_filter.mp hs).2
        have hge : (L : ℝ) / (2 * a) ≤ (groupMarks S (grp t z s)).card := (mem_filter.mp hmem).2
        calc
          1 / (4 * (a : ℝ)) = ((L : ℝ) / (2 * a)) / (2 * L) := by field_simp; ring
          _ ≤ ((groupMarks S (grp t z s)).card : ℝ) / (2 * L) := by gcongr
      _ ≤ ∑ s : Fin b, ((groupMarks S (grp t z s)).card : ℝ) / (2 * L) :=
        sum_le_univ_sum_of_nonneg fun _ => by positivity
  have htail := binomial_lower_tail_one (ι := Fin b) (α := fun _ => ColumnChoice L h)
    (fun _ => hcard_pos) (fun s c => ¬ columnPass S lbl (grp t z s) c)
    (a : ℝ) ((b : ℝ) / (16 * (a : ℝ) ^ 2)) hmu
  have heq_filt :
      (univ.filter fun f : Fin b → ColumnChoice L h =>
          (univ.filter fun s => ¬ columnPass S lbl (grp t z s) (f s)).card ≤ a) =
        univ.filter fun f : Fin b → ColumnChoice L h =>
          ((univ.filter fun s => ¬ columnPass S lbl (grp t z s) (f s)).card : ℝ) ≤ (a : ℝ) := by
    ext f
    simp only [mem_filter, mem_univ, true_and, Nat.cast_le]
  rw [heq_filt]
  refine htail.trans_eq ?_
  congr 2
  ring

private def slotBadEvent {w M₀ M₁ b G L h : ℕ} (grp : GroupSchedule w M₀ b G)
    (t : Fin w) (S : ColumnMarks G L) (lbl : S → ColumnLabel h) (a : ℕ)
    (T : Finset (Fin M₀ × Fin M₁)) : Finset (SlotSchedule w M₀ M₁ b L h) :=
  Fintype.piFinset fun t' =>
    if t' = t then
      Fintype.piFinset fun z =>
        Fintype.piFinset fun y =>
          if (z, y) ∈ T then
            univ.filter fun f : Fin b → ColumnChoice L h =>
              (univ.filter fun s => ¬ columnPass S lbl (grp t z s) (f s)).card ≤ a
          else univ
    else univ

private theorem slotBadEvent_card {w M₀ M₁ b G L h a : ℕ}
    (grp : GroupSchedule w M₀ b G) (hL : 0 < L) (ha : 0 < a)
    (t : Fin w) (S : ColumnMarks G L) (lbl : S → ColumnLabel h)
    (T : Finset (Fin M₀ × Fin M₁))
    (hT : ∀ zy ∈ T, (b : ℝ) / (4 * a) ≤ (groupHits grp t zy.1 (heavyGroups S a)).card) :
    ((slotBadEvent grp t S lbl a T).card : ℝ) ≤
      (Fintype.card (SlotSchedule w M₀ M₁ b L h) : ℝ) *
        Real.exp ((T.card : ℝ) * ((a : ℝ) - 3 * (b : ℝ) / (80 * (a : ℝ) ^ 2))) := by
  let q : ℝ := Real.exp ((a : ℝ) - 3 * (b : ℝ) / (80 * (a : ℝ) ^ 2))
  let cellCard : ℝ := Fintype.card (Fin b → ColumnChoice L h)
  let timeCard : ℝ := Fintype.card (Fin M₀ → Fin M₁ → Fin b → ColumnChoice L h)
  rw [slotBadEvent, Fintype.card_piFinset, Nat.cast_prod]
  have htime : ∀ t' : Fin w,
      ((if t' = t then
          Fintype.piFinset fun z : Fin M₀ =>
            Fintype.piFinset fun y : Fin M₁ =>
              if (z, y) ∈ T then
                univ.filter fun f : Fin b → ColumnChoice L h =>
                  (univ.filter fun s => ¬ columnPass S lbl (grp t z s) (f s)).card ≤ a
              else univ
        else (univ : Finset (Fin M₀ → Fin M₁ → Fin b → ColumnChoice L h))).card : ℝ) ≤
        timeCard * (if t' = t then q ^ T.card else 1) := by
    intro t'
    by_cases ht' : t' = t
    · simp only [ht', ↓reduceIte, Fintype.card_piFinset, Nat.cast_prod]
      calc
        ∏ z : Fin M₀, ∏ y : Fin M₁,
            ((if (z, y) ∈ T then
                univ.filter fun f : Fin b → ColumnChoice L h =>
                  (univ.filter fun s => ¬ columnPass S lbl (grp t z s) (f s)).card ≤ a
              else univ).card : ℝ)
            ≤ ∏ z : Fin M₀, ∏ y : Fin M₁, (cellCard * (if (z, y) ∈ T then q else 1)) := by
          refine prod_le_prod₀ (fun _ _ => prod_nonneg fun _ _ => Nat.cast_nonneg _) fun z _ => ?_
          refine prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) fun y _ => ?_
          by_cases hzy : (z, y) ∈ T
          · simp only [hzy, ↓reduceIte]
            exact good_z_slot_tail grp hL ha t S lbl z (hT (z, y) hzy)
          · simp [hzy, cellCard]
        _ = ∏ zy : Fin M₀ × Fin M₁, (cellCard * (if zy ∈ T then q else 1)) := by
          rw [Fintype.prod_prod_type]
        _ = (∏ _zy : Fin M₀ × Fin M₁, cellCard) * ∏ zy : Fin M₀ × Fin M₁, (if zy ∈ T then q else 1) :=
          prod_mul_distrib
        _ = timeCard * q ^ T.card := by
          rw [prod_const, card_univ, ← prod_filter (fun zy => zy ∈ T),
            show univ.filter (fun zy => zy ∈ T) = T by ext; simp, prod_const]
          congr 1
          simp only [timeCard, cellCard, Fintype.card_fun, Fintype.card_prod, Nat.cast_pow,
            ← pow_mul]
          congr 1
          ring
    · simp [ht', timeCard]
  calc
    _ ≤ ∏ t' : Fin w, (timeCard * (if t' = t then q ^ T.card else 1)) :=
      prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) fun t' _ => htime t'
    _ = (∏ _t' : Fin w, timeCard) * ∏ t' : Fin w, (if t' = t then q ^ T.card else 1) :=
      prod_mul_distrib
    _ = (Fintype.card (SlotSchedule w M₀ M₁ b L h) : ℝ) *
          Real.exp ((T.card : ℝ) * ((a : ℝ) - 3 * (b : ℝ) / (80 * (a : ℝ) ^ 2))) := by
      rw [prod_const, card_univ, prod_ite_eq', ite_eq_left (mem_univ t)]
      congr 1
      · simp [timeCard, SlotSchedule]
      · dsimp only [q]
        rw [← Real.exp_nat_mul]

/-- Column/mask-table existence given a good group table `grp` (Paper.typ Section 3.1):
for every time `t` and every marking of `d` cells by nonzero `h`-bit vectors, at most
`δ * M₀ * M₁` selector pairs `(z, y)` have `≤ a` hitting slots. -/
theorem exists_good_slot_schedule (w M₀ M₁ b G L h d a : ℕ) (δ : ℝ)
    (grp : GroupSchedule w M₀ b G)
    (hL : 0 < L) (ha : 0 < a) (hδ : 0 ≤ δ) (hd : G * L ≤ a * d)
    (hgrp : ∀ t : Fin w, ∀ H : Finset (Fin G), (G : ℝ) / (2 * a) ≤ H.card →
      ((badGroupIndices grp t H ((b : ℝ) / (4 * a))).card : ℝ) ≤ δ * M₀ / 2)
    (hu : let m₁ := ⌊δ * M₀ * M₁ / 2⌋₊ + 1
      (w : ℝ) * ((G * L).choose d : ℝ) * (2 : ℝ) ^ (h * d) * ((M₀ * M₁).choose m₁ : ℝ) *
        Real.exp ((m₁ : ℝ) * ((a : ℝ) - 3 * (b : ℝ) / (80 * (a : ℝ) ^ 2))) < 1) :
    ∃ slot : SlotSchedule w M₀ M₁ b L h,
      ∀ t : Fin w, ∀ S : ColumnMarks G L, S.card = d → ∀ lbl : S → ColumnLabel h,
        ((badSlotPairs grp slot t S lbl a).card : ℝ) ≤ δ * M₀ * M₁ := by
  let m₁ : ℕ := ⌊δ * M₀ * M₁ / 2⌋₊ + 1
  let N : ℝ := Fintype.card (SlotSchedule w M₀ M₁ b L h)
  have hN : 0 < N := by
    dsimp only [N, SlotSchedule, ColumnChoice, ColumnWord]
    simp only [Fintype.card_fun, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin,
      Nat.cast_pow, Nat.cast_mul, Nat.cast_ofNat]
    positivity
  let Msets : Finset (ColumnMarks G L) := powersetCard d (univ : ColumnMarks G L)
  let goodPairs (t : Fin w) (S : ColumnMarks G L) : Finset (Fin M₀ × Fin M₁) :=
    univ.filter fun zy => zy.1 ∉ badGroupIndices grp t (heavyGroups S a) ((b : ℝ) / (4 * a))
  let bad : Finset (SlotSchedule w M₀ M₁ b L h) :=
    (univ : Finset (Fin w)).biUnion fun t =>
      Msets.biUnion fun S =>
        (univ : Finset (S → ColumnLabel h)).biUnion fun lbl =>
          (powersetCard m₁ (goodPairs t S)).biUnion fun T =>
            slotBadEvent grp t S lbl a T
  let tail : ℝ := Real.exp ((m₁ : ℝ) * ((a : ℝ) - 3 * (b : ℝ) / (80 * (a : ℝ) ^ 2)))
  have hbad : (bad.card : ℝ) ≤
      (w : ℝ) * ((G * L).choose d : ℝ) * (2 : ℝ) ^ (h * d) * ((M₀ * M₁).choose m₁ : ℝ) *
        tail * N := by
    have hstep : (bad.card : ℝ) ≤
        ((univ : Finset (Fin w)).card : ℝ) *
          (((G * L).choose d : ℝ) * ((2 : ℝ) ^ (h * d) *
            (((M₀ * M₁).choose m₁ : ℝ) * (N * tail)))) := by
      apply finset_union_bound
      intro t _
      have hMcard : (Msets.card : ℝ) = ((G * L).choose d : ℝ) := by
        simp [Msets, card_powersetCard]
      rw [← hMcard]
      apply finset_union_bound
      intro S hS
      have hScard : S.card = d := (mem_powersetCard.mp hS).2
      have hlbl_card : ((univ : Finset (S → ColumnLabel h)).card : ℝ) ≤ (2 : ℝ) ^ (h * d) := by
        rw [card_univ, Fintype.card_fun, Fintype.card_coe, hScard, pow_mul, Nat.cast_pow]
        apply pow_le_pow_left₀ (Nat.cast_nonneg _)
        have ht : Fintype.card (ColumnLabel h) ≤ Fintype.card (ColumnWord h) :=
          Fintype.card_subtype_le _
        simp only [ColumnWord, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at ht
        exact_mod_cast ht
      refine le_trans ?_ (mul_le_mul_of_nonneg_right hlbl_card (by positivity))
      apply finset_union_bound
      intro lbl _
      have hTcard : ((powersetCard m₁ (goodPairs t S)).card : ℝ) ≤ ((M₀ * M₁).choose m₁ : ℝ) := by
        have hle : (powersetCard m₁ (goodPairs t S)).card ≤
            (powersetCard m₁ (univ : Finset (Fin M₀ × Fin M₁))).card :=
          Finset.card_le_card (powersetCard_mono (subset_univ _))
        have huni : (powersetCard m₁ (univ : Finset (Fin M₀ × Fin M₁))).card =
            (M₀ * M₁).choose m₁ := by
          simp [card_powersetCard]
        rw [huni] at hle
        exact_mod_cast hle
      refine le_trans ?_ (mul_le_mul_of_nonneg_right hTcard (by positivity))
      apply finset_union_bound
      intro T hT
      obtain ⟨hTsub, hTlen⟩ := mem_powersetCard.mp hT
      have hgood : ∀ zy ∈ T, (b : ℝ) / (4 * a) ≤ (groupHits grp t zy.1 (heavyGroups S a)).card := by
        intro zy hzy
        have hnot := (mem_filter.mp (hTsub hzy)).2
        simpa [badGroupIndices] using hnot
      dsimp only [tail, N]
      rw [← hTlen]
      exact slotBadEvent_card grp hL ha t S lbl T hgood
    refine hstep.trans_eq ?_
    simp only [card_univ, Fintype.card_fin]
    ring
  have hsmall : bad.card < (univ : Finset (SlotSchedule w M₀ M₁ b L h)).card := by
    rw [card_univ, ← Nat.cast_lt (α := ℝ)]
    refine hbad.trans_lt ?_
    calc
      (w : ℝ) * ((G * L).choose d : ℝ) * (2 : ℝ) ^ (h * d) * ((M₀ * M₁).choose m₁ : ℝ) *
          tail * N
          < 1 * N := mul_lt_mul_of_pos_right hu hN
      _ = N := one_mul N
  obtain ⟨slot, _, hslot⟩ := exists_mem_notMem_of_card_lt_card hsmall
  refine ⟨slot, fun t S hS lbl => ?_⟩
  by_contra! hgt
  let Bz := badGroupIndices grp t (heavyGroups S a) ((b : ℝ) / (4 * a))
  have hheavy : (G : ℝ) / (2 * a) ≤ (heavyGroups S a).card :=
    card_heavyGroups_ge S hL ha (hS ▸ hd)
  have hBz : (Bz.card : ℝ) ≤ δ * M₀ / 2 := hgrp t (heavyGroups S a) hheavy
  let badOnGood := badSlotPairs grp slot t S lbl a ∩ goodPairs t S
  have hcov : badSlotPairs grp slot t S lbl a ⊆
      (Bz ×ˢ (univ : Finset (Fin M₁))) ∪ badOnGood := by
    intro zy hzy
    by_cases hz : zy.1 ∈ Bz
    · exact mem_union_left _ (mem_product.mpr ⟨hz, mem_univ _⟩)
    · exact mem_union_right _ (mem_inter.mpr ⟨hzy, mem_filter.mpr ⟨mem_univ _, hz⟩⟩)
  have hcard_le : ((badSlotPairs grp slot t S lbl a).card : ℝ) ≤
      (Bz.card : ℝ) * M₁ + (badOnGood.card : ℝ) := by
    have h1 : (badSlotPairs grp slot t S lbl a).card ≤
        (Bz ×ˢ (univ : Finset (Fin M₁))).card + badOnGood.card :=
      (Finset.card_le_card hcov).trans (Finset.card_union_le _ _)
    simp only [card_product, card_univ, Fintype.card_fin] at h1
    exact_mod_cast h1
  have hgood_gt : δ * M₀ * M₁ / 2 < (badOnGood.card : ℝ) := by
    have hBzM₁ : (Bz.card : ℝ) * M₁ ≤ δ * M₀ * M₁ / 2 := by
      have := mul_le_mul_of_nonneg_right hBz (Nat.cast_nonneg M₁)
      linarith
    linarith
  have hm₁_le : m₁ ≤ badOnGood.card := by
    have hfloor : ⌊δ * M₀ * M₁ / 2⌋₊ < badOnGood.card := by
      rw [← Nat.cast_lt (α := ℝ)]
      exact (Nat.floor_le (by positivity)).trans_lt hgood_gt
    exact Nat.succ_le_of_lt hfloor
  obtain ⟨T, hT⟩ := powersetCard_nonempty.mpr hm₁_le
  obtain ⟨hTsub, hTcard⟩ := mem_powersetCard.mp hT
  apply hslot
  refine mem_biUnion.mpr ⟨t, mem_univ _, ?_⟩
  refine mem_biUnion.mpr ⟨S, mem_powersetCard.mpr ⟨subset_univ _, hS⟩, ?_⟩
  refine mem_biUnion.mpr ⟨lbl, mem_univ _, ?_⟩
  refine mem_biUnion.mpr ⟨T, mem_powersetCard.mpr
    ⟨hTsub.trans inter_subset_right, hTcard⟩, ?_⟩
  rw [slotBadEvent, Fintype.mem_piFinset]
  intro t'
  by_cases ht' : t' = t
  · subst ht'
    simp only [↓reduceIte, Fintype.mem_piFinset]
    intro z y
    by_cases hzy : (z, y) ∈ T
    · simp only [hzy, ↓reduceIte, mem_filter, mem_univ, true_and]
      exact (mem_filter.mp (inter_subset_left (hTsub hzy))).2
    · simp [hzy]
  · simp [ht']

#check exists_good_group_schedule
#print axioms exists_good_group_schedule
#check exists_good_slot_schedule
#print axioms exists_good_slot_schedule

end
end AdaptiveMCSP
