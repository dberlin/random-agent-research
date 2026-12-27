module

public import Thm8_Cyl
public import Thm8_Hit

/-!
# Theorem 8: the mask sample space

`maskSpace b B ℓ m` is the uniform space of masks of the paper: choose `m` of the `B` rows
and an `ℓ`-subset of free bits in every row. Its members are exact masks with `m` free rows.
Fixing any `m` rows and avoiding, in each, all the bits a read pattern touches, exhibits a
subfamily of masks that miss the pattern; this is the counting form of "a uniform mask on
`m` rows chooses precisely these rows with probability at least `2^{-B}`, and in each,
avoiding all reads has probability `binom(b q_i, ℓ)/binom(b, ℓ)`".
-/

set_option autoImplicit false

@[expose] public section

namespace SelectiveLookup

namespace ReadPrice

open Finset Real
open scoped Classical BigOperators

noncomputable section

variable {b B : ℕ}

/-- The bits of row `i` that the pattern `P` reads. -/
def rowReads (P : Finset (Pos b B)) (i : Fin B) : Finset (Fin b) :=
  univ.filter fun j => (i, j) ∈ P

/-- The number of bits of row `i` that `P` leaves unread. -/
def rowUnread (P : Finset (Pos b B)) (i : Fin B) : ℕ := b - (rowReads P i).card

theorem rowUnread_eq (P : Finset (Pos b B)) (i : Fin B) :
    rowUnread P i = (univ \ rowReads P i).card := by
  rw [rowUnread, Finset.card_univ_sdiff]
  simp

/-- Masks with exactly `m` free rows and exactly `ℓ` free bits in every row. -/
def maskSpace (b B ℓ m : ℕ) : Finset (Mask b B) :=
  (powersetCard m (univ : Finset (Fin B))) ×ˢ
    Fintype.piFinset fun _ : Fin B => powersetCard ℓ (univ : Finset (Fin b))

theorem mem_maskSpace {ℓ m : ℕ} {ω : Mask b B} :
    ω ∈ maskSpace b B ℓ m ↔ ω.1.card = m ∧ ∀ i, (ω.2 i).card = ℓ := by
  rw [maskSpace, mem_product]
  simp [Fintype.mem_piFinset]

theorem maskSpace_exact {ℓ m : ℕ} {ω : Mask b B} (hω : ω ∈ maskSpace b B ℓ m) :
    ω.Exact ℓ ∧ ω.1.card = m := by
  rw [mem_maskSpace] at hω
  exact ⟨fun i _ => hω.2 i, hω.1⟩

theorem maskSpace_card (ℓ m : ℕ) :
    (maskSpace b B ℓ m).card = B.choose m * (b.choose ℓ) ^ B := by
  rw [maskSpace, card_product, card_powersetCard, Fintype.card_piFinset]
  simp [card_powersetCard]

/-- Masks of `maskSpace` that miss every bit the pattern reads. -/
def maskAvoid (ℓ m : ℕ) (P : Finset (Pos b B)) : Finset (Mask b B) :=
  (maskSpace b B ℓ m).filter fun ω => ∀ p ∈ P, ¬ ω.free p

theorem maskAvoid_card_ge (ℓ m : ℕ) (P : Finset (Pos b B)) {G : Finset (Fin B)}
    (hG : G.card = m) :
    (∏ i ∈ G, (rowUnread P i).choose ℓ) * (b.choose ℓ) ^ (B - m) ≤ (maskAvoid ℓ m P).card := by
  classical
  set T : Fin B → Finset (Fin b) :=
    fun i => if i ∈ G then univ \ rowReads P i else univ with hT
  have hTG : ∀ i ∈ G, T i = univ \ rowReads P i := by
    intro i hi
    simp [hT, hi]
  have hTcard : ∀ i, (T i).card = if i ∈ G then rowUnread P i else b := by
    intro i
    simp only [hT]
    split_ifs with hi
    · exact (rowUnread_eq P i).symm
    · simp
  set S : Finset (Mask b B) :=
    ({G} : Finset (Finset (Fin B))) ×ˢ Fintype.piFinset (fun i => powersetCard ℓ (T i)) with hS
  have hsub : S ⊆ maskAvoid ℓ m P := by
    intro ω hω
    rw [hS, mem_product, Fintype.mem_piFinset] at hω
    obtain ⟨h1, h2⟩ := hω
    rw [mem_singleton] at h1
    have hcard : ∀ i, (ω.2 i).card = ℓ := fun i => (mem_powersetCard.mp (h2 i)).2
    refine mem_filter.mpr ⟨mem_maskSpace.mpr ⟨by rw [h1]; exact hG, hcard⟩, ?_⟩
    rintro ⟨i, j⟩ hp hfree
    obtain ⟨hi, hj⟩ := hfree
    rw [h1] at hi
    have hji : j ∈ T i := (mem_powersetCard.mp (h2 i)).1 hj
    rw [hTG i hi, mem_sdiff, rowReads, mem_filter] at hji
    exact hji.2 ⟨mem_univ j, hp⟩
  have hcardS : S.card = ∏ i : Fin B,
      (if i ∈ G then (rowUnread P i).choose ℓ else b.choose ℓ) := by
    rw [hS, card_product, card_singleton, one_mul, Fintype.card_piFinset]
    refine prod_congr rfl fun i _ => ?_
    rw [card_powersetCard, hTcard i]
    split_ifs <;> rfl
  have hsplit : (∏ i : Fin B, (if i ∈ G then (rowUnread P i).choose ℓ else b.choose ℓ))
      = (∏ i ∈ G, (rowUnread P i).choose ℓ) * (b.choose ℓ) ^ (B - m) := by
    rw [← prod_sdiff (subset_univ G), mul_comm]
    congr 1
    · exact prod_congr rfl fun i hi => by simp [hi]
    · rw [prod_congr rfl fun i hi => (by simp [(mem_sdiff.mp hi).2] :
        (if i ∈ G then (rowUnread P i).choose ℓ else b.choose ℓ) = b.choose ℓ),
        prod_const, Finset.card_univ_sdiff, hG]
      simp
  calc (∏ i ∈ G, (rowUnread P i).choose ℓ) * (b.choose ℓ) ^ (B - m)
      = S.card := by rw [hcardS, hsplit]
    _ ≤ (maskAvoid ℓ m P).card := card_le_card hsub

/-- The avoidance fraction at `m` free rows: for any choice `G` of `m` rows whose unread
counts are at least `2ℓ`, the masks of `maskSpace` that miss `P` are at least a
`(1/binom(B,m)) ∏_{i ∈ G} (u_i/b)^{2ℓ}` fraction. -/
theorem maskAvoid_fraction (ℓ m : ℕ) (P : Finset (Pos b B)) {G : Finset (Fin B)}
    (hG : G.card = m) (hm : m ≤ B) (hb : 0 < b)
    (hrow : ∀ i ∈ G, 2 * ℓ ≤ rowUnread P i) :
    (∏ i ∈ G, ((rowUnread P i : ℝ) / b) ^ (2 * ℓ)) * ((maskSpace b B ℓ m).card : ℝ)
      ≤ (B.choose m : ℝ) * ((maskAvoid ℓ m P).card : ℝ) := by
  have hub : ∀ i, rowUnread P i ≤ b := fun i => Nat.sub_le _ _
  have hstep : ∀ i ∈ G, ((rowUnread P i : ℝ) / b) ^ (2 * ℓ) * (b.choose ℓ : ℝ)
      ≤ ((rowUnread P i).choose ℓ : ℝ) :=
    fun i hi => choose_ratio_ge b (rowUnread P i) ℓ (hrow i hi) (hub i) hb
  have hc : (b.choose ℓ : ℝ) ^ m = ∏ _i ∈ G, (b.choose ℓ : ℝ) := by rw [prod_const, hG]
  have hprod : (∏ i ∈ G, ((rowUnread P i : ℝ) / b) ^ (2 * ℓ)) * (b.choose ℓ : ℝ) ^ m
      ≤ ∏ i ∈ G, ((rowUnread P i).choose ℓ : ℝ) := by
    rw [hc, ← prod_mul_distrib]
    exact prod_le_prod₀ (fun i _ => by positivity) hstep
  have havoid : ((∏ i ∈ G, ((rowUnread P i).choose ℓ : ℝ)) * (b.choose ℓ : ℝ) ^ (B - m))
      ≤ ((maskAvoid ℓ m P).card : ℝ) := by
    have h := maskAvoid_card_ge (b := b) (B := B) ℓ m P hG
    have hcast : (((∏ i ∈ G, (rowUnread P i).choose ℓ) * (b.choose ℓ) ^ (B - m) : ℕ) : ℝ)
        = (∏ i ∈ G, ((rowUnread P i).choose ℓ : ℝ)) * (b.choose ℓ : ℝ) ^ (B - m) := by
      push_cast
      rfl
    rw [← hcast]
    exact_mod_cast h
  have hpow : (b.choose ℓ : ℝ) ^ m * (b.choose ℓ : ℝ) ^ (B - m) = (b.choose ℓ : ℝ) ^ B := by
    rw [← pow_add]
    congr 1
    omega
  have hspace : ((maskSpace b B ℓ m).card : ℝ) = (B.choose m : ℝ) * (b.choose ℓ : ℝ) ^ B := by
    rw [maskSpace_card]
    push_cast
    ring
  have hnn : (0 : ℝ) ≤ ∏ i ∈ G, ((rowUnread P i : ℝ) / b) ^ (2 * ℓ) :=
    prod_nonneg fun i _ => by positivity
  have hBm : (0 : ℝ) ≤ (B.choose m : ℝ) := Nat.cast_nonneg _
  calc (∏ i ∈ G, ((rowUnread P i : ℝ) / b) ^ (2 * ℓ)) * ((maskSpace b B ℓ m).card : ℝ)
      = (B.choose m : ℝ) *
          (((∏ i ∈ G, ((rowUnread P i : ℝ) / b) ^ (2 * ℓ)) * (b.choose ℓ : ℝ) ^ m) *
            (b.choose ℓ : ℝ) ^ (B - m)) := by
        rw [hspace, ← hpow]; ring
    _ ≤ (B.choose m : ℝ) *
          ((∏ i ∈ G, ((rowUnread P i).choose ℓ : ℝ)) * (b.choose ℓ : ℝ) ^ (B - m)) := by
        refine mul_le_mul_of_nonneg_left ?_ hBm
        exact mul_le_mul_of_nonneg_right hprod (by positivity)
    _ ≤ (B.choose m : ℝ) * ((maskAvoid ℓ m P).card : ℝ) :=
        mul_le_mul_of_nonneg_left havoid hBm

/-- Sampling masks: if every pattern is missed by a `pr`-fraction of `maskSpace` and
`|Pat| (1 - pr)^N < 1`, then `N` masks suffice for all of them at once. -/
theorem exists_mask_list {ℓ m N : ℕ} (hne : (maskSpace b B ℓ m).Nonempty)
    {Pat : Type} [Fintype Pat] (Good : Pat → Finset (Mask b B))
    (hGsub : ∀ p, Good p ⊆ maskSpace b B ℓ m)
    (pr : ℝ) (hpr : ∀ p, pr * ((maskSpace b B ℓ m).card : ℝ) ≤ ((Good p).card : ℝ))
    (h : (Fintype.card Pat : ℝ) * (1 - pr) ^ N < 1) :
    ∃ F : Finset (Mask b B), F ⊆ maskSpace b B ℓ m ∧ F.card ≤ N ∧
      ∀ p, ∃ ω ∈ F, ω ∈ Good p := by
  classical
  obtain ⟨ω₀, hω₀⟩ := hne
  have : Nonempty {ω : Mask b B // ω ∈ maskSpace b B ℓ m} := ⟨⟨ω₀, hω₀⟩⟩
  have hcardΩ : Fintype.card {ω : Mask b B // ω ∈ maskSpace b B ℓ m}
      = (maskSpace b B ℓ m).card := Fintype.card_coe _
  have hcardG : ∀ p, ((Good p).subtype (· ∈ maskSpace b B ℓ m)).card = (Good p).card := by
    intro p
    rw [Finset.card_subtype, Finset.filter_eq_self.mpr fun ω hω => hGsub p hω]
  obtain ⟨f, hf⟩ := exists_hitting_list
    (Ω := {ω : Mask b B // ω ∈ maskSpace b B ℓ m}) (Pat := Pat)
    (fun p => (Good p).subtype (· ∈ maskSpace b B ℓ m)) N pr
    (fun p => by rw [hcardΩ, hcardG p]; exact hpr p) h
  refine ⟨univ.image fun i => (f i : Mask b B), ?_, ?_, ?_⟩
  · intro ω hω
    obtain ⟨i, -, rfl⟩ := mem_image.mp hω
    exact (f i).2
  · exact le_trans card_image_le (by simp)
  · intro p
    obtain ⟨i, hi⟩ := hf p
    refine ⟨(f i : Mask b B), mem_image_of_mem _ (mem_univ i), ?_⟩
    exact (Finset.mem_subtype.mp hi)

end

end ReadPrice

end SelectiveLookup
