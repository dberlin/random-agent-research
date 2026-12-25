module

public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Fintype.BigOperators

@[expose] public section
namespace AdaptiveMCSP
open Finset

variable {I B : Type*} [Fintype I]

/-- Coordinates at which two superblock words differ. -/
noncomputable def blockDiff (x y : I → B) : Finset I := by
  classical
  exact univ.filter fun i => x i ≠ y i

@[simp] theorem mem_blockDiff {x y : I → B} {i : I} :
    i ∈ blockDiff x y ↔ x i ≠ y i := by
  classical
  simp [blockDiff]

def BlockSeparated (d : ℕ) (C : Finset (I → B)) : Prop :=
  ∀ x ∈ C, ∀ y ∈ C, x ≠ y → d ≤ (blockDiff x y).card

variable [Fintype B]

/-- Greedily adjoin any uncovered word. Closed radius `d` also works for `d = 0`. -/
theorem extendBlockCode (d : ℕ) (C : Finset (I → B)) (hC : BlockSeparated d C) :
    ∃ D : Finset (I → B), C ⊆ D ∧ BlockSeparated d D ∧
      ∀ x : I → B, ∃ y ∈ D, (blockDiff x y).card ≤ d := by
  classical
  by_cases cover : ∀ x : I → B, ∃ y ∈ C, (blockDiff x y).card ≤ d
  · exact ⟨C, Subset.rfl, hC, cover⟩
  push Not at cover
  obtain ⟨x, hx⟩ := cover
  have fresh : x ∉ C := by
    intro h
    have hempty : blockDiff x x = ∅ := by ext; simp
    have := hx x h
    simp [hempty] at this
  have sep : BlockSeparated d (insert x C) := by
    intro a ha b hb hne
    rcases mem_insert.mp ha with rfl | haC <;> rcases mem_insert.mp hb with rfl | hbC
    · exact (hne rfl).elim
    · exact (hx b hbC).le
    · rw [show blockDiff a b = blockDiff b a by ext; simp [ne_comm]]
      exact (hx a haC).le
    · exact hC a haC b hbC hne
  obtain ⟨D, hs, hd⟩ := extendBlockCode d (insert x C) sep
  exact ⟨D, (subset_insert x C).trans hs, hd⟩
termination_by Fintype.card B ^ Fintype.card I - C.card
decreasing_by
  classical
  have h := card_le_univ (insert x C)
  rw [Fintype.card_fun] at h
  rw [card_insert_of_notMem fresh] at h ⊢
  omega

/-- Decode a word from its center, its difference set and at most `d` new letters. -/
theorem blockCoverBound [Nonempty B] (d : ℕ) (C : Finset (I → B))
    (cover : ∀ x : I → B, ∃ y ∈ C, (blockDiff x y).card ≤ d) :
    Fintype.card B ^ Fintype.card I ≤ C.card * (2 ^ Fintype.card I * Fintype.card B ^ d) := by
  classical
  have emb (S : Finset I) (h : S.card ≤ d) : Nonempty (↥S ↪ Fin d) :=
    Function.Embedding.nonempty_of_card_le (by simpa using h)
  let e (S : Finset I) (h : S.card ≤ d) := Classical.choice (emb S h)
  let decode (p : ↥C × Finset I × (Fin d → B)) (i : I) :=
    if h : p.2.1.card ≤ d then
      if hi : i ∈ p.2.1 then p.2.2 (e p.2.1 h ⟨i, hi⟩) else p.1.val i
    else p.1.val i
  have surj : Function.Surjective decode := by
    intro x
    obtain ⟨y, hy, h⟩ := cover x
    let S := blockDiff x y
    let letters (i : ↥S) := x i.val
    let pad := fun _ : Fin d => Classical.arbitrary B
    refine ⟨(⟨y, hy⟩, S, Function.extend (e S h) letters pad), ?_⟩
    funext i
    dsimp only [decode]
    rw [dite_eq_left h]
    by_cases hi : i ∈ S
    · rw [dite_eq_left hi]
      exact (e S h).injective.extend_apply letters pad ⟨i, hi⟩
    · rw [dite_eq_right hi]
      exact (not_ne_iff.mp (mt mem_blockDiff.mpr hi)).symm
  simpa only [Fintype.card_fun, Fintype.card_prod, Fintype.card_finset, Fintype.card_fin,
    Fintype.card_coe] using Fintype.card_le_of_surjective decode surj

theorem existsBlockCode (I B : Type*) [Fintype I] [Fintype B] [Nonempty B] (d : ℕ) :
    ∃ C : Finset (I → B), BlockSeparated d C ∧
      Fintype.card B ^ Fintype.card I ≤ C.card * (2 ^ Fintype.card I * Fintype.card B ^ d) := by
  obtain ⟨C, _, sep, cover⟩ := extendBlockCode (I := I) (B := B) d ∅ (by simp [BlockSeparated])
  exact ⟨C, sep, blockCoverBound d C cover⟩

/-- `G` groups, `L` columns per group, `r` rows of `t` bits per superblock. -/
theorem existsGroupedBlockCode (G L r t d : ℕ) :
    ∃ C : Finset (Fin G × Fin L → Fin r → Fin t → Bool), BlockSeparated d C ∧
      2 ^ (t * r * (G * L)) ≤ C.card * 2 ^ (G * L + t * r * d) := by
  simpa only [Fintype.card_fun, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool,
    pow_add, pow_mul] using existsBlockCode (Fin G × Fin L) (Fin r → Fin t → Bool) d

#check existsBlockCode
#print axioms existsBlockCode
#check existsGroupedBlockCode
#print axioms existsGroupedBlockCode

end AdaptiveMCSP
