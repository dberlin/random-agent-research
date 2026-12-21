import Mathlib
import Core
import Engine
import Kinds

/-!
# Restrictions of circuits with local input wires

`local_core` applies the engine to a circuit whose input wires each read at most `d` positions,
on a family of inputs described position by position: every position is a constant, a copy of a
row bit in one of `ρ` slots, or a buffer bit of one of `d + 1` parties.  The slot offset `r` is
chosen so that few wires read an active row position; the buffer places read by such wires are
switched off.
-/

namespace DepthThree

open Finset

/-- The row slot of a position, if it is a row position. -/
def PKind.rowOf {h k q : ℕ} : PKind h k q → Option ℕ
  | PKind.row τ => some τ
  | _ => none

/-- The buffer place of a position, if it is a buffer position. -/
def PKind.pairOf {h k q : ℕ} : PKind h k q → Option (Fin k × Fin q)
  | PKind.bit _ i j => some (i, j)
  | _ => none

/-- The party of a position, if it is a buffer position. -/
def PKind.partyOf {h k q : ℕ} : PKind h k q → Option (Fin h)
  | PKind.bit l _ _ => some l
  | _ => none

/-- **Finite core for local input wires.**  `Γ` has depth at most three over `ZMod m` and every
input wire reads at most `d` positions.  The inputs `W r x y` are described by the kinds `cls`:
constants, row positions (active only in slot `r`, where they depend only on `x`) and buffer
positions (depending only on one bit of `y`).  If the top residue on `W r x y` is nonzero exactly
when `x` is the label of `y`, then `2 ^ k` is small, provided the numerical condition `hnum`
holds for the number `L` of wires reading an active row position. -/
theorem local_core {m : ℕ} (hm : 2 ≤ m) {ι S : Type} (Γ : GCircuit m (ι → S))
    {d k q ρ a : ℕ} (hd : 1 ≤ d) (hρ : 0 < ρ) (hloc : Γ.Local d)
    (cls : ι → PKind (d + 1) k q)
    (W : ℕ → (Fin k → Bool) → (Fin (d + 1) → Fin k → Fin q → Bool) → ι → S)
    (hconst : ∀ p, cls p = PKind.const → ∀ r x y x' y', W r x y p = W r x' y' p)
    (hrowz : ∀ p τ, cls p = PKind.row τ → ∀ r x y y', W r x y p = W r x y' p)
    (hrowx : ∀ p τ, cls p = PKind.row τ → ∀ r, τ ≠ r → ∀ x y x' y', W r x y p = W r x' y' p)
    (hbit : ∀ p l i j, cls p = PKind.bit l i j → ∀ r x y x' y', y l i j = y' l i j →
      W r x y p = W r x' y' p)
    (hout : ∀ r < ρ, ∀ x y, Γ.topRes (W r x y) ≠ 0 ↔ x = glabel (fun _ _ => true) y)
    (hnum : ∀ L, ρ * L ≤ d * Γ.nIW →
      2 ^ d * (2 ^ d - 1) * (Nat.clog 2 m * ((d + 1) * L) + k) + d * L ≤ (a + 1) * q) :
    2 ^ k ≤ (smallSets k a + 1) * (Nat.clog 2 m * (m * Γ.nMW + 2)) := by
  classical
  choose P hPcard hPdep using hloc
  -- the offset
  obtain ⟨r, hr, hsel⟩ := exists_small_fiber (α := Σ e : Fin Γ.nIW, {p // p ∈ P e})
    (fun a => (cls a.2.1).rowOf) ρ hρ
  have hcardα : Fintype.card (Σ e : Fin Γ.nIW, {p // p ∈ P e}) ≤ d * Γ.nIW := by
    rw [Fintype.card_sigma]
    calc ∑ e, Fintype.card {p // p ∈ P e} = ∑ e, (P e).card := by simp
      _ ≤ ∑ _e : Fin Γ.nIW, d := Finset.sum_le_sum (fun e _ => hPcard e)
      _ = d * Γ.nIW := by simp [mul_comm]
  let R : Finset (Fin Γ.nIW) := univ.filter (fun e => ∃ p ∈ P e, cls p = PKind.row r)
  have hR : R.card ≤ (univ.filter (fun a : Σ e : Fin Γ.nIW, {p // p ∈ P e} =>
      (cls a.2.1).rowOf = some r)).card := by
    refine (Finset.card_le_card ?_).trans (Finset.card_image_le (f := Sigma.fst))
    intro e he
    obtain ⟨p, hp, hcl⟩ := (mem_filter.1 he).2
    exact mem_image.2 ⟨⟨e, ⟨p, hp⟩⟩, mem_filter.2 ⟨mem_univ _, by simp [PKind.rowOf, hcl]⟩, rfl⟩
  have hρR : ρ * R.card ≤ d * Γ.nIW := (Nat.mul_le_mul_left _ hR).trans (hsel.trans hcardα)
  -- the dead places
  let alive : Fin k → Fin q → Bool :=
    fun i j => decide (¬ ∃ e ∈ R, ∃ p ∈ P e, (cls p).pairOf = some (i, j))
  have hdead : deadCount alive ≤ d * R.card := by
    unfold deadCount
    have hsub : (univ.filter (fun p : Fin k × Fin q => alive p.1 p.2 = false)).image some ⊆
        R.biUnion (fun e => (P e).image (fun p => (cls p).pairOf)) := by
      intro o ho
      obtain ⟨pr, hpr, rfl⟩ := mem_image.1 ho
      have h1 := (mem_filter.1 hpr).2
      simp only [alive, decide_eq_false_iff_not, not_not] at h1
      obtain ⟨e, he, p, hp, hpp⟩ := h1
      exact mem_biUnion.2 ⟨e, he, mem_image.2 ⟨p, hp, hpp⟩⟩
    calc (univ.filter (fun p : Fin k × Fin q => alive p.1 p.2 = false)).card
        = ((univ.filter (fun p : Fin k × Fin q => alive p.1 p.2 = false)).image some).card :=
          (card_image_of_injective _ (Option.some_injective _)).symm
      _ ≤ (R.biUnion (fun e => (P e).image (fun p => (cls p).pairOf))).card := card_le_card hsub
      _ ≤ ∑ e ∈ R, ((P e).image (fun p => (cls p).pairOf)).card := card_biUnion_le
      _ ≤ ∑ _e ∈ R, d := sum_le_sum (fun e _ => card_image_le.trans (hPcard e))
      _ = d * R.card := by simp [mul_comm]
  refine engine hm Γ (h := d + 1) (by omega) alive (fun x z => W r x (mask alive z)) R ?_ ?_ ?_ ?_
  · intro e he x z z'
    refine hPdep e _ _ (fun p hp => ?_)
    cases hcl : cls p with
    | const => exact hconst p hcl r x _ x _
    | row τ => exact hrowz p τ hcl r x _ _
    | bit l i j =>
      refine hbit p l i j hcl r x _ x _ ?_
      have hdd : alive i j = false := by
        simp only [alive, decide_eq_false_iff_not, not_not]
        exact ⟨e, he, p, hp, by simp [PKind.pairOf, hcl]⟩
      simp [mask, hdd]
  · intro e he
    have hnr : ∀ p ∈ P e, cls p ≠ PKind.row r :=
      fun p hp hcl => he (mem_filter.2 ⟨mem_univ _, p, hp, hcl⟩)
    obtain ⟨l, hl⟩ : ∃ l : Fin (d + 1), some l ∉ (P e).image (fun p => (cls p).partyOf) := by
      by_contra hcon
      push Not at hcon
      have hsub : (univ : Finset (Fin (d + 1))).image some ⊆
          (P e).image (fun p => (cls p).partyOf) := by
        intro o ho
        obtain ⟨l, -, rfl⟩ := mem_image.1 ho
        exact hcon l
      have h1 := card_le_card hsub
      rw [card_image_of_injective _ (Option.some_injective _), card_univ, Fintype.card_fin] at h1
      have h2 := (card_image_le (s := P e) (f := fun p => (cls p).partyOf)).trans (hPcard e)
      omega
    refine ⟨l, fun x x' z u => hPdep e _ _ (fun p hp => ?_)⟩
    cases hcl : cls p with
    | const => exact hconst p hcl r _ _ _ _
    | row τ => exact hrowx p τ hcl r (fun hτ => hnr p hp (by rw [hcl, hτ])) _ _ _ _
    | bit l' i j =>
      refine hbit p l' i j hcl r _ _ _ _ ?_
      have hne : l' ≠ l := by
        rintro rfl
        exact hl (mem_image.2 ⟨p, hp, by simp [PKind.partyOf, hcl]⟩)
      simp [mask, Function.update_of_ne hne]
  · intro x z
    rw [hout r hr, glabel_mask (by omega)]
  · have h1 := hnum R.card hρR
    simp only [Nat.add_sub_cancel]
    exact (Nat.add_le_add_left hdead _).trans h1

end DepthThree

#print axioms DepthThree.local_core
