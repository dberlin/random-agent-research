module

public import DenseHCAlternating

@[expose] public section

namespace DenseHC.Factor.Approx
open Finset
open scoped Classical

variable {V : Type}

theorem dag_order {H : DGraph V} (acyclic : ∀ B, ¬ Live H B) (S : Finset V) :
    ∃ r : V → ℕ, (∀ i ∈ S, r i < S.card) ∧
      (∀ i ∈ S, ∀ j ∈ S, r i = r j → i = j) ∧
      (∀ i ∈ S, ∀ j ∈ S, H i j → r j < r i) := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with empty|ne
    · subst S; exact ⟨fun _ => 0,by simp⟩
    have sink : ∃ i ∈ S, ∀ j ∈ S, ¬ H i j := by
      by_contra! no
      exact acyclic S ⟨ne,no⟩
    obtain ⟨a,ha,endA⟩ := sink
    obtain ⟨r,le,inj,down⟩ := ih (S.erase a) (erase_ssubset ha)
    have card := card_erase_add_one ha
    let t := fun i => if i = a then 0 else r i + 1
    refine ⟨t,?_,?_,?_⟩
    · intro i hi
      unfold t
      split
      · omega
      · rename_i ni
        have h := le i (mem_erase.mpr ⟨ni,hi⟩)
        omega
    · intro i hi j hj eq
      by_cases ai : i = a
      · by_cases aj : j = a
        · exact ai.trans aj.symm
        · simp [t,ai,aj] at eq
      by_cases aj : j = a
      · simp [t,ai,aj] at eq
      apply inj i (mem_erase.mpr ⟨ai,hi⟩) j (mem_erase.mpr ⟨aj,hj⟩)
      simpa [t,ai,aj] using eq
    · intro i hi j hj edge
      have ai : i ≠ a := fun h => endA _ hj (h ▸ edge)
      by_cases aj : j = a
      · simp [t,aj,ai]
      · simpa [t,aj,ai] using down i (mem_erase.mpr ⟨ai,hi⟩) j (mem_erase.mpr ⟨aj,hj⟩) edge

structure Rank (A R : DGraph V) (r : V ⊕ V → ℕ) : Prop where
  bounded : ∀ i, r i ≤ 2 * Nat.card V
  inj : Function.Injective r
  down : ∀ i j, direction A R i j → r j < r i

variable [Fintype V] {A R : DGraph V} {r : V ⊕ V → ℕ}

theorem rank_exists (acyclic : ∀ B, ¬ Live (direction A R) B) : ∃ r, Rank A R r := by
  obtain ⟨r,le,inj,out⟩ := dag_order acyclic univ
  refine ⟨r,?_,fun i j => inj i (mem_univ _) j (mem_univ _),
    fun i j => out i (mem_univ _) j (mem_univ _)⟩
  intro i
  have h := le i (mem_univ _)
  rw [card_univ,Fintype.card_sum] at h
  rw [Nat.card_eq_fintype_card]
  omega

def short (r : V ⊕ V → ℕ) (u : ℝ) (i j : V) :=
  r (.inl i) ≤ r (.inr j) + ⌊u⌋₊ ∧ r (.inr j) ≤ r (.inl i) + ⌊u⌋₊

omit [Fintype V] in
theorem Rank.near (rank : Rank A R r) {u : ℝ} (hu : 0 ≤ u) (i : V) :
    size (short r u i) ≤ 2 * u := by
  let m := ⌊u⌋₊
  let x := r (.inl i)
  let y := fun j => r (.inr j)
  let len := fun j => if y j < x then x - y j else m + (y j - x)
  have ne : ∀ j, x ≠ y j := fun _ he => by cases rank.inj he
  have good : ∀ j, short r u i j → 1 ≤ len j ∧ len j ≤ 2 * m := by
    intro j h
    change x ≤ y j + m ∧ y j ≤ x + m at h
    have bad := ne j
    unfold len
    split <;> omega
  let X := Subtype (short r u i)
  let f : X → Fin (2 * m) := fun j => ⟨len j.val - 1,by have := good j.val j.2; omega⟩
  have inj : Function.Injective f := by
    intro a b h
    have eq : len a.val - 1 = len b.val - 1 := congrArg Fin.val h
    have p := good a.val a.2
    have q := good b.val b.2
    have n₁ := ne a.val
    have n₂ := ne b.val
    have ha : x ≤ y a.val + m ∧ y a.val ≤ x + m := a.2
    have hb : x ≤ y b.val + m ∧ y b.val ≤ x + m := b.2
    apply Subtype.ext
    refine Sum.inr.inj (rank.inj ?_)
    change y a.val = y b.val
    unfold len at eq p q
    by_cases l : y a.val < x <;> by_cases k : y b.val < x <;>
      simp only [l,k,ite_true,ite_false] at eq p q <;> omega
  have card := Nat.card_le_card_of_injective f inj
  rw [Nat.card_eq_fintype_card (α := Fin _),Fintype.card_fin] at card
  exact (show size (short r u i) ≤ 2 * (m : ℝ) by rw [size_nat]; exact_mod_cast card).trans
    (mul_le_mul_of_nonneg_left (Nat.floor_le hu) (by norm_num))

noncomputable def span (r : V ⊕ V → ℕ) (A R : DGraph V) (i j : V) : ℝ :=
  (ind (A i j) - ind (R i j)) * ((r (.inl i) : ℝ) - r (.inr j))

omit [Fintype V] in
theorem Rank.arc (rank : Rank A R r) {u : ℝ} (hu : 0 ≤ u) (i j : V) :
    u * ind (¬ (A i j ↔ R i j)) ≤ span r A R i j + u * ind (short r u i j) := by
  have nn := mul_nonneg hu (ind_nonneg (short r u i j))
  unfold span
  by_cases a : A i j <;> by_cases b : R i j
  · simpa [a,b,ind] using nn
  · have lt := rank.down (.inl i) (.inr j) ⟨a,b⟩
    have ltr : (r (.inr j) : ℝ) < r (.inl i) := Nat.cast_lt.mpr lt
    by_cases h : short r u i j
    · simp [ind,a,b,h]; linarith
    · have gt : r (.inr j) + ⌊u⌋₊ < r (.inl i) := by unfold short at h; omega
      have gr : (r (.inr j) : ℝ) + ⌊u⌋₊ + 1 ≤ r (.inl i) := by exact_mod_cast Nat.succ_le_of_lt gt
      simp [ind,a,b,h]; linarith [Nat.lt_floor_add_one u]
  · have lt := rank.down (.inr j) (.inl i) ⟨b,a⟩
    have ltr : (r (.inl i) : ℝ) < r (.inr j) := Nat.cast_lt.mpr lt
    by_cases h : short r u i j
    · simp [ind,a,b,h]; linarith
    · have gt : r (.inl i) + ⌊u⌋₊ < r (.inr j) := by unfold short at h; omega
      have gr : (r (.inl i) : ℝ) + ⌊u⌋₊ + 1 ≤ r (.inr j) := by exact_mod_cast Nat.succ_le_of_lt gt
      simp [ind,a,b,h]; linarith [Nat.lt_floor_add_one u]
  · simpa [a,b,ind] using nn

end DenseHC.Factor.Approx
