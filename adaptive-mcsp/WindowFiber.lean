module

public import SpliceModel
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Finset.Max

@[expose] public section
namespace AdaptiveMCSP
open Finset

variable {X R : ℕ}

/-- Index of coefficient `i` in the window starting at `x`. -/
def windowIndex (x : Fin X) (i : Fin R) : Fin (X + R) :=
  ⟨x.val + i.val, by omega⟩

/-- Odd parity of the selected bits in each consecutive window. -/
def windowParity (b : Fin (X + R) → Bool) (v : Fin R → Bool) (x : Fin X) : Bool :=
  decide (((univ.filter fun i => v i).filter fun i => b (windowIndex x i)).card % 2 = 1)

private theorem prod_sign_parity {α : Type} (s : Finset α) (f : α → Bool) :
    (∏ i ∈ s, sign (f i)) = sign (decide ((s.filter fun i => f i).card % 2 = 1)) := by
  have h : (∏ i ∈ s, sign (f i)) = (-1 : ℤ) ^ (s.filter fun i => f i).card := by
    rw [← prod_const, prod_filter]
    rfl
  rw [h]
  generalize (s.filter fun i => f i).card = n
  conv => lhs; rw [← Nat.mod_add_div n 2, pow_add, pow_mul]
  rcases Nat.mod_two_eq_zero_or_one n with hn | hn <;> simp [hn, sign, pow_two]

theorem prod_sign_windowParity (b : Fin (X + R) → Bool) (v : Fin R → Bool) (x : Fin X) :
    (∏ i ∈ univ.filter fun i => v i, sign (b (windowIndex x i))) =
      sign (windowParity b v x) :=
  prod_sign_parity _ (fun i => b (windowIndex x i))

/-- Coordinates outside the pivot interval `[p,p+X)`, in order. -/
private def windowFree (p : Fin R) (b : Fin (X + R) → Bool) (i : Fin R) : Bool :=
  b ⟨if i.val < p.val then i.val else X + i.val, by split <;> omega⟩

/-- The rightmost selected coefficient leaves all other terms strictly earlier. -/
private theorem window_bijective (v : Fin R → Bool) (p : Fin R)
    (hp : p ∈ univ.filter fun i => v i)
    (hmax : ∀ i ∈ univ.filter (fun i => v i), i ≤ p) :
    Function.Bijective (fun b : Fin (X + R) → Bool => (windowParity b v, windowFree p b)) := by
  refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨?_, by
    simp [Fintype.card_prod, pow_add]⟩
  intro b c he
  obtain ⟨hy, hf⟩ := Prod.mk.inj he
  funext k
  induction k using WellFoundedLT.induction with
  | ind k ih =>
    by_cases lo : k.val < p.val
    · have h := congrFun hf ⟨k.val, by omega⟩
      simpa [windowFree, lo] using h
    by_cases hi : X + p.val ≤ k.val
    · let j : Fin R := ⟨k.val - X, by omega⟩
      have hj : ¬j.val < p.val := by dsimp [j]; omega
      have hjk : X + j.val = k.val := by dsimp [j]; omega
      simpa [windowFree, hj, hjk] using congrFun hf j
    let x : Fin X := ⟨k.val - p.val, by omega⟩
    have hx : windowIndex x p = k := Fin.ext (by dsimp [windowIndex, x]; omega)
    let s := (univ.filter fun i => v i).erase p
    have prev : (∏ i ∈ s, sign (b (windowIndex x i))) = ∏ i ∈ s, sign (c (windowIndex x i)) := by
      refine prod_congr rfl fun i hi' => congrArg sign (ih _ ?_)
      obtain ⟨hne, hm⟩ := mem_erase.mp hi'
      have ilt := lt_of_le_of_ne (hmax i hm) hne
      rw [← hx]
      change x.val + i.val < x.val + p.val
      omega
    have eq := congrArg sign (congrFun hy x)
    rw [← prod_sign_windowParity, ← prod_sign_windowParity,
      ← prod_erase_mul _ _ hp, ← prod_erase_mul _ (fun i => sign (c (windowIndex x i))) hp,
      prev, hx] at eq
    have nz : (∏ i ∈ s, sign (c (windowIndex x i))) ≠ 0 := by
      rw [prod_sign_parity]
      unfold sign
      split <;> decide
    have same := mul_left_cancel₀ nz eq
    revert same
    cases b k <;> cases c k <;> simp [sign]

/-- Each output string has exactly `2^R` preimages, including the unused last bit. -/
theorem windowFiber_card (v : Fin R → Bool) (hv : ∃ i, v i = true) (y : Fin X → Bool) :
    (univ.filter fun b : Fin (X + R) → Bool => windowParity b v = y).card = 2 ^ R := by
  let s := univ.filter fun i => v i
  obtain ⟨i, hi⟩ := hv
  have hs : s.Nonempty := ⟨i, mem_filter.mpr ⟨mem_univ _, hi⟩⟩
  let p := s.max' hs
  have hb := window_bijective (X := X) v p (s.max'_mem hs) (fun j hj => s.le_max' j hj)
  suffices h : (univ.filter fun b : Fin (X + R) → Bool => windowParity b v = y).card =
      (univ : Finset (Fin R → Bool)).card by simpa [Fintype.card_fun] using h
  refine card_bij (fun b _ => windowFree p b) (fun _ _ => mem_univ _) ?_ ?_
  · intro b hb' c hc' he
    exact hb.1 (Prod.ext (((mem_filter.mp hb').2).trans (mem_filter.mp hc').2.symm) he)
  · intro z _
    obtain ⟨b, he⟩ := hb.2 (y, z)
    obtain ⟨hy, hz⟩ := Prod.mk.inj he
    exact ⟨b, mem_filter.mpr ⟨mem_univ _, hy⟩, hz⟩

#check prod_sign_windowParity
#print axioms prod_sign_windowParity
#check windowFiber_card
#print axioms windowFiber_card

end AdaptiveMCSP
