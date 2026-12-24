module

public import OrderedFamily
public import Mathlib.Data.Nat.Choose.Bounds

@[expose] public section
noncomputable section
namespace Multi.Counting
open Finset Classical

/-- A discrete substitute for the factorial estimate, also used at the population size. -/
theorem factorial_bound (n j : ℕ) : n ^ j ≤ j.factorial * 2 ^ (n+j) := by
  apply (Nat.pow_succ_le_ascFactorial n j).trans
  rw [Nat.ascFactorial_eq_factorial_mul_choose']
  exact Nat.mul_le_mul_left _ ((Nat.choose_le_two_pow _ _).trans
    (Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _)))

def capacity (u s : ℕ) := (s+1) * ((u+s) * (3*(u+s))^s * 2^(u+s+s))

private theorem term (u s j : ℕ) (hu : 0 < u) (hj : j ≤ s) :
    (u+j) * (3 * (u+j)^2)^j / j.factorial ≤ (u+s) * (3*(u+s))^s * 2^(u+s+s) := by
  have base : 3*(u+j) ≤ 3*(u+s) := by omega
  have powers := (Nat.pow_le_pow_left base j).trans (Nat.pow_le_pow_right (by omega) hj)
  apply Nat.div_le_of_le_mul
  calc
    _ = (u+j) * (3*(u+j))^j * (u+j)^j := by rw [sq, ← mul_assoc 3, mul_pow]; ac_rfl
    _ ≤ (u+s) * (3*(u+s))^s * (j.factorial * 2^(u+s+s)) := by
      exact Nat.mul_le_mul (Nat.mul_le_mul (by omega) powers)
        ((factorial_bound (u+j) j).trans (Nat.mul_le_mul_left _
          (Nat.pow_le_pow_right (by decide) (by omega))))
    _ = _ := by ac_rfl

theorem scalar {D : Type} [Fintype D] (A : Finset (Table D)) (s : ℕ)
    (real : ∀ f ∈ A, Fits {f} s) : A.card ≤ capacity (Fintype.card D + 1) s := by
  apply (single A s real).trans
  let u := Fintype.card D + 1
  calc
    _ ≤ ∑ _j ∈ range (s+1), (u+s) * (3*(u+s))^s * 2^(u+s+s) := by
      exact sum_le_sum fun j hj => term u s j (Nat.succ_pos _) (Nat.le_of_lt_succ (mem_range.mp hj))
    _ = _ := by simp [capacity, u]

/-- Count the cheap inputs, allowing several to have the same scalar encoding. -/
theorem cheap {X D : Type} [Fintype X] [Fintype D] (enc : X → Table D) (s L : ℕ)
    (fibres : ∀ t, #{x | enc x = t} ≤ L) :
    #{x | Fits {enc x} s} ≤ capacity (Fintype.card D + 1) s * L := by
  let W := univ.filter fun x => Fits {enc x} s
  let A := W.image enc
  let fibre (t : Table D) := univ.filter fun x => enc x = t
  have sub : W ⊆ A.biUnion fibre := fun x hx =>
    mem_biUnion.mpr ⟨enc x, mem_image_of_mem _ hx, mem_filter.mpr ⟨mem_univ _, rfl⟩⟩
  have bound : A.card ≤ capacity (Fintype.card D + 1) s := by
    apply scalar
    intro t ht
    obtain ⟨x,hx,rfl⟩ := mem_image.mp ht
    exact (mem_filter.mp hx).2
  calc
    W.card ≤ (A.biUnion fibre).card := card_le_card sub
    _ ≤ ∑ t ∈ A, (fibre t).card := card_biUnion_le
    _ ≤ ∑ _t ∈ A, L := sum_le_sum fun t _ => fibres t
    _ = A.card * L := by simp
    _ ≤ _ := Nat.mul_le_mul_right L bound

#check cheap
#print axioms factorial_bound
#print axioms scalar
#print axioms cheap
end Multi.Counting

namespace Multi.OrderedFamily
open Finset Classical Counting

/-- No selector assumption: the encoding may inspect the entire ordered list.
    It only has to distinguish that family of lists. -/
theorem obstruction {a b c n : ℕ} {D : Type} [Fintype D] (hn : 2 ≤ n)
    (v : Labels c a b n) (s : ℕ)
    (enc : (Fin (width n c a) → Table (CodeBit n)) → Table D)
    (lossless : Function.Injective (enc ∘ orderedColumns v))
    (small : capacity (Fintype.card D + 1) s < b ^ (c*a) * (width n c a).factorial) :
    ∃ x, Fits (univ.image (orderedColumns v x)) (width n c a + c) ∧
      ¬ Fits {enc (orderedColumns v x)} s := by
  by_contra! all
  let pack := enc ∘ orderedColumns v
  have cover : ∀ t ∈ univ.image pack, Fits {t} s := by
    intro t ht
    obtain ⟨x, _, rfl⟩ := mem_image.mp ht
    apply all x
    rw [section_set]
    exact affordable hn v x.1
  have bound := scalar _ _ cover
  rw [card_image_of_injective _ lossless, card_univ, population] at bound
  exact (not_le_of_gt small) bound

#check obstruction
#print axioms obstruction
end Multi.OrderedFamily
