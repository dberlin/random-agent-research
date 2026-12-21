import Mathlib

/-!
# The block function

The explicit Boolean function of the depth-three versus depth-four separation.  Its variables are
a switch `s`, row bits `x i j` and, for each of `h` parties `l`, column bits `u l i j`, where
`i` ranges over `k` blocks and `j` over `b` places:

`F(y) = s ⊕ ⋀ᵢ [ ⊕ⱼ x i j = ⊕ⱼ ∏ₗ u l i j ]`.

For `h = 2` this is "block parity equals the parity of the pair products".
-/

namespace DepthThree

/-- Variables of the block function: the switch, the row bits `x i j`, and the column bits
`u l i j` of party `l`. -/
abbrev BVar (h k b : ℕ) : Type := Unit ⊕ (Fin k × Fin b) ⊕ (Fin h × Fin k × Fin b)

/-- Parity of the number of `true` values of `p`. -/
def parity {α : Type} [Fintype α] (p : α → Bool) : Bool :=
  decide (Odd (Finset.univ.filter (fun a => p a = true)).card)

/-- The block function on structured variables:
`F(y) = s ⊕ ⋀ᵢ [ ⊕ⱼ x i j = ⊕ⱼ ∏ₗ u l i j ]`. -/
def blockFn (h k b : ℕ) (y : BVar h k b → Bool) : Bool :=
  xor (y (Sum.inl ()))
    (decide (∀ i : Fin k,
      parity (fun j : Fin b => y (Sum.inr (Sum.inl (i, j)))) =
        parity (fun j : Fin b =>
          decide (∀ l : Fin h, y (Sum.inr (Sum.inr (l, i, j))) = true))))

/-- The position of a variable among the input bits: the switch first, then the row bits, then
the column bits party by party. -/
def BVar.pos {h k b : ℕ} : BVar h k b → ℕ
  | Sum.inl () => 0
  | Sum.inr (Sum.inl (i, j)) => 1 + (i.1 * b + j.1)
  | Sum.inr (Sum.inr (l, i, j)) => 1 + k * b + ((l.1 * k + i.1) * b + j.1)

/-- A quarter of the number of blocks on `N` input bits: `⌈9 ⌈log₂ N⌉ / 16⌉`. -/
def quarterBlocks (N : ℕ) : ℕ := (9 * Nat.clog 2 N + 15) / 16

/-- The number of blocks on `N` input bits: `k = 4 ⌈9 ⌈log₂ N⌉ / 16⌉`, about `(9/4) log₂ N`. -/
def numBlocks (N : ℕ) : ℕ := quarterBlocks N * 4

/-- The block length on `N` input bits with `h` parties: `b = ⌊(N - 1) / ((h + 1) k)⌋`. -/
def blockLen (h N : ℕ) : ℕ := (N - 1) / ((h + 1) * numBlocks N)

/-- The block function on `N` input bits.  The variables occupy the first
`1 + (h + 1) k b ≤ N` positions; the remaining bits are ignored. -/
def blockFnN (h N : ℕ) (y : Fin N → Bool) : Bool :=
  blockFn h (numBlocks N) (blockLen h N)
    (fun v => if hv : v.pos < N then y ⟨v.pos, hv⟩ else false)

end DepthThree
