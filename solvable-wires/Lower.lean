import Mathlib
import TWord

/-!
# The finite core of the lower bound

`core` puts the pieces together for a fixed length `n` and fixed parameters `b`, `ρ`, `q`: rows
are the vectors `x ∈ [2^b]^b`, the column labels are tables of `b · 2^b` trits, and the word of
`TWord.lean` evaluates to one of two elements of `S4` on which the predicate differs, according
to whether the row reads the trit `1` in every chunk.  On the one-hot table of a row `y` this
happens exactly when `x = y`.
-/

namespace DepthThree

open Finset

section Instance

variable (b : ℕ)

/-- The index of the trit `(i, j)`. -/
def idx (i : Fin b) (j : Fin (2 ^ b)) : Fin (b * 2 ^ b) := finProdFinEquiv (i, j)

/-- The row `x` hits the index `κ = (i, j)` if `x i = j`. -/
def hitRow (x : Fin b → Fin (2 ^ b)) (κ : Fin (b * 2 ^ b)) : Bool :=
  decide (x (finProdFinEquiv.symm κ).1 = (finProdFinEquiv.symm κ).2)

/-- The indices of chunk `i`. -/
def chunkList (i : Fin b) : List (Fin (b * 2 ^ b)) := (List.finRange (2 ^ b)).map (idx b i)

/-- The one-hot table of a row. -/
def oneHot (y : Fin b → Fin (2 ^ b)) : Fin (b * 2 ^ b) → ZMod 3 := fun κ => ind (hitRow b y κ)

theorem hitRow_idx (x : Fin b → Fin (2 ^ b)) (i : Fin b) (j : Fin (2 ^ b)) :
    hitRow b x (idx b i j) = decide (x i = j) := by
  simp [hitRow, idx]

theorem length_chunkList (i : Fin b) : (chunkList b i).length = 2 ^ b := by
  simp [chunkList]

/-- On the one-hot table of `y`, the row `x` reads `1` in chunk `i` exactly when `x i = y i`. -/
theorem chunkVal_oneHot {d q : ℕ} (x y : Fin b → Fin (2 ^ b))
    (z : Fin (d + 1) → Fin (b * 2 ^ b) → Fin q → Bool)
    (hz : tlabel (fun _ _ => true) z = oneHot b y) (i : Fin b) :
    chunkVal x z (hitRow b) (chunkList b) i = if x i = y i then 1 else 0 := by
  unfold chunkVal chunkList
  rw [List.map_map, hz, ← List.ofFn_eq_map, List.sum_ofFn]
  simp only [Function.comp, oneHot, hitRow_idx, ind]
  by_cases hxy : x i = y i
  · rw [if_pos hxy, Finset.sum_eq_single (x i)]
    · simp [hxy]
    · intro j _ hj
      simp [Ne.symm hj]
    · simp
  · rw [if_neg hxy]
    refine Finset.sum_eq_zero (fun j _ => ?_)
    by_cases h1 : x i = j
    · have h2 : ¬ y i = j := fun h => hxy (h1.trans h.symm)
      simp [h2]
    · simp [h1]

theorem diag_oneHot {d q : ℕ} (x y : Fin b → Fin (2 ^ b))
    (z : Fin (d + 1) → Fin (b * 2 ^ b) → Fin q → Bool)
    (hz : tlabel (fun _ _ => true) z = oneHot b y) :
    (fun i => 1 - chunkVal x z (hitRow b) (chunkList b) i) = 0 ↔ x = y := by
  constructor
  · intro h
    funext i
    have hi := congrFun h i
    rw [chunkVal_oneHot b x y z hz] at hi
    by_contra hne
    rw [if_neg hne] at hi
    simp at hi
  · rintro rfl
    funext i
    rw [chunkVal_oneHot b x x z hz]
    simp

end Instance

/-- **Finite core.**  Let `Γ` be a circuit of depth at most three over `ZMod m` with `d`-local
input wires that computes `f` of the product of `n` letters of `S4`, where `f` is not constant on
the coset `g V`.  If the word with `ρ` positions per row slot and `q` blocks per column slot fits
into `n` positions and the numerical condition of the engine holds for every number `L` of row
wires with `ρ L ≤ d · nIW`, then `(2^b)^b ≤ ⌈log₂ m⌉ (m · nMW + 2)`. -/
theorem core {m : ℕ} (hm : 2 ≤ m) {n d b : ℕ} (Γ : GCircuit m (Fin n → S4)) (hloc : Γ.Local d)
    (f : S4 → Bool) (g k₀ : S4) (hk : k₀ ∈ V4) (hne : f g ≠ f (g * k₀))
    (hΓ : ∀ w, Γ.out w = f (List.ofFn w).prod)
    (ρ q : ℕ) (hρ : 0 < ρ)
    (hlen : 2 + 3 ^ b * (2 * (b * (1 + 2 ^ b * (2 * ρ + 2 * (q * Qlen d)))) + 1) ≤ n)
    (hnum : ∀ L, ρ * L ≤ d * Γ.nIW →
      (2 ^ (d + 1) - 1) * (2 ^ d * (Nat.clog 2 m * ((d + 1) * L) + 2 * (b * 2 ^ b)) + 1) + d * L
        ≤ q) :
    (2 ^ b) ^ b ≤ Nat.clog 2 m * (m * Γ.nMW + 2) := by
  classical
  obtain ⟨l, s, hls, hlvs⟩ := orient f g k₀ hk hne Γ.negate
  set cells : List (Cell (Fin b → Fin (2 ^ b)) (d + 1) (b * 2 ^ b) q) :=
    prog (hitRow b) ρ (chunkList b) l s with hcells
  have hlen' : cells.length ≤ n := by
    rw [hcells, length_prog (hitRow b) ρ (chunkList b) (2 ^ b) (length_chunkList b)]
    exact hlen
  have key := tlocal_core hm Γ (X := Fin b → Fin (2 ^ b)) (k := b * 2 ^ b) (q := q) hρ hloc
    (fun p => (cellAt cells p).kind) (oneHot b)
    (fun r x z p => (cellAt cells p).eval r x z)
    (fun p hp r x y x' y' => Cell.eval_of_const hp r r x x' y y')
    (fun p τ hp r x y y' => Cell.eval_of_row hp r x y y')
    (fun p τ hp r hτ x y x' y' => Cell.eval_of_row_ne hp r hτ x x' y y')
    (fun p l i j hp r x y x' y' hy => Cell.eval_of_bit hp r x x' y y' hy)
    (fun r hr x y z hz => by
      have hprod : (List.ofFn (fun p : Fin n => (cellAt cells p).eval r x z)).prod =
          l * (if x = y then vv else 1) * s := by
        rw [prod_ofFn_cellAt r x z cells n hlen', hcells,
          ev_prog r x z (hitRow b) ρ (chunkList b) hr]
        congr 2
        exact if_congr (diag_oneHot b x y z hz) rfl rfl
      have hout := hΓ (fun p : Fin n => (cellAt cells p).eval r x z)
      rw [hprod] at hout
      unfold GCircuit.out at hout
      by_cases hxy : x = y
      · rw [if_pos hxy, hlvs] at hout
        constructor
        · intro _; exact hxy
        · intro _ h0
          rw [h0] at hout
          cases hn : Γ.negate <;> simp [hn] at hout
      · rw [if_neg hxy, mul_one, hls] at hout
        constructor
        · intro h0
          exfalso
          cases hn : Γ.negate <;> simp [hn, h0] at hout
        · intro h; exact absurd h hxy)
    hnum
  rwa [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin] at key

end DepthThree

#print axioms DepthThree.core
