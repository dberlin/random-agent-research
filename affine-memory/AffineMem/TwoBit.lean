module

public import AffineMem.Theorem2

/-! # The two-bit source of Section 4 (definitions)

Blocks `x, y, x+y, (x,y), (x,y)`, budgets `w = (0,0,0,1)`. -/

@[expose] public section

namespace AffineMemory

open Finset Module

/-- Block sizes `1,1,1,2,2`. -/
def tbSize (i : Fin 5) : ℕ := if (i : ℕ) < 3 then 1 else 2

/-- Coordinates of the five blocks. -/
abbrev tbκ : Fin 5 → Type := fun i => Fin (tbSize i)

/-- The observation map `(x,y) ↦ (x, y, x+y, (x,y), (x,y))`. -/
def tbEnc : (Fin 2 → ZMod 2) →ₗ[ZMod 2] Blocks tbκ where
  toFun u := fun i j =>
    if (i : ℕ) = 0 then u 0 else if (i : ℕ) = 1 then u 1 else if (i : ℕ) = 2 then u 0 + u 1
    else if (j : ℕ) = 0 then u 0 else u 1
  map_add' u v := by
    funext i j
    simp only [Pi.add_apply]
    split_ifs <;> ring
  map_smul' c u := by
    funext i j
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    split_ifs <;> ring

/-- The two-bit source: the law of `(x, y, x+y, (x,y), (x,y))` for independent fair bits. -/
def tbC : Submodule (ZMod 2) (Blocks tbκ) := LinearMap.range tbEnc

/-- Budgets `w = (0,0,0,1)`: only the last cut (cut 4) has a positive budget. -/
def tbW : ℕ → ℕ := fun j => if j = 4 then 1 else 0

/-- For a law `R` of a pair `U = (X,Y)` in a binary space `G` and a labelling `f`:
`S - h - H(f(U))` with `S = H(X)+H(Y)+H(X+Y)`, `h = H(U)`; the bracket of equation (7). -/
noncomputable def tbObj {G : Type} [Fintype G] [AddCommGroup G] {m : ℕ} (R : G × G → ℝ)
    (f : G × G → Fin m) : ℝ :=
  entropyBits (pushLaw Prod.fst R) + entropyBits (pushLaw Prod.snd R) +
    entropyBits (pushLaw (fun p : G × G => p.1 + p.2) R) - entropyBits R -
      entropyBits (pushLaw f R)

end AffineMemory
