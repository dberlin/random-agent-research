module

public import PrimaryPacking

@[expose] public section
noncomputable section
namespace SliceCore.Block.Joint.TwoList
open Classical Finset

variable {n k B m : ℕ}

/-- The diagonal spans the second coordinates of all points. Its third
coordinates avoid one additional point. The alphabets also have unused
letters for the off-diagonal test on the first two axes. -/
structure Diagonal (P : Prefix (I := Axis n) Fin.val k B m) where
  diag : Fin (k^2) → Fin (points k m)
  inject : ∀ i : Axis n, i.val < m → Function.Injective (fun v => P.p (diag v) i)
  spans : ∀ i : Axis n, i.val = 1 → ∀ z, ∃ v, P.p z i = P.p (diag v) i
  extra : Fin (points k m)
  outside : ∀ i : Axis n, i.val = 2 → 2 < m → ∀ v, P.p extra i ≠ P.p (diag v) i
  spare : ∀ i : Axis n, i.val < m → ∃ y, ∀ v, y ≠ P.p (diag v) i

#check Diagonal
end SliceCore.Block.Joint.TwoList
