module

public import JointBasis
public import JointPacked
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Fintype.Perm

@[expose] public section
noncomputable section
namespace SliceCore.Block.Joint
open Classical Finset

variable {m n q M : ℕ}

/-- Only the second width exceeds its restored allowance: `4*q*M` instead of `2*q`. -/
private theorem widths_volume (hm : 2 ≤ m) (hq : 0 < q) (hM : 0 < M) :
    ∏ i ∈ range m, width q M i ≤ 2*M * boxVolume q M m := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    match m with
    | 0 | 1 => omega
    | 2 =>
      rw [prod_range_succ, prod_range_succ, prod_range_zero, one_mul, width, width,
        height, limit, mul_one, boxVolume, show 2*M * (2*q)^2 = 2*q * (4*q*M) by ring,
        mul_le_mul_iff_left₀ (by positivity)]
      have hs := (Nat.le_mul_of_pos_right _ (Nat.sqrt_pos.mpr hq)).trans (Nat.sqrt_le q)
      omega
    | j+3 =>
      rw [prod_range_succ, boxVolume, ← mul_assoc (2*M)]
      exact Nat.mul_le_mul (ih (j+2) (by omega) (by omega)) (Nat.le_add_right (height q M (j+1)) q)

/-- Record a sorting permutation and the zero-based letters in that order.
Ties require no uniqueness, and the code need not exhaust the widths. -/
theorem region_volume (hm : 2 ≤ m) (hq : 0 < q) (hM : 0 < M) :
    #{z : Positions m n | FitsWidths positionIndex q M z} ≤
      m.factorial * (2*M * boxVolume q M m) := by
  let S := univ.filter (fun z : Positions m n => FitsWidths positionIndex q M z)
  let v (z : S) (a : Fin m) := positionIndex a (z.val a)
  let σ (z : S) := Tuple.sort (v z)
  have bound (z : S) (i : Fin m) : (z.val (σ z i)).val < width q M i.val :=
    (order_count_iff (v z) i (width q M i.val)).mp ((mem_filter.mp z.property).2 i)
  let encode (z : S) : Equiv.Perm (Fin m) × (∀ i : Fin m, Fin (width q M i.val)) :=
    (σ z, fun i => ⟨(z.val (σ z i)).val, bound z i⟩)
  have inj : Function.Injective encode := by
    intro z w he
    have hs : σ z = σ w := congrArg Prod.fst he
    apply Subtype.ext
    funext a
    obtain ⟨i,rfl⟩ := (σ z).surjective a
    have hi : (z.val (σ z i)).val = (w.val (σ w i)).val :=
      congrArg (@Fin.val (width q M i.val)) (congrFun (congrArg Prod.snd he) i)
    rw [← hs] at hi
    exact Fin.ext hi
  have card := Fintype.card_le_of_injective encode inj
  simp only [Fintype.card_coe, Fintype.card_prod, Fintype.card_perm, Fintype.card_pi,
    Fintype.card_fin] at card
  apply card.trans
  apply Nat.mul_le_mul_left
  rw [← Finset.prod_range (width q M)]
  exact widths_volume hm hq hM

#check region_volume
#print axioms region_volume
end SliceCore.Block.Joint
