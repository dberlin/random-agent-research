module

public import BandGeometryPrice
public import Mathlib.Data.Nat.Log

@[expose] public section
noncomputable section
namespace SliceCore.Block.Band.Geometry
open Classical Finset TensorBasis SliceCore.Block.Band.Lattice

variable {C q L i k m p d : ℕ}

/-- The stopping rule of Theorem 18 holds by shell `⌊log₂ q⌋`, even allowing
`L = q+1`. For `q = 0` this uses the convention `Nat.log 2 0 = 0`. -/
theorem dyadic_log_stop (hl : L ≤ q+1) (hi : Nat.log 2 q ≤ i) :
    dyadicWidth i * L ≤ 1 := by
  have cap : L ≤ 2 ^ (i+1) := hl.trans (Nat.lt_pow_succ_log_self (by decide : 1 < 2) q |>.trans_le
    (Nat.pow_le_pow_right (by decide) (Nat.succ_le_succ hi)))
  have le : (L : ℝ) ≤ 2 ^ (i+1) := by exact_mod_cast cap
  rw [pow_succ] at le
  have half : dyadicWidth i * 2 ^ i ≤ 1 / 2 := by
    rw [dyadicWidth,div_mul_cancel₀ _ (by positivity)]
    obtain ⟨_,a,b,c,e⟩ := constants
    linarith only [a,b,c,e]
  linarith only [half,mul_le_mul_of_nonneg_left le (dyadicWidth_bounds i).1]

private theorem empty_part (hl : L ≤ q+1) (hk : Nat.log 2 q + 2 ≤ k) (a b : ℝ) :
    omitted L (part k) a b = ∅ := by
  obtain ⟨i,rfl⟩ : ∃ i, k = i+2 := ⟨k-2,by omega⟩
  apply eq_empty_iff_forall_notMem.mpr
  rintro ⟨x,y⟩ h
  obtain ⟨hx,hy,sum,u,v,s⟩ := mem_omitted.mp h
  have tail : (x,y) ∈ omitted L (tailPortion (dyadicWidth i)) a b :=
    mem_omitted.mpr ⟨hx,hy,sum,u,v,((part_iff _ _ _ _).mp s).1⟩
  rw [omitted_tail_empty (dyadic_log_stop hl (by omega : Nat.log 2 q ≤ i))] at tail
  exact notMem_empty _ tail

/-- An active arm either belongs to the uncompressed zeroth band or has
room for two positive low coordinates and a portion before the cutoff. -/
private theorem arm_active {r x y z : ℕ} (hr : r ≠ 0) (hx : 0 < x) (hy : 0 < y)
    (h : arm C q r k x y z) :
    0 < q ∧ ((r ≤ 1 ∧ k = 0) ∨ (1 < r ∧ 2 ≤ q ∧ k < Nat.log 2 q + 2)) := by
  obtain ⟨left,right,sum,s⟩ := h
  have hq : 0 < q := by omega
  refine ⟨hq,?_⟩
  split at s
  · exact Or.inl ⟨by omega,s⟩
  have bound := positive_side (C := C) hq (by omega : 0 < r-1)
  refine Or.inr ⟨by omega,by omega,?_⟩
  by_contra! hk
  have e : (x,y) ∈ omitted (side C q (r-1)) (part k) 0 0 :=
    mem_omitted.mpr ⟨hx,hy,sum,by simpa,by simpa,s⟩
  rw [empty_part side_le hk] at e
  exact notMem_empty _ e

/-- Rows zero and one (cube and initial band) use only column zero. No row
is active for `q = 0`, and no positive band is active for `q = 1`. -/
theorem active_stage {a : Index q} (h : (cells C q m p d a).Nonempty) :
    0 < q ∧ ((a.1.val ≤ 1 ∧ a.2.val = 0) ∨
      (1 < a.1.val ∧ 2 ≤ q ∧ a.2.val < Nat.log 2 q + 2)) := by
  obtain ⟨t,ht⟩ := h
  rw [mem_cells,holds] at ht
  split at ht
  · exact ⟨by omega,Or.inl ⟨by omega,ht.1⟩⟩
  rename_i hr
  rcases ht with h|h|h <;> exact arm_active hr (Nat.succ_pos _) (Nat.succ_pos _) h

/-- Empty padded columns have no cells and pay only the formal generator
allowance in `price`, not a new nonempty portion of the construction. -/
theorem padded_stage (C m p d : ℕ) (a : Index q) (hk : Nat.log 2 q + 2 ≤ a.2.val) :
    cells C q m p d a = ∅ ∧ price C q a = 3*q^2 := by
  constructor
  · exact not_nonempty_iff_eq_empty.mp fun h => by have := active_stage h; omega
  · have hz : a.2.val ≠ 0 := by omega
    have e := empty_part (side_le (C := C) (n := a.1.val-1)) hk
    simp [price,priceAt,hz,rate,charge,retainedSites,savedSites,e]

/-- The number of nonempty portions in each actual row, counting all three
arms together as in Theorem 18. The estimate is uniform in grid dimensions
and includes the last band and all padding of the rectangular index type. -/
theorem active_portions (C q m p d : ℕ) (r : Fin (Nat.sqrt q + 2)) :
    (univ.filter fun k : Fin (2 * Nat.sqrt q + 2) =>
      (cells C q m p d (r,k)).Nonempty).card ≤ 2 * Nat.log 2 (2*q) := by
  rw [← card_range (2 * Nat.log 2 (2*q))]
  apply card_le_card_of_injOn Fin.val
  · intro k hk
    obtain ⟨hq,h⟩ := active_stage (mem_filter.mp hk).2
    apply mem_range.mpr
    rw [mul_comm 2 q,Nat.log_mul_base (by decide : 1 < 2) hq.ne']
    change (r.val ≤ 1 ∧ k.val = 0) ∨ (1 < r.val ∧ 2 ≤ q ∧ k.val < Nat.log 2 q + 2) at h
    omega
  · exact fun _ _ _ _ h => Fin.ext h

#check dyadic_log_stop
#print axioms dyadic_log_stop
#check active_stage
#print axioms active_stage
#check padded_stage
#print axioms padded_stage
#check active_portions
#print axioms active_portions
end SliceCore.Block.Band.Geometry
