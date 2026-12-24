module

public import PairKernel

@[expose] public section
noncomputable section
namespace SliceCore.Block.FullPair
open Classical Module

variable {F : Type} [Field F] {a : ℕ}

/-- The two slices `[I 0]` and `[0 I]` of the rectangular pencil. -/
def pencilLeft (F : Type) [Field F] (a : ℕ) (i : Fin a) (j : Fin (a+1)) : F :=
  if j = i.castSucc then 1 else 0

def pencilRight (F : Type) [Field F] (a : ℕ) (i : Fin a) (j : Fin (a+1)) : F :=
  if j = i.succ then 1 else 0

/-- The row overlaps are repeated in every column. The column overlaps
and the two boundary equations are repeated in every row. -/
structure PencilEq (P R : Fin a → Fin (a+1) → F) : Prop where
  row (i : Fin (a-1)) (j : Fin (a+1)) : R ⟨i, by omega⟩ j = P ⟨i.val+1, by omega⟩ j
  col (i j : Fin a) : R i j.succ = P i j.castSucc
  first (i : Fin a) : R i 0 = 0
  last (i : Fin a) : P i (Fin.last a) = 0

variable {P R : Fin a → Fin (a+1) → F}

/-- The overlap equations propagate an entry along its whole diagonal. -/
private theorem PencilEq.shift (h : PencilEq P R) (i : Fin a) (j : Fin (a+1))
    (n : ℕ) (k : Fin a) (l : Fin (a+1)) (hk : k.val = i.val + n)
    (hl : l.val = j.val + n) : P k l = P i j := by
  induction n generalizing k l with
  | zero => rw [show k = i from Fin.ext (by omega), show l = j from Fin.ext (by omega)]
  | succ n ih =>
    let x : Fin (a-1) := ⟨i.val+n, by omega⟩
    let y : Fin a := ⟨j.val+n, by omega⟩
    calc
      P k l = P ⟨x.val+1, by omega⟩ y.succ := congrArg₂ P (Fin.ext hk) (Fin.ext hl)
      _ = R ⟨x, by omega⟩ y.succ := (h.row x y.succ).symm
      _ = P ⟨x, by omega⟩ y.castSucc := h.col _ _
      _ = P i j := ih _ _ rfl rfl

/-- The coefficient is the top left entry of the first slice. -/
theorem PencilEq.scalar (h : PencilEq P R) (ha : 0 < a) :
    P = P ⟨0, ha⟩ 0 • pencilLeft F a ∧ R = P ⟨0, ha⟩ 0 • pencilRight F a := by
  have left : P = P ⟨0, ha⟩ 0 • pencilLeft F a := by
    funext i j
    simp only [Pi.smul_apply, smul_eq_mul, pencilLeft, Fin.ext_iff, Fin.val_castSucc]
    split
    · rw [mul_one]
      exact h.shift ⟨0, ha⟩ 0 i.val i j (by simp) (by simp_all)
    rw [mul_zero]
    by_cases lt : i.val < j.val
    · let k : Fin a := ⟨i.val + (a-j.val), by omega⟩
      exact (h.shift i j (a-j.val) k (Fin.last a) rfl (by simp; omega)).symm.trans (h.last k)
    · let x : Fin (a-1) := ⟨i.val-j.val-1, by omega⟩
      rw [h.shift ⟨x.val+1, by omega⟩ 0 j.val i j (by dsimp [x]; omega) (by simp),
          ← h.row x, h.first]
  refine ⟨left, ?_⟩
  funext i j
  cases j using Fin.cases with
  | zero => simp [h.first, pencilRight, Fin.ext_iff]
  | succ j =>
    rw [h.col, congrFun (congrFun left i) j.castSucc]
    simp [pencilLeft, pencilRight]

/-- Every multiple satisfies all four families, in arbitrary characteristic. -/
theorem pencil_scalar (a : ℕ) (c : F) :
    PencilEq (c • pencilLeft F a) (c • pencilRight F a) := by
  constructor
  · intro i j
    simp [pencilLeft, pencilRight, Fin.ext_iff]
  · intro i j
    simp [pencilLeft, pencilRight]
  · intro i
    simp [pencilRight, Fin.ext_iff]
  · intro i
    simp [pencilLeft, Fin.ext_iff, Nat.ne_of_gt i.isLt]

/-- Exactly one scalar gives both slices; this includes the case `a = 1`. -/
theorem pencil_iff (ha : 0 < a) : PencilEq P R ↔
    ∃! c : F, P = c • pencilLeft F a ∧ R = c • pencilRight F a := by
  constructor
  · intro h
    refine ⟨P ⟨0, ha⟩ 0, h.scalar ha, ?_⟩
    intro c hc
    simpa [pencilLeft, Fin.ext_iff] using (congrFun (congrFun hc.1 ⟨0, ha⟩) 0).symm
  · rintro ⟨c, ⟨rfl, rfl⟩, _⟩
    exact pencil_scalar a c

/-- The two batches have `a-1` and `a+2` equations respectively, each
with the other axis free. The first two slots of the latter are boundaries. -/
def pencilMap (F : Type) [Field F] (a : ℕ) :
    ((Fin a → Fin (a+1) → F) × (Fin a → Fin (a+1) → F)) →ₗ[F]
      ((Fin (a-1) → Fin (a+1) → F) × (Fin a → Fin (a+2) → F)) where
  toFun p := (fun i j => p.2 ⟨i, by omega⟩ j - p.1 ⟨i.val+1, by omega⟩ j,
    fun i => Fin.cons (p.2 i 0) (Fin.cons (p.1 i (Fin.last a))
      (fun j : Fin a => p.2 i j.succ - p.1 i j.castSucc)))
  map_add' := by
    intro p q
    refine Prod.ext ?_ ?_
    · funext i j; simp [add_sub_add_comm]
    · funext i j
      cases j using Fin.cases with
      | zero => simp
      | succ j => cases j using Fin.cases <;> simp [add_sub_add_comm]
  map_smul' := by
    intro c p
    refine Prod.ext ?_ ?_
    · funext i j; simp [mul_sub]
    · funext i j
      cases j using Fin.cases with
      | zero => simp
      | succ j => cases j using Fin.cases <;> simp [mul_sub]

theorem pencilMap_eq_zero : pencilMap F a (P, R) = 0 ↔ PencilEq P R := by
  constructor
  · intro h
    have row := congrArg Prod.fst h
    have col := congrArg Prod.snd h
    constructor
    · intro i j; simpa [pencilMap, sub_eq_zero] using congrFun (congrFun row i) j
    · intro i j; simpa [pencilMap, sub_eq_zero] using congrFun (congrFun col i) j.succ.succ
    · intro i; simpa [pencilMap] using congrFun (congrFun col i) 0
    · intro i; simpa [pencilMap] using congrFun (congrFun col i) (0 : Fin (a+1)).succ
  · intro h
    refine Prod.ext ?_ ?_
    · funext i j; simp [pencilMap, h.row]
    · funext i j
      cases j using Fin.cases with
      | zero => simp [pencilMap, h.first]
      | succ j => cases j using Fin.cases <;> simp [pencilMap, h.last, h.col]

theorem pencil_ker (F : Type) [Field F] (ha : 0 < a) :
    LinearMap.ker (pencilMap F a) = F ∙ (pencilLeft F a, pencilRight F a) := by
  ext ⟨P, R⟩
  rw [LinearMap.mem_ker, pencilMap_eq_zero, Submodule.mem_span_singleton]
  constructor
  · intro h
    exact ⟨P ⟨0, ha⟩ 0, Prod.ext (h.scalar ha).1.symm (h.scalar ha).2.symm⟩
  · rintro ⟨c, hc⟩
    rw [← pencilMap_eq_zero, ← hc]
    exact pencilMap_eq_zero.mpr (pencil_scalar a c)

theorem pencil_finrank (F : Type) [Field F] (ha : 0 < a) :
    finrank F (LinearMap.ker (pencilMap F a)) = 1 := by
  rw [pencil_ker F ha]
  apply finrank_span_singleton
  intro h
  have e := congrFun (congrFun (congrArg Prod.fst h) ⟨0, ha⟩) 0
  simp [pencilLeft] at e

/-- All scalar equations are independent, leaving one free entry per pair. -/
theorem pencil_count (F : Type) [Field F] (ha : 0 < a) :
    finrank F (LinearMap.range (pencilMap F a)) = (a-1)*(a+1) + (a+2)*a ∧
    (a-1)*(a+1) + (a+2)*a + 1 = 2*a*(a+1) := by
  have count : (a-1)*(a+1) + (a+2)*a + 1 = 2*a*(a+1) := by
    obtain ⟨b, rfl⟩ := Nat.exists_eq_succ_of_ne_zero ha.ne'
    simp only [Nat.succ_sub_one, Nat.succ_eq_add_one]
    ring
  refine ⟨?_, count⟩
  have dim := (pencilMap F a).finrank_range_add_finrank_ker
  rw [pencil_finrank F ha, finrank_prod] at dim
  simp only [finrank_pi_fintype, finrank_self, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, smul_eq_mul, mul_one] at dim
  apply Nat.add_right_cancel (m := 1)
  rw [dim, count]
  ring

#check PencilEq.scalar
#print axioms PencilEq.scalar
#check pencil_iff
#print axioms pencil_iff
#check pencilMap_eq_zero
#print axioms pencilMap_eq_zero
#check pencil_ker
#print axioms pencil_ker
#check pencil_finrank
#print axioms pencil_finrank
#check pencil_count
#print axioms pencil_count
end SliceCore.Block.FullPair
