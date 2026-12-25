module
public import PrimarySector
public import PencilLine
public import JointExponent
public import Mathlib.LinearAlgebra.Dual.Lemmas
@[expose] public section
noncomputable section
namespace SliceCore.Block.Joint.TwoList.AuxPencil
open Classical Finset FullPair

variable {F H L Z D B : Type} [Field F] {a : ℕ}

abbrev Cells (a : ℕ) := Fin a × Fin (a+1)
abbrev Mat (H : Type) (a : ℕ) (F : Type) := H × Bool → Cells a → F

def spread (p : Z → D) (q : Z → B) (c : L → D → F) (b : B) : L → Z → F :=
  fun l z => if q z = b then c l (p z) else 0

def spot (F : Type) [Field F] (l : L) (d : D) : L → D → F :=
  fun k i => if k = l then if i = d then 1 else 0 else 0

def row (F : Type) [Field F] (e : H × Fin (a-1)) : H × Bool → Fin a → F :=
  spot F (e.1,true) ⟨e.2,by omega⟩ - spot F (e.1,false) ⟨e.2.val+1,by omega⟩

def col (F : Type) [Field F] (a : ℕ) (e : H × (Unit ⊕ Unit ⊕ Fin a)) : H × Bool → Fin (a+1) → F :=
  match e.2 with
  | .inl _ => spot F (e.1,true) 0
  | .inr (.inl _) => spot F (e.1,false) (Fin.last a)
  | .inr (.inr j) => spot F (e.1,true) j.succ - spot F (e.1,false) j.castSucc

def traceAt (F : Type) [Field F] (a : ℕ) (h : H) : Mat H a F →ₗ[F] F :=
  ∑ i : Fin a, ((LinearMap.proj (i.castSucc : Fin (a+1)) : (Fin (a+1) → F) →ₗ[F] F).comp
    ((LinearMap.funLeft F F (Prod.mk i)).comp (LinearMap.proj (h,false))) +
    (LinearMap.proj i.succ).comp ((LinearMap.funLeft F F (Prod.mk i)).comp (LinearMap.proj (h,true))))

theorem trace_apply (h : H) (x : Mat H a F) :
    traceAt F a h x = ∑ i : Fin a, (x (h,false) (i,i.castSucc) + x (h,true) (i,i.succ)) := by
  simp [traceAt,LinearMap.sum_apply,LinearMap.funLeft]

private theorem spread_row (F : Type) [Field F] (h : H) (i : Fin (a-1)) (j : Fin (a+1)) :
    spread Prod.fst Prod.snd (row (a := a) F (h,i)) j =
      spot F (h,true) ((⟨i,by omega⟩,j) : Cells a) - spot F (h,false) ((⟨i.val+1,by omega⟩,j) : Cells a) := by
  funext l z
  by_cases hz : z.2 = j <;> simp [spread,row,spot,Prod.ext_iff,hz]; split_ifs <;> rfl

private theorem spread_col (F : Type) [Field F] (h : H) (i : Fin a) (j : Fin a) :
    spread Prod.snd Prod.fst (col F a (h,.inr (.inr j))) i =
      spot F (h,true) (i,j.succ) - spot F (h,false) (i,j.castSucc) := by
  funext l z
  by_cases hz : z.1 = i <;> simp [spread,col,spot,Prod.ext_iff,hz]; split_ifs <;> rfl

private theorem spread_boundary (F : Type) [Field F] (l : L) (i : Fin a) (j : Fin (a+1)) :
    spread Prod.snd Prod.fst (spot F l j) i = spot F l (i,j) := by
  funext k z
  by_cases hz : z.1 = i <;> simp [spread,spot,Prod.ext_iff,hz]; split_ifs <;> rfl

private theorem trace_spot (F : Type) [Field F] (h k : H) (b : Bool) (i : Fin a) (j : Fin (a+1)) :
    traceAt F a h (spot F (k,b) (i,j)) =
      if h = k then (if b then pencilRight F a i j else pencilLeft F a i j) else 0 := by
  rw [trace_apply]
  by_cases he : h = k
  · subst k
    rw [sum_eq_single i]
    · cases b <;> simp [spot,Prod.ext_iff,pencilRight,pencilLeft,eq_comm]
    · intro x _ ne; simp [spot,Prod.ext_iff,ne]
    · simp
  · simp [spot,Prod.ext_iff,he]

theorem trace_row (F : Type) [Field F] (k : H) (e : H × Fin (a-1)) (j : Fin (a+1)) :
    traceAt F a k (spread Prod.fst Prod.snd (row (a := a) F e) j) = 0 := by
  obtain ⟨h,i⟩ := e
  rw [spread_row, map_sub, trace_spot, trace_spot]
  simp [pencilRight,pencilLeft,Fin.ext_iff]

theorem trace_col (F : Type) [Field F] (k : H) (e : H × (Unit ⊕ Unit ⊕ Fin a)) (i : Fin a) :
    traceAt F a k (spread Prod.snd Prod.fst (col F a e) i) = 0 := by
  rcases e with ⟨h,x|x|j⟩
  · unfold col; rw [spread_boundary,trace_spot]; simp [pencilRight,Fin.ext_iff]
  · unfold col; rw [spread_boundary,trace_spot]; simp [pencilLeft,Fin.ext_iff,Nat.ne_of_gt i.isLt]
  · rw [spread_col,map_sub,trace_spot,trace_spot]; simp [pencilRight,pencilLeft]

/-- Dual separation converts the row and column overlaps into full coverage of
all simultaneous trace kernels, without any characteristic restriction. -/
theorem matrix_mem [Fintype H] (ha : 0 < a) (M : Submodule F (Mat H a F))
    (rr : ∀ e j, spread Prod.fst Prod.snd (row (a := a) (H := H) F e) j ∈ M)
    (cc : ∀ e i, spread Prod.snd Prod.fst (col (H := H) F a e) i ∈ M)
    (x : Mat H a F) (hx : ∀ h, traceAt F a h x = 0) : x ∈ M := by
  by_contra no
  obtain ⟨χ,nz,kill⟩ := Submodule.exists_le_ker_of_notMem no
  let u (h : H) (b : Bool) (i : Fin a) (j : Fin (a+1)) := χ (spot F (h,b) (i,j))
  have eqs (h : H) : PencilEq (u h false) (u h true) := by
    constructor
    · intro i j
      have q := LinearMap.mem_ker.mp (kill (rr (h,i) j))
      rw [spread_row,map_sub,sub_eq_zero] at q; exact q
    · intro i j
      have q := LinearMap.mem_ker.mp (kill (cc (h,.inr (.inr j)) i))
      rw [spread_col,map_sub,sub_eq_zero] at q; exact q
    · intro i
      have q := LinearMap.mem_ker.mp (kill (cc (h,.inl ()) i))
      unfold col at q; rw [spread_boundary] at q; exact q
    · intro i
      have q := LinearMap.mem_ker.mp (kill (cc (h,.inr (.inl ())) i))
      unfold col at q; rw [spread_boundary] at q; exact q
  have expand : x = ∑ l, ∑ z, x l z • spot F l z := by
    funext l z
    simp [spot,mul_ite]
  apply nz
  rw [expand,map_sum,Fintype.sum_prod_type]
  apply sum_eq_zero
  intro h _
  obtain ⟨c,⟨p,r⟩,_⟩ := (pencil_iff ha).mp (eqs h)
  have val (b : Bool) (i : Fin a) (j : Fin (a+1)) :
      χ (spot F (h,b) (i,j)) = c * (if b then pencilRight F a i j else pencilLeft F a i j) := by
    cases b
    · exact congrFun (congrFun p i) j
    · exact congrFun (congrFun r i) j
  rw [Fintype.sum_bool]
  simp only [map_sum,map_smul,smul_eq_mul,Fintype.sum_prod_type,val,Bool.false_eq_true,ite_false,
    ite_true,pencilRight,pencilLeft,mul_ite,mul_zero,mul_one,Fintype.sum_ite_eq']
  have t := hx h
  rw [trace_apply,sum_add_distrib,add_comm] at t
  rw [← sum_mul,← sum_mul,← add_mul,t,zero_mul]

#check matrix_mem
#print axioms matrix_mem
end SliceCore.Block.Joint.TwoList.AuxPencil
