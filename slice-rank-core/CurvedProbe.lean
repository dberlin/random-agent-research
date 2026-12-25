module

public import AxisComplement
public import TripleCover
public import TripleError
public import ProbeCount

@[expose] public section
noncomputable section
namespace SliceCore.Block.TensorBasis
open Classical Module
variable {F : Type} [Field F] {m n p q : ℕ}
  {X : Submodule F (Fin m → F)} {Y : Submodule F (Fin n → F)} {Z : Submodule F (Fin p → F)}

def retained (A : AxisCut X) (B : AxisCut Y) (C : AxisCut Z)
    (i : Grid A.size B.size C.size) : Grid m n p := (A.keep i.1,B.keep i.2.1,C.keep i.2.2)

def raw (i : Key m n p) : Dual F (Grid m n p → F) := LinearMap.proj (key.symm i)

def indices (U : Submodule F (Grid m n p → F)) : Set (Grid m n p) :=
  {i | key i ∈ probePivots raw U}

theorem out_zero (A : AxisCut X) (B : AxisCut Y) (C : AxisCut Z)
    (T : Grid m n p → F) (i : Grid A.size B.size C.size)
    (zero : ∀ j ≤ retained A B C i, T j = 0) : tripleMap A.out B.out C.out T i = 0 := by
  apply A.local_zero (fun a => B.out (fun b => C.out (fun c => T (a,b,c)) i.2.2) i.2.1) i.1
  intro a ha
  apply B.local_zero
  intro b hb
  apply C.local_zero
  exact fun c hc => zero (a,b,c) ⟨ha,hb,hc⟩

private theorem out_interpolate (A : AxisCut X) (B : AxisCut Y) (C : AxisCut Z)
    {U : Submodule F (Grid m n p → F)} (down : IsLowerSet (indices U))
    (f : Grid A.size B.size C.size → F) :
    ∃ T ∈ U, ∀ i, retained A B C i ∈ indices U → tripleMap A.out B.out C.out T i = f i := by
  let E := tripleMap A.ext B.ext C.ext f
  obtain ⟨T,eq⟩ := pivotRestriction_surjective raw U (fun j => E (key.symm j.val))
  refine ⟨T.val,T.property,fun i hi => ?_⟩
  have zero := out_zero A B C (T.val - E) i fun j hj => by
    have e := congrFun eq ⟨key j,down hj hi⟩
    exact sub_eq_zero.mpr e
  rw [map_sub,Pi.sub_apply,sub_eq_zero] at zero
  exact zero.trans (congrFun (tripleMap_out_ext A B C f) i)

private theorem restrict_sum (A : AxisCut X) (B : AxisCut Y) (C : AxisCut Z)
    (c : Key m n p → F) (f : Grid A.size B.size C.size → F) :
    ∑ i, c (key (retained A B C i)) * f i =
    ∑ j, c j * raw j (tripleMap A.ext B.ext C.ext f) := by
  let e := fun i => key (retained A B C i)
  have inj : Function.Injective e := by
    intro i j eq
    have h := key.injective eq
    exact Prod.ext (A.keep.injective (congrArg Prod.fst h))
      (Prod.ext (B.keep.injective (congrArg (fun t => t.2.1) h))
        (C.keep.injective (congrArg (fun t => t.2.2) h)))
  apply Fintype.sum_of_injective e inj
  · intro j hj
    obtain ⟨a,rfl⟩ := key.surjective j
    apply mul_eq_zero_of_right
    apply tripleMap_ext_off A B C f a
    rintro ⟨⟨u,hu⟩,⟨v,hv⟩,⟨w,hw⟩⟩
    exact hj ⟨(u,v,w),congrArg key (Prod.ext hu (Prod.ext hv hw))⟩
  · intro i
    exact congrArg (c (e i) * ·) (tripleMap_ext_keep A B C f i.1 i.2.1 i.2.2).symm

/-- The common set is fixed before choosing the system or its singleton dimensions. -/
def region (m n p q : ℕ) : Finset (Grid m n p) := Finset.univ.filter fun i =>
  let x := i.1.val+1
  let y := i.2.1.val+1
  let z := i.2.2.val+1
  inArm q x y z ∨ inArm q y z x ∨ inArm q z x y

theorem region_card (m n p q : ℕ) :
    ((region m n p q).card : ℝ) ≤ Nat.choose (2*q+1) 3 + 12/35 * √(8/27) * (q : ℝ)^3 * √q := by
  let index (i : Grid m n p) := (i.1.val+1,i.2.1.val+1,i.2.2.val+1)
  have inj : Function.Injective index := by
    rintro ⟨i,j,k⟩ ⟨u,v,w⟩ h
    simpa [index, Fin.val_inj] using h
  rw [← Finset.card_image_of_injective _ inj]
  refine (probe_count 8 q _ ?_).trans_eq (by norm_num)
  intro x y z h
  obtain ⟨i,hi,e⟩ := Finset.mem_image.mp h
  simp only [index,Prod.mk.injEq] at e
  obtain ⟨rfl,rfl,rfl⟩ := e
  exact ⟨Nat.succ_pos _,Nat.succ_pos _,Nat.succ_pos _,(Finset.mem_filter.mp hi).2⟩

variable {S U : Submodule F (Grid m n p → F)}

/-- The quotient interpolation, annihilation, arm and pullback arguments on
one actual tensor space. Any representation failing globally fails on the region. -/
theorem Presentation.detect (H : Presentation S U q) (down : IsLowerSet (indices U))
    {T : Grid m n p → F} (bad : T ∉ S) (aug : U = S ⊔ Submodule.span F {T}) :
    ∀ V ∈ S, ∃ i ∈ region m n p q, T i ≠ V i := by
  obtain ⟨A⟩ := axis_cut H.X
  obtain ⟨B⟩ := axis_cut H.Y
  obtain ⟨C⟩ := axis_cut H.Z
  let O := tripleMap A.out B.out C.out
  let D := Finset.univ.filter fun i => retained A B C i ∈ indices U
  have lower : IsLowerSet (D : Set (Grid A.size B.size C.size)) := by
    intro i j le hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,down
      (show retained A B C j ≤ retained A B C i from
        ⟨A.keep.monotone le.1,B.keep.monotone le.2.1,C.keep.monotone le.2.2⟩)
      (Finset.mem_filter.mp hi).2⟩
  obtain ⟨P,Q,R,G,expand,xy,xz,yz⟩ := H.projected A B C
  have interp : TensorInterpolates D P Q R G := by
    intro f
    obtain ⟨t,ht,eq⟩ := out_interpolate A B C down f
    obtain ⟨u,v,w,r,h⟩ := expand t ht
    exact ⟨u,v,w,r,fun i j k hi => (eq (i,j,k) (Finset.mem_filter.mp hi).2).symm.trans (h i j k)⟩
  have inj : Function.Injective (fun v => fun i => raw (F := F) (m := m) (n := n) (p := p) i v) :=
    fun _ _ eq => funext fun i => congrFun eq (key i)
  obtain ⟨c,support,kill,unit⟩ := normalProbe raw inj S T bad
  rw [← aug] at support
  let L := fun i => c (key (retained A B C i))
  have supp (i) (nz : L i ≠ 0) : i ∈ D :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _,Classical.byContradiction fun h => nz (support _ h)⟩
  have eq (v) : ∑ i, L i * O v i = ∑ j, c j * raw j v := by
    rw [show L = (fun i => c (key (retained A B C i))) from rfl,restrict_sum]
    have h := kill _ (H.correction A B C v)
    simp only [map_sub,mul_sub,Finset.sum_sub_distrib,sub_eq_zero] at h
    exact h.symm
  have ann (f) (hf : ∃ v ∈ S, O v = f) : ∑ i, L i * f i = 0 := by
    obtain ⟨v,hv,rfl⟩ := hf
    exact (eq v).trans (kill v hv)
  intro V hv
  by_contra! same
  have zero : ∑ i, L i * O (T - V) i = 0 := by
    apply Finset.sum_eq_zero
    intro i _
    by_cases ne : L i = 0
    · rw [ne,zero_mul]
    apply mul_eq_zero_of_right
    apply out_zero
    intro j le
    apply sub_eq_zero.mpr
    apply same
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,interp.arms lower L supp
      (fun l u => ann _ (xy l u)) (fun l v => ann _ (xz l v)) (fun l w => ann _ (yz l w))
      (x := i.1) (y := i.2.1) (k := i.2.2) ne H.budget
      (X := j.1.val+1) (Y := j.2.1.val+1) (Z := j.2.2.val+1)
      (by have h := (show j.1.val ≤ (A.keep i.1).val from le.1).trans (A.bound _); omega)
      (by have h := (show j.2.1.val ≤ (B.keep i.2.1).val from le.2.1).trans (B.bound _); omega)
      (by have h := (show j.2.2.val ≤ (C.keep i.2.2).val from le.2.2).trans (C.bound _); omega)⟩
  rw [eq] at zero
  simp only [map_sub,mul_sub,Finset.sum_sub_distrib,unit,kill V hv,sub_zero] at zero
  exact one_ne_zero zero

#check region_card
#print axioms region_card
#check Presentation.detect
#print axioms Presentation.detect
end SliceCore.Block.TensorBasis
