module

public import CurvedProbe
public import BandGeometryProbe

@[expose] public section
noncomputable section
namespace SliceCore.Block.TensorBasis
open Classical Module Band.Geometry

/-- Use the arm bound at the residual budget, *before* restoring the singleton
coordinates. This retains their contribution even when a corrected coordinate
is much smaller than its leading entry. -/
private theorem restore_arm {q s b a₁ a₂ a₃ x y z X Y Z : ℕ}
    (sum : a₁+a₂+a₃ = s) (small : s ≤ q) (b₁ : b ≤ a₂+a₃) (b₂ : b ≤ a₁+a₃)
    (px : 0 < x) (py : 0 < y) (pz : 0 < z)
    (hx : X ≤ a₁+x) (hy : Y ≤ a₂+y) (hz : Z ≤ a₃+z)
    (arm : inArm (q-s) x y z) :
    (X ≤ 2*q ∧ Y ≤ 2*q ∧ Z ≤ 2*q) ∨ high 8 q s b X Y Z := by
  unfold inArm at arm
  by_cases h : x+y+z ≤ 2*(q-s)+1
  · exact .inl ⟨by omega,by omega,by omega⟩
  have l : s+x+y ≤ q+1 := by
    by_contra! big
    rw [Nat.sub_eq_zero_of_le (by omega : q-s+1-x ≤ y)] at arm
    have pos : 0 < 27*(x+y+z-(2*(q-s)+1))^2 := by
      have : 0 < x+y+z-(2*(q-s)+1) := by omega
      positivity
    simp at arm
    omega
  by_cases low : Z ≤ 2*q
  · exact .inl ⟨by omega,by omega,low⟩
  refine .inr ⟨by omega,s+x+y,l,by omega,by omega,by omega,?_⟩
  rw [show q+1-(s+x+y) = q-s+1-x-y by omega]
  exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega :
    Z-2*q ≤ x+y+z-(2*(q-s)+1)) _)).trans arm

theorem restore_band {q a b c x y z X Y Z : ℕ} (small : a+b+c ≤ q)
    (px : 0 < x) (py : 0 < y) (pz : 0 < z)
    (hx : X ≤ a+x) (hy : Y ≤ b+y) (hz : Z ≤ c+z)
    (arms : inArm (q-(a+b+c)) x y z ∨ inArm (q-(a+b+c)) y z x ∨
      inArm (q-(a+b+c)) z x y) : required 8 q (a+b+c) (pair a b c) X Y Z := by
  have ab : pair a b c ≤ a+b := min_le_left _ _
  have ac : pair a b c ≤ a+c := (min_le_right _ _).trans (min_le_left _ _)
  have bc : pair a b c ≤ b+c := (min_le_right _ _).trans (min_le_right _ _)
  rcases arms with arm|arm|arm
  · exact (restore_arm rfl small bc ac px py pz hx hy hz arm).imp_right Or.inl
  · rcases restore_arm (by omega) small (by omega : pair a b c ≤ c+a)
      (by omega : pair a b c ≤ b+a) py pz px hy hz hx arm with ⟨u,v,w⟩|e
    · exact Or.inl ⟨w,u,v⟩
    exact Or.inr (Or.inr (Or.inr e))
  · have arm' : inArm (q-(a+b+c)) x z y := by
      unfold inArm at *
      rwa [Nat.add_comm x z, Nat.sub_right_comm _ x z]
    rcases restore_arm (by omega) small (by omega : pair a b c ≤ c+b) ab px pz py hx hz hy arm'
      with ⟨u,v,w⟩|e
    · exact Or.inl ⟨u,w,v⟩
    exact Or.inr (Or.inr (Or.inl e))

variable {F : Type} [Field F] {m n p q : ℕ} {S U : Submodule F (Grid m n p → F)}

/-- A separating normal on the augmented pivots descends to the quotient.
Its support pulls back into the system-dependent bands. Initial faithfulness
is needed for the price of compression, not for detection. -/
theorem Presentation.detect_band (H : Presentation S U q) (down : IsLowerSet (indices U))
    {T : Grid m n p → F} (bad : T ∉ S) (aug : U = S ⊔ Submodule.span F {T}) :
    ∀ V ∈ S, ∃ i, target 8 H i ∧ T i ≠ V i := by
  obtain ⟨A⟩ := axis_cut H.X
  obtain ⟨B⟩ := axis_cut H.Y
  obtain ⟨C⟩ := axis_cut H.Z
  let O := tripleMap A.out B.out C.out
  let E := tripleMap A.ext B.ext C.ext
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
    obtain ⟨t,eq⟩ := pivotRestriction_surjective raw U (fun j => E f (key.symm j.val))
    obtain ⟨u,v,w,r,h⟩ := expand t t.property
    refine ⟨u,v,w,r,fun i j k hi => ?_⟩
    have zero := out_zero A B C (t.val - E f) (i,j,k) fun a ha =>
      sub_eq_zero.mpr (congrFun eq ⟨key a,down ha (Finset.mem_filter.mp hi).2⟩)
    rw [map_sub,Pi.sub_apply,sub_eq_zero,tripleMap_out_ext] at zero
    exact zero.symm.trans (h i j k)
  have inj : Function.Injective (fun v => fun i => raw (F := F) (m := m) (n := n) (p := p) i v) :=
    fun _ _ eq => funext fun i => congrFun eq (key i)
  obtain ⟨c,support,kill,unit⟩ := normalProbe raw inj S T bad
  rw [← aug] at support
  let e := fun i => key (retained A B C i)
  let L := fun i => c (e i)
  have supp (i) (nz : L i ≠ 0) : i ∈ D :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _,Classical.byContradiction fun h => nz (support _ h)⟩
  have eq (v) : ∑ i, L i * O v i = ∑ j, c j * raw j v := by
    have h := kill _ (H.correction A B C v)
    simp only [map_sub,mul_sub,Finset.sum_sub_distrib,sub_eq_zero] at h
    refine Eq.trans ?_ h.symm
    apply Fintype.sum_of_injective e
    · intro i j eq
      have ij := key.injective eq
      exact Prod.ext (A.keep.injective (congrArg Prod.fst ij))
        (Prod.ext (B.keep.injective (congrArg (fun t => t.2.1) ij))
          (C.keep.injective (congrArg (fun t => t.2.2) ij)))
    · intro j hj
      obtain ⟨a,rfl⟩ := key.surjective j
      apply mul_eq_zero_of_right
      apply tripleMap_ext_off A B C (O v) a
      rintro ⟨⟨u,hu⟩,⟨w,hw⟩,⟨r,hr⟩⟩
      exact hj ⟨(u,w,r),congrArg key (Prod.ext hu (Prod.ext hw hr))⟩
    · intro i
      exact congrArg (L i * ·) (tripleMap_ext_keep A B C (O v) i.1 i.2.1 i.2.2).symm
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
    have budget := H.budget
    apply restore_band (x := i.1.val+1) (y := i.2.1.val+1) (z := i.2.2.val+1)
      (by omega) (by omega) (by omega) (by omega)
    · have h := (show j.1.val ≤ (A.keep i.1).val from le.1).trans (A.bound _); omega
    · have h := (show j.2.1.val ≤ (B.keep i.2.1).val from le.2.1).trans (B.bound _); omega
    · have h := (show j.2.2.val ≤ (C.keep i.2.2).val from le.2.2).trans (C.bound _); omega
    exact interp.arms lower L supp (fun l u => ann _ (xy l u)) (fun l v => ann _ (xz l v))
      (fun l w => ann _ (yz l w)) (x := i.1) (y := i.2.1) (k := i.2.2) ne
      (a := 0) (b := 0) (c := 0) (by omega) (by omega) (by omega) (by omega)
  rw [eq] at zero
  simp only [map_sub,mul_sub,Finset.sum_sub_distrib,unit,kill V hv,sub_zero] at zero
  exact one_ne_zero zero

#check restore_band
#print axioms restore_band
#check Presentation.detect_band
#print axioms Presentation.detect_band
end SliceCore.Block.TensorBasis
