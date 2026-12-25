module
public import AuxiliaryPencilPair
@[expose] public section
noncomputable section
namespace SliceCore.Block.Joint.TwoList.AuxPencil
open Classical Finset Function
variable {I R H F : Type} [Fintype I] [Field F] {X : I → Type} {i j : I}
local notation "Pt" => Tuple X

/-- The first alphabet of the odd seed carries all the forms. No kernel
correction is needed until pairing it with the next two axes. -/
def initial (F : Type) [Field F] (b : Pt) (e : X i ≃ H) :
    Frame X {i} {i} (fun k : Empty => k.elim) H Unit F where
  sub := Subset.rfl
  early := fun k => k.elim
  g := fun k => k.elim
  fixed := fun k => k.elim
  φ := fun h => LinearMap.proj (update b i (e.symm h))
  kill := by intro h u _; simp [eval]
  cover := by
    intro f df eq
    refine ⟨0,fun k => k.elim,?_⟩
    funext x
    rw [df x (update b i (e.symm (e (x i)))) (by simp)]
    simpa [eval] using eq (e (x i))
  s := fun _ => b
  w := fun _ _ => 1
  v := fun h _ x => if e (x i) = h then 1 else 0
  dw := fun _ _ _ _ => rfl
  dv := fun h r x y eq => by simp only [eq i (mem_singleton_self _)]
  dual := by simp
  read := by
    intro h k r u du
    have eq := du (update b i (e.symm h)) b (fun m hm =>
      update_of_ne (show m ≠ i by simpa using (mem_sdiff.mp hm).2) _ _)
    simp [eq]

variable [Fintype H] [Fintype R] (b : Tuple X) (U : Axes X ∅ i j (H × R) R)
local notation "Z" => (H × R) × R
local notation "A" => insert i (singleton j : Finset I)

def seedForm (F : Type) [Field F] (h : H) : (Pt → F) →ₗ[F] F :=
  ∑ r : R, (LinearMap.proj (U.put ((h,r),r) b) : (Pt → F) →ₗ[F] F)

def seedV (F : Type) [Field F] (h : H) (r : R) (x : Pt) : F :=
  if U.left (x i) = (h,r) then 1 else 0

omit [Fintype I] [Fintype H] in
theorem seed_read (h k : H) (r : R) (u : Pt → F) :
    seedForm b U F h (fun x => seedV U F k r x * u x) =
      if h = k then u (U.put ((k,r),r) b) else 0 := by
  simp only [seedForm,LinearMap.sum_apply,LinearMap.proj_apply,seedV,U.put_i,Equiv.apply_symm_apply]
  by_cases he : h = k
  · subst k; simp
  · simp [he]

def correction (r : R) : (Pt → F) →ₗ[F] (Pt → F) :=
  LinearMap.id - ∑ h : H, (seedForm b U F h).smulRight (seedV U F h r)

omit [Fintype I] in
private theorem correction_kill (r : R) (h : H) (f : Pt → F) :
    seedForm b U F h (correction b U r f) = 0 := by
  have eq (k : H) : seedForm b U F h (seedV U F k r) = if h = k then 1 else 0 := by
    simpa using seed_read b U h k r (fun _ => (1 : F))
  simp [correction,LinearMap.sum_apply,map_sum,eq,mul_ite]

def basis (F : Type) [Field F] (z : Z) (x : Pt) : F :=
  if (U.left (x i),U.right (x j)) = z then 1 else 0

/-- The even seed uses the projected coordinate basis of the common kernel.
The redundant diagonal slot in each block is harmless. -/
def evenSeed (F : Type) [Field F] (r₀ : R) (out : ∃ m, m ∉ A) :
    Frame X A {i} (fun _ : Z => ⟨A,insert_nonempty _ _,out⟩) H R F where
  sub := singleton_subset_iff.mpr (mem_insert_self _ _)
  early := fun _ => Subset.rfl
  g := fun z => correction b U r₀ (basis U F z)
  fixed := by
    intro z x y h
    have hi := h i (mem_insert_self _ _)
    have hj := h j (mem_insert_of_mem (mem_singleton_self _))
    simp only [correction,LinearMap.sub_apply,LinearMap.id_apply,LinearMap.sum_apply,
      LinearMap.smulRight_apply,Pi.sub_apply,Finset.sum_apply,Pi.smul_apply,basis,seedV,hi,hj]
  φ := seedForm b U F
  kill := by
    intro h u du
    let g (z : Z) := correction b U r₀ (basis U F z)
    have eq : seedForm b U F h (eval g u) = seedForm b U F h (∑ z, u z b • g z) := by
      simp only [seedForm,LinearMap.sum_apply,LinearMap.proj_apply,eval,Finset.sum_apply,
        Pi.smul_apply,smul_eq_mul]
      refine sum_congr rfl fun r _ => sum_congr rfl fun z _ => ?_
      have dep := du z (U.put ((h,r),r) b) b (fun m hm => U.put_k _ _ m
        (fun e => (mem_sdiff.mp hm).2 (mem_insert.mpr (.inl e)))
        (fun e => (mem_sdiff.mp hm).2 (mem_insert_of_mem (mem_singleton.mpr e))))
      rw [dep,mul_comm]
    exact eq.trans (by simp [g,map_sum,correction_kill])
  cover := by
    intro f df zero
    have exp : f = ∑ z, f (U.put z b) • basis U F z := by
      funext x
      simp [basis,mul_ite]
      apply df
      intro m hm
      rcases mem_insert.mp hm with rfl|hm
      · simp [U.put_i]
      · obtain rfl := mem_singleton.mp hm; simp [U.put_j]
    have corr : correction b U r₀ f = f := by simp [correction,LinearMap.sum_apply,zero]
    refine ⟨fun z _ => f (U.put z b),fun _ _ _ _ => rfl,?_⟩
    calc
      f = correction b U r₀ f := corr.symm
      _ = correction b U r₀ (∑ z, f (U.put z b) • basis U F z) := congrArg _ exp
      _ = _ := by funext x; simp [map_sum,eval,mul_comm]
  s := fun r => U.put (U.left (b i),r) b
  w := fun r x => if U.right (x j) = r then 1 else 0
  v := seedV U F
  dw := by
    intro r x y h
    simp only [h j (by simp [U.ne])]
  dv := by
    intro h r x y eq
    simp only [seedV,eq i (mem_singleton_self _)]
  dual := by intro r t; simp [U.put_j,eq_comm]
  read := by
    intro h k r u du
    rw [seed_read b U h k r u]
    split
    · apply du
      intro m hm
      have mi : m ≠ i := by simpa using (mem_sdiff.mp hm).2
      by_cases mj : m = j
      · subst m; rw [U.put_j,U.put_j]
      · rw [U.put_k _ _ _ mi mj,U.put_k _ _ _ mi mj]
    · rfl

#check initial
#print axioms initial
#check evenSeed
#print axioms evenSeed
end SliceCore.Block.Joint.TwoList.AuxPencil
