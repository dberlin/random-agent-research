module
public import AuxiliaryPencilSeed
@[expose] public section
noncomputable section
namespace SliceCore.Block.Joint.TwoList.AuxPencil
open Classical Finset
variable {I H R F : Type} [Fintype I] [Fintype H] [Fintype R] [Field F]
    {X : I → Type} {i j : I} (b : Tuple X) (U : Axes X ∅ i j (H × R) R) (r₀ : R)
local notation "A" => insert i (singleton j : Finset I)
local notation "Z" => (H × R) × R

/-- Delete exactly one diagonal coordinate per surviving trace. -/
def seedSlots (H : Type) [Fintype H] (r₀ : R) : Finset ((H × R) × R) :=
  univ \ univ.image (fun h => ((h,r₀),r₀))

omit [Fintype I] in
theorem seed_count : Fintype.card (seedSlots H r₀) + Fintype.card H =
    (Fintype.card H * Fintype.card R) * Fintype.card R := by
  have inj : Function.Injective (fun h : H => ((h,r₀),r₀)) := fun _ _ e =>
    congrArg (fun z => z.1.1) e
  rw [Fintype.card_coe,seedSlots,card_sdiff_of_subset (subset_univ _),card_image_of_injective _ inj,
    card_univ,card_univ,Fintype.card_prod,Fintype.card_prod]
  have h := Fintype.card_pos_iff.mpr (Nonempty.intro r₀)
  exact Nat.sub_add_cancel ((Nat.le_mul_of_pos_right _ h).trans (Nat.le_mul_of_pos_right _ h))

omit [Fintype I] in
private theorem cancel_seed (h : H) : correction b U r₀ (seedV U F h r₀) = 0 := by
  have eq (k : H) : seedForm b U F k (seedV U F h r₀) = if k = h then 1 else 0 := by
    simpa using seed_read b U k h r₀ (fun _ => (1 : F))
  simp [correction,LinearMap.sum_apply,eq,ite_smul]

omit [Fintype I] in
private theorem expansion (f : Tuple X → F) (df : Dep A f) (zero : ∀ h, seedForm b U F h f = 0) :
    ∃ a : Z → F, f = ∑ z : seedSlots H r₀, a z • correction b U r₀ (basis U F z) := by
  let v := ∑ h : H, f (U.put ((h,r₀),r₀) b) • seedV U F h r₀
  let a (z : Z) := (f-v) (U.put z b)
  have vanish (h : H) : a ((h,r₀),r₀) = 0 := by
    simp [a,v,seedV,U.put_i,mul_ite]
  have exp : f-v = ∑ z : Z, a z • basis U F z := by
    funext x
    simp [basis,mul_ite]
    have h : ∀ m ∈ A, x m = U.put (U.left (x i),U.right (x j)) b m := by
      intro m hm
      rcases mem_insert.mp hm with rfl|hm
      · simp [U.put_i]
      obtain rfl := mem_singleton.mp hm; simp [U.put_j]
    simp only [a,Pi.sub_apply,← df _ _ h,v,Finset.sum_apply,Pi.smul_apply,seedV,U.put_i,
      Equiv.symm_apply_apply]
  have fix : correction b U r₀ f = f := by simp [correction,LinearMap.sum_apply,zero]
  have gone : correction b U r₀ v = 0 := by simp [v,map_sum,cancel_seed]
  refine ⟨a,?_⟩
  rw [sum_coe_sort (seedSlots H r₀) (fun z => a z • correction b U r₀ (basis U F z))]
  calc
    f = correction b U r₀ (f-v) := by rw [map_sub,fix,gone,sub_zero]
    _ = _ := by
      rw [exp,map_sum]
      simp only [map_smul]
      symm
      apply sum_subset (subset_univ _)
      intro z _ hz
      have e : z ∈ univ.image (fun h : H => ((h,r₀),r₀)) := by simpa [seedSlots] using hz
      obtain ⟨h,_,rfl⟩ := mem_image.mp e
      rw [vanish,zero_smul]

/-- The initial system uses no wasted equations. -/
def exactSeed (F : Type) [Field F] (out : ∃ m, m ∉ A) :
    Frame X A {i} (fun _ : seedSlots H r₀ => ⟨A,insert_nonempty _ _,out⟩) H R F where
  sub := singleton_subset_iff.mpr (mem_insert_self _ _)
  early := fun _ => Subset.rfl
  g := fun z => (evenSeed b U F r₀ out).g z
  fixed := fun z => (evenSeed b U F r₀ out).fixed z
  φ := seedForm b U F
  kill := by
    intro h u du
    let P := evenSeed b U F r₀ out
    have term (z : seedSlots H r₀) : seedForm b U F h (fun x => P.g z x * u z x) = 0 := by
      let v : Z → Tuple X → F := fun y => if y = z.val then u z else 0
      have kill := P.kill h v (by
        intro y; dsimp only [v]; split
        · exact du z
        · exact fun _ _ _ => rfl)
      have eq : eval P.g v = (fun x => P.g z x * u z x) := by
        funext x; simp [eval,v,ite_apply,mul_ite]
      rw [eq] at kill
      exact kill
    have eq : eval (fun z : seedSlots H r₀ => P.g z) u =
        ∑ z : seedSlots H r₀, fun x => P.g z x * u z x := by
      funext x; simp [eval]
    rw [eq,map_sum]
    exact sum_eq_zero fun z _ => term z
  cover := by
    intro f df zero
    obtain ⟨a,eq⟩ := expansion b U r₀ f df zero
    refine ⟨fun z _ => a z,fun _ _ _ _ => rfl,?_⟩
    rw [eq]
    funext x
    simp [eval,evenSeed,mul_comm]
  s := (evenSeed b U F r₀ out).s
  w := (evenSeed b U F r₀ out).w
  v := (evenSeed b U F r₀ out).v
  dw := (evenSeed b U F r₀ out).dw
  dv := (evenSeed b U F r₀ out).dv
  dual := (evenSeed b U F r₀ out).dual
  read := (evenSeed b U F r₀ out).read

#check exactSeed
#print axioms exactSeed
#print axioms seed_count
end SliceCore.Block.Joint.TwoList.AuxPencil
