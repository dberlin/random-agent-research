module

public import JointGround
public import NormalProbe

@[expose] public section
noncomputable section
namespace SliceCore.Block.JointKernel
open Classical Module Submodule

variable {F X Y : Type} [Field F]

/-- Allow a separate linear space of forms on each output line. -/
def rowProduct (S : X → Submodule F (Y → F)) : Submodule F (X → Y → F) :=
  Submodule.pi Set.univ S

private def unpack (S : X → Submodule F (Y → F)) : rowProduct S ≃ₗ[F] (∀ x, S x) where
  toFun M x := ⟨M.val x, M.property x (Set.mem_univ x)⟩
  invFun a := ⟨fun x => (a x).val, fun x _ => (a x).property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

variable [Fintype X] [Fintype Y]

theorem rowProduct_dim (S : X → Submodule F (Y → F)) :
    finrank F (rowProduct S) = ∑ x, finrank F (S x) := by
  rw [(unpack S).finrank_eq, finrank_pi_fintype]

/-- Restrict all columns to the same pivot set of `U`. Each pivot costs one
plus its own row excess; rows outside the pivot set cost nothing. -/
theorem rowProduct_price [LinearOrder X] (S : X → Submodule F (Y → F))
    (U : Submodule F (X → F)) :
    finrank F (rowProduct S ⊓ cylinders U ⊥ : Submodule F (X → Y → F)) ≤
      finrank F U + ∑ x, (finrank F (S x) - 1) := by
  let p : X → Dual F (X → F) := LinearMap.proj
  let P := probePivots p U
  have bij := pivotRestriction_bijective p (fun _ _ h => h) U
  have size : finrank F U = P.card := by
    rw [(LinearEquiv.ofBijective _ bij).finrank_eq, finrank_pi, Fintype.card_coe]
  let H := rowProduct S ⊓ cylinders U ⊥
  have cols (M : H) (y : Y) : (fun x => M.val x y) ∈ U := by
    obtain ⟨A,ha,B,hb,eq⟩ := mem_sup.mp M.property.2
    have z : B = 0 := funext fun x => (mem_iInf _).mp hb x
    rw [z, add_zero] at eq
    subst A
    exact (mem_iInf _).mp ha y
  let read : H →ₗ[F] (∀ i : ↥P, S i.val) :=
    LinearMap.pi fun i => ((LinearMap.proj i.val).comp H.subtype).codRestrict
      (S i.val) (fun M => M.property.1 _ (Set.mem_univ _))
  have inj : Function.Injective read := by
    intro M N eq
    apply Subtype.ext
    funext x y
    have same : (⟨_, cols M y⟩ : U) = ⟨_, cols N y⟩ := by
      apply bij.1
      exact funext fun i => congrFun (congrArg Subtype.val (congrFun eq i)) y
    exact congrFun (congrArg Subtype.val same) x
  refine (LinearMap.finrank_le_finrank_of_injective inj).trans ?_
  rw [finrank_pi_fintype, size, Finset.sum_coe_sort P (fun i => finrank F (S i))]
  calc
    _ ≤ ∑ i ∈ P, (1 + (finrank F (S i) - 1)) := Finset.sum_le_sum fun i _ => by omega
    _ ≤ _ := by
      rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one]
      exact Nat.add_le_add_left (Finset.sum_le_sum_of_subset (Finset.subset_univ P)) _

omit [Fintype X] in
/-- If every form occurs on some row, detection forces injectivity on the
whole space of forms, including those on the common output line. -/
theorem rowProduct_necessary (S : X → Submodule F (Y → F))
    (cover : ∀ v, ∃ x, v ∈ S x) {t : ℕ} (tests : HasTests (rowProduct S) 0 t) :
    Fintype.card Y ≤ t := by
  obtain ⟨r,c,det⟩ := tests
  have inj : Function.Injective (LinearMap.pi c) := by
    intro u v eq
    obtain ⟨i,hi⟩ := cover (u - v)
    let M : X → Y → F := fun x => if x = i then u - v else 0
    have hm : M ∈ rowProduct S := by
      intro x _
      by_cases h : x = i
      · simpa [M,h] using hi
      · simp [M,h]
    have z := det M hm (fun j => Fin.elim0 j) fun j => by
      funext x
      change c j (M x) = 0
      have hj : c j u = c j v := congrFun eq j
      by_cases h : x = i <;> simp [M,h,hj]
    exact sub_eq_zero.mp (by simpa [M] using congrFun z i)
  simpa only [finrank_pi, Fintype.card_fin] using LinearMap.finrank_le_finrank_of_injective inj

#check rowProduct_dim
#print axioms rowProduct_dim
#check rowProduct_price
#print axioms rowProduct_price
#check rowProduct_necessary
#print axioms rowProduct_necessary
end SliceCore.Block.JointKernel
