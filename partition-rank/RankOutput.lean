module

public import RankKernel
public import RankMinors
public import Mathlib.LinearAlgebra.Basis.VectorSpace

@[expose] public section
noncomputable section
namespace PartitionRank.Output
open Classical Finset

variable {F I J L X Y : Type*} [Field F] [Fintype X]

def applyRow (M : I → X → F) (v : X → F) (i : I) := ∑ x, M i x * v x

theorem row_add (M : I → X → F) (v w : X → F) :
    applyRow M (v+w) = applyRow M v + applyRow M w := by
  ext; simp [applyRow,mul_add,sum_add_distrib]

theorem row_smul (M : I → X → F) (v : X → F) (c : F) :
    applyRow M (c • v) = c • applyRow M v := by
  ext; simp [applyRow,mul_sum,mul_left_comm]

omit [Fintype X] in
theorem sum_outer (s : Finset Y) (A : I → Y → F) (B : Y → X → F) :
    Outer (fun i x => ∑ y ∈ s, A i y * B y x) s.card := by
  induction s using Finset.induction_on with
  | empty => simp only [sum_empty,card_empty]; exact Outer.zero
  | insert y s hy ih =>
    simp only [sum_insert hy,card_insert_of_notMem hy,Nat.add_comm s.card]
    exact (Outer.term (fun i => A i y) (B y)).add ih

/-- A stack of outputs vanishing on the common kernel requires no more
rows than a presentation of the constraint matrix. -/
theorem kernel {M : I → X → F} {n : ℕ} (hm : Outer M n) (N : J → X → F)
    (h : ∀ v, applyRow M v = 0 → applyRow N v = 0) : Outer N n := by
  obtain ⟨Y,instY,A,B,le,eq⟩ := hm.factor
  let f (i : Y) : (X → F) →ₗ[F] F :=
    { toFun := fun v => ∑ x, B i x * v x
      map_add' := by intros; simp [mul_add,sum_add_distrib]
      map_smul' := by intros; simp [mul_sum,mul_left_comm] }
  obtain ⟨P,Q,_,size,off,ker,_⟩ := Thin.eliminate univ f Set.univ
  have zero (v : X → F) : applyRow N (Q v) = 0 := by
    apply h
    funext i
    simp only [applyRow,eq,Matrix.mul_apply,sum_mul]
    rw [sum_comm]
    apply sum_eq_zero
    intro j _
    simpa only [f,LinearMap.coe_mk,AddHom.coe_mk,mul_sum,mul_assoc,mul_zero] using
      congrArg (A i j * ·) (ker v (by simp) j (mem_univ _))
  let v (x : X) := (Pi.single x 1 : X → F)
  let g (y x : X) := v x y - Q (v x) y
  have fact : N = fun i x => ∑ y ∈ P, N i y * g y x := by
    funext i x
    rw [sum_subset (subset_univ P) (f := fun y => N i y * g y x)
      (by intro y _ hy; simp [g,off _ y hy])]
    simp only [g,mul_sub,sum_sub_distrib]
    have z : ∑ y, N i y * Q (v x) y = 0 := congrFun (zero (v x)) i
    rw [z,sub_zero]; simp [v,Pi.single_apply]
  have cost := (sum_outer P N g).mono (size.trans le)
  rw [← fact] at cost
  exact cost

variable [Fintype Y]

def reachable (M : Y → I → X → F) (D : Y → L → X → F) : Submodule F (L → F) where
  carrier := {u | ∃ v : Y → X → F, (∀ y, applyRow (M y) (v y) = 0) ∧
    ∑ y, applyRow (D y) (v y) = u}
  zero_mem' := by refine ⟨0,?_,?_⟩ <;> simp [applyRow,funext_iff]
  add_mem' := by
    rintro _ _ ⟨v,hv,rfl⟩ ⟨w,hw,rfl⟩
    refine ⟨v+w,?_,?_⟩ <;> simp [row_add,hv,hw,sum_add_distrib]
  smul_mem' := by
    rintro c _ ⟨v,hv,rfl⟩
    refine ⟨c • v,?_,?_⟩ <;> simp [row_smul,hv,smul_sum]

abbrev Dual (M : Y → I → X → F) (D : Y → L → X → F) :=
  {f : (L → F) →ₗ[F] F // reachable M D ≤ LinearMap.ker f}

theorem single (M : Y → I → X → F) (D : Y → L → X → F) (y : Y) (v : X → F)
    (h : applyRow (M y) v = 0) (f : Dual M D) : f.val (applyRow (D y) v) = 0 := by
  apply f.property
  refine ⟨fun t => if t = y then v else 0,?_,?_⟩
  · intro t; by_cases e : t = y
    · simpa [e] using h
    · ext; simp [e,applyRow]
  · rw [sum_eq_single_of_mem _ (mem_univ y)]
    · simp
    · intro t _ ne; ext; simp [ne,applyRow]

/-- A simultaneous rank bound over all output functionals yields at most
`n` scalar linear constraints on `v`; its representation is a sum with
one actual kernel vector for each sampled point. -/
theorem represent (M : Y → I → X → F) (D : Y → L → X → F) (R : L → X → F)
    {n : ℕ} (h : Outer (fun (f : Dual M D) x => f.val (fun l => R l x)) n) :
    ∃ (J : Type) (_ : Fintype J) (B : J → X → F), Fintype.card J ≤ n ∧
      ∀ v, applyRow B v = 0 → ∃ w : Y → X → F, (∀ y, applyRow (M y) (w y) = 0) ∧
        ∑ y, applyRow (D y) (w y) = applyRow R v := by
  obtain ⟨J,instJ,A,B,le,eq⟩ := h.factor
  refine ⟨J,instJ,B,le,fun v hv => ?_⟩
  change applyRow R v ∈ reachable M D
  by_contra bad
  obtain ⟨f,ne,ker⟩ := Submodule.exists_le_ker_of_notMem bad
  let g : Dual M D := ⟨f,ker⟩
  have val : applyRow R v = ∑ x, v x • (fun l => R l x) := by
    ext l; simp [applyRow,mul_comm]
  apply ne
  rw [val,map_sum]
  have eg (x : X) : f (fun l => R l x) = (A * B) g x := eq g x
  simp only [map_smul,smul_eq_mul,eg,Matrix.mul_apply,mul_sum]
  rw [sum_comm]
  apply sum_eq_zero
  intro j _
  have z : ∑ x, B j x * v x = 0 := congrFun hv j
  calc
    _ = A g j * (∑ x, B j x * v x) := by rw [mul_sum]; apply sum_congr rfl; intros; ring
    _ = _ := by rw [z,mul_zero]

end PartitionRank.Output
end
