module
public import ExactCost
public import ExactSeed
public import ExactPair
import Mathlib.Tactic.Ring
@[expose] public section
noncomputable section
namespace SliceCore.Block.Joint.TwoList.AuxPencil
open Classical Finset
variable {I H : Type} [Fintype I] [Fintype H] {X : I → Type} [∀ i, Fintype (X i)]
    {A : Finset I} {i j : I} {a t r b : ℕ} {F : Type} [Field F]

theorem start_tight (x : Tuple X) (U : Axes X ∅ i j (H × Fin r) (Fin r)) (hr : 0 < r)
    (out : ∃ m, m ∉ ({i,j} : Finset I)) :
    Tight X {i,j} H r (Fintype.card H * r^2) F := by
  let z : Fin r := ⟨0,hr⟩
  have count := seed_count (H := H) z
  rw [Fintype.card_fin] at count
  refine ⟨seedSlots H z,Fin r,inferInstance,inferInstance,{i},
    fun _ => ⟨{i,j},insert_nonempty _ _,out⟩,?_,Fintype.card_fin _,?_,?_,⟨exactSeed x U z F out⟩⟩
  · rw [pow_two,← mul_assoc,← count]; omega
  · rw [show ({i,j} : Finset I) \ {i} = {j} by ext k; by_cases h : k = i <;> simp [h,U.ne.symm]]
    rw [volume,prod_singleton,Fintype.card_congr U.right,Fintype.card_fin]
  · rw [charge,volume,prod_insert (by simp [U.ne.symm]),prod_singleton,
      Fintype.card_congr U.left,Fintype.card_congr U.right,Fintype.card_prod,Fintype.card_fin]
    simpa [volume] using count

omit [Fintype I] in
theorem volume_insert (hi : i ∉ A) : volume X (insert i A) = Fintype.card (X i) * volume X A :=
  prod_insert hi

omit [Fintype I] in
private theorem free_pair {C : Finset I} (hi : i ∉ A) (hj : j ∉ A) (ne : j ≠ i) (sub : C ⊆ A) :
    volume X (insert i (insert j A) \ insert j C) = Fintype.card (X i) * volume X (A \ C) := by
  have eq : insert i (insert j A) \ insert j C = insert i (A \ C) := by
    ext u
    by_cases ui : u = i
    · subst u; simp [ne.symm,show i ∉ C from fun h => hi (sub h)]
    by_cases uj : u = j
    · subst u; simp [hj,ne]
    simp [ui,uj]
  rw [eq,volume_insert (by simp [hi])]

/-- In each pair step the last three columns fix every old axis. This
makes the dimension obstruction hold with equality, without rounding. -/
theorem Tight.next (p : Tight X A (H × Bool) r b F) (U : Axes X A i j (Fin a) (Fin (a+1)))
    (hr : 0 < r) (ha : a = t*r+1) :
    Tight X (insert i (insert j A)) H (r*a) (b + Fintype.card H * (2*t+3)) F := by
  obtain ⟨K,R,fK,fR,C,c,fee,rank,prod,cost,⟨P⟩⟩ := p
  have left : Fintype.card (X i) = a := (Fintype.card_congr U.left).trans (Fintype.card_fin _)
  have right : Fintype.card (X j) = a+1 := (Fintype.card_congr U.right).trans (Fintype.card_fin _)
  have row := free_pair (X := X) U.other U.fresh U.ne.symm P.sub
  rw [insert_comm j i,prod,right] at row
  have col := free_pair (X := X) U.fresh U.other U.ne P.sub
  rw [left,prod] at col
  have rem := free_pair (X := X) U.fresh U.other U.ne (Subset.refl A)
  rw [left,sdiff_self,show volume X ⊥ = 1 from prod_empty] at rem
  refine ⟨ExactPairIdx K H t,R × Fin a,inferInstance,inferInstance,insert j C,
    exactPairCuts U H t c P.sub,?_,by simp [rank],col.trans (mul_comm _ _),?_,
    ⟨exactPair P U (by omega) (t := t) (by rw [rank,ha])⟩⟩
  · simp only [ExactPairIdx,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin]
    rw [show Fintype.card H * (2*t+3) = Fintype.card H*t +
      (Fintype.card H*t + Fintype.card H*3) by ring]
    omega
  · have old (k : K) : volume X (insert i (insert j A) \ (c k).fixed) =
        a*((a+1)*volume X (A \ (c k).fixed)) := by
      have h : i ∉ (c k).fixed := fun m => U.fresh (P.early k m)
      have h' : j ∉ (c k).fixed := fun m => U.other (P.early k m)
      have eq : insert i (insert j A) \ (c k).fixed = insert i (insert j (A \ (c k).fixed)) := by
        ext l; by_cases li : l = i
        · subst l; simp [h]
        by_cases lj : l = j
        · subst l; simp [h']
        simp [li,lj]
      rw [eq,volume_insert (by simp [U.ne.symm,U.fresh]),volume_insert (by simp [U.other]),left,right]
    rw [volume_insert (by simp [U.ne.symm,U.fresh]),volume_insert U.other,left,right]
    simp only [charge,Fintype.sum_sum_type,exactPairCuts,Sum.elim_inl,Sum.elim_inr,Side.cut,
      old,row,col,rem,sum_const,card_univ,smul_eq_mul,Fintype.card_prod,Fintype.card_fin,← mul_sum]
    rw [Fintype.card_prod,Fintype.card_bool] at cost
    unfold charge at cost
    rw [← cost,ha]
    ring

#check Tight.next
#print axioms Tight.next
#print axioms start_tight
end SliceCore.Block.Joint.TwoList.AuxPencil
