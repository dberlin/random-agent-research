module
public import AuxiliaryPencilSeed
@[expose] public section
noncomputable section
namespace SliceCore.Block.Joint.TwoList.AuxPencil
open Classical Finset
variable {I H : Type} [Fintype I] [Fintype H] {X : I → Type} [∀ i, Fintype (X i)]
    {A : Finset I} {i j : I} {a r b : ℕ}

/-- A field-independent schedule, including the product size of the exact
block of free coordinates. Only the numerical entries may depend on the field. -/
def Run (X : I → Type) [∀ i, Fintype (X i)] (A : Finset I) (H : Type) (r b : ℕ) : Prop :=
  ∃ (K R : Type) (_ : Fintype K) (_ : Fintype R) (C : Finset I) (c : K → Cut I),
    C.Nonempty ∧ C ⊆ A ∧ (∏ i ∈ A \ C, Fintype.card (X i)) = r ∧
    Fintype.card K ≤ b ∧ Fintype.card R = r ∧ (∀ k, (c k).fixed ⊆ A) ∧
    ∀ (F : Type) [Field F], Nonempty (Frame X A C c H R F)

omit [Fintype H] in
theorem Run.mono {d : ℕ} (p : Run X A H r b) (h : b ≤ d) : Run X A H r d := by
  obtain ⟨K,R,fK,fR,C,c,ne,sub,prod,fee,rest⟩ := p
  exact ⟨K,R,fK,fR,C,c,ne,sub,prod,fee.trans h,rest⟩

/-- Pay one cut per occupied batch, not per equation. `n` and `m` count
available batches per pair, with all unused slots identically zero. -/
theorem Run.next (p : Run X A (H × Bool) r b) (U : Axes X A i j (Fin a) (Fin (a+1)))
    (ha : 0 < a) (n m : ℕ) (hn : a-1 ≤ n*r) (hm : a+2 ≤ m*r) :
    Run X (insert i (insert j A)) H (r*a) (b + Fintype.card H * (n+m)) := by
  obtain ⟨K,R,fK,fR,C,c,_,sub,prod,fee,rank,early,fam⟩ := p
  let N := H × Fin n
  let M := H × Fin m
  obtain ⟨er⟩ : Nonempty (H × Fin (a-1) ↪ N × R) := by
    apply Function.Embedding.nonempty_of_card_le
    simp only [N,Fintype.card_prod,Fintype.card_fin,rank,mul_assoc]
    exact Nat.mul_le_mul_left _ hn
  obtain ⟨ec⟩ : Nonempty (H × (Unit ⊕ Unit ⊕ Fin a) ↪ M × R) := by
    apply Function.Embedding.nonempty_of_card_le
    simp only [M,Fintype.card_prod,Fintype.card_fin,Fintype.card_sum,Fintype.card_unit,rank,mul_assoc]
    exact Nat.mul_le_mul_left _ (by omega)
  refine ⟨K ⊕ N ⊕ M,R × Fin a,inferInstance,inferInstance,insert j C,pairCuts U ha N M c sub,
    insert_nonempty _ _,(U.colSide 0).early sub,?_,?_,by simp [rank],?_,?_⟩
  · have eq : insert i (insert j A) \ insert j C = insert i (A \ C) := by
      ext k
      by_cases ki : k = i
      · subst k
        simp [U.ne.symm,show i ∉ C from fun hi => U.fresh (sub hi)]
      by_cases kj : k = j
      · subst k; simp [U.other,ki]
      simp [ki,kj]
    rw [eq,prod_insert (by simp [U.fresh]),prod,Fintype.card_congr U.left,Fintype.card_fin,mul_comm]
  · simp only [N,M,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,mul_add]
    exact Nat.add_le_add_right fee _
  · rintro (k|x|y)
    · exact (early k).trans U.layer.sub
    · exact (U.rowSide ⟨0,ha⟩).early sub
    · exact (U.colSide 0).early sub
  · intro F inst
    obtain ⟨P⟩ := fam F
    exact ⟨pair P U ha er ec⟩

omit [Fintype H] in
theorem run_one (x : Tuple X) (e : X i ≃ H) : Run X {i} H 1 0 := by
  refine ⟨Empty,Unit,inferInstance,inferInstance,{i},fun k => k.elim,singleton_nonempty _,Subset.rfl,
    by simp,by simp,by simp,fun k => k.elim,fun F _ => ⟨initial F x e⟩⟩

theorem run_two (x : Tuple X) (U : Axes X ∅ i j (H × Fin r) (Fin r)) (hr : 0 < r)
    (out : ∃ m, m ∉ ({i,j} : Finset I)) : Run X {i,j} H r (Fintype.card H * r^2) := by
  refine ⟨(H × Fin r) × Fin r,Fin r,inferInstance,inferInstance,{i},fun _ => ⟨{i,j},by simp,out⟩,
    singleton_nonempty _,by simp,?_,?_,by simp,fun _ => Subset.rfl,
    fun F _ => ⟨evenSeed x U F ⟨0,hr⟩ out⟩⟩
  · rw [show ({i,j} : Finset I) \ {i} = {j} by ext k; by_cases h : k = i <;> simp [h,U.ne.symm]]
    rw [prod_singleton,Fintype.card_congr U.right,Fintype.card_fin]
  · simp [pow_two,mul_assoc]

theorem run_three {l : I} (x : Tuple X) (e : X l ≃ H × Bool)
    (U : Axes X {l} i j (Fin a) (Fin (a+1))) (ha : 0 < a) :
    Run X {i,j,l} H a (Fintype.card H * (2*a+1)) := by
  have h := (run_one x e).next U ha (a-1) (a+2) (by simp) (by simp)
  rwa [one_mul,zero_add,show a-1+(a+2) = 2*a+1 by omega] at h

#check Run.next
#print axioms Run.next
#check run_two
#print axioms run_two
#check run_three
#print axioms run_three
end SliceCore.Block.Joint.TwoList.AuxPencil
