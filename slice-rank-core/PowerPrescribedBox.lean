module

public import PowerPrescribedRank
public import PowerListPackInitial

/-! Pass from the actual maximum on valid boxes to the decompositions
used by the fractional-cover argument. -/
@[expose] public section
noncomputable section
namespace SliceCore.TensorTransport.Power.Prescribed
open Classical Finset PivotSchedule Passive

variable {I L F : Type} {X : I → Type} [Field F] (A : Finset I)
  (T : (∀ i, X i) → F) (G : SimpleGraph I) (a : ∀ i, X i → L)

abbrev activeGraph := G.comap (fun i : A => i.val)
abbrev passiveGraph := G.comap (fun i : PassiveAxis A => i.val)
abbrev edge (i : A) (j : PassiveAxis A) := G.Adj i.val j.val
abbrev activeLabel (i : A) := a i.val
abbrev passiveLabel (i : PassiveAxis A) := a i.val

variable [Fintype I] [∀ i, Fintype (X i)]

theorem box_bound (ha : A.Nonempty) :
    BoxBound (activeGraph A G) (passiveGraph A G) (edge A G) (activeLabel A a) (passiveLabel A a)
      (curry A T) (maximumRank A T G a ha) := by
  intro S B good cross
  let U := join (X:=fun i => Finset (X i)) A B.val S
  have act (i : A) : U i.val = S i := join_active (X:=fun i => Finset (X i)) A B.val S i
  have pas (i : PassiveAxis A) : U i.val = B.val i :=
    join_passive (X:=fun i => Finset (X i)) A B.val S i
  have ok : ValidBox G.Adj a U := by
    intro x i j h
    have onA (v : A) : (x v.val).val ∈ S v := by rw [← act]; exact (x v.val).property
    have onB (v : PassiveAxis A) : (x v.val).val ∈ B.val v := by rw [← pas]; exact (x v.val).property
    by_cases hi : i ∈ A <;> by_cases hj : j ∈ A
    · exact good ⟨i,hi⟩ _ (onA _) ⟨j,hj⟩ (mem_univ _) h _ (onA _)
    · exact cross ⟨i,hi⟩ ⟨j,hj⟩ h _ (onA _) _ (onB _)
    · exact Ne.symm (cross ⟨j,hj⟩ ⟨i,hi⟩ h.symm _ (onA _) _ (onB _))
    · exact B.property ⟨i,hi⟩ _ (onB _) ⟨j,hj⟩ (mem_univ _) h _ (onB _)
  refine ⟨rank A (restrict T U) ha,(greatest A T G a ha).2 ⟨U,ok,rfl⟩,?_⟩
  obtain ⟨s,f,g,away,eq⟩ := ranked A (restrict T U) ha
  let lift (i : A) (x : S i) : U i.val := ⟨x.val,by rw [act]; exact x.property⟩
  refine ⟨s,fun j v => f j (lift (s j) v),?_⟩
  intro p
  let liftP (i : PassiveAxis A) : U i.val := ⟨p.val i,by rw [pas]; exact p.property i⟩
  let pt (x : ∀ i, S i) : ∀ i, U i := join (X:=fun i => ↥(U i)) A liftP (fun i => lift i (x i))
  refine ⟨fun j x => g j (pt x),?_,?_⟩
  · intro j x y same
    apply away
    intro i hi
    unfold pt join
    split
    · exact congrArg (lift _) (same _ (fun e => hi (congrArg Subtype.val e)))
    · rfl
  · intro x
    have vals : (fun i => (pt x i).val) = join A p.val (fun i => (x i).val) := by
      funext i
      unfold pt join
      split <;> rfl
    have result := eq (pt x)
    rw [restrict,vals] at result
    simpa only [pt,join_active,curry] using result

theorem weighted_initial (ha : A.Nonempty) {s α : ℝ} (hs : 1 < s) (hp : 0 < α)
    {S : ∀ i : A, Finset (X i.val)} {Q : Finset (∀ j : PassiveAxis A, X j.val)}
    (good : Admissible (activeGraph A G).Adj (activeLabel A a) S)
    (valid : ∀ p ∈ Q, Valid (passiveGraph A G).Adj (passiveLabel A a) p)
    (compat : ∀ p ∈ Q, Compatible (edge A G) (activeLabel A a) (passiveLabel A a) S p) :
    ListPack.weighted s α (subfamily (curry A T) S Q) ≤
      tau (passiveGraph A G) (passiveLabel A a) * (maximumRank A T G a ha : ℝ) := by
  let : Nonempty ↥A := ha.to_subtype
  exact initial_weighted _ _ _ _ _ hs hp (box_bound A T G a ha) good valid compat

#print axioms box_bound
#print axioms weighted_initial
end SliceCore.TensorTransport.Power.Prescribed
