module

public import PowerSharedSum

/-! Zero extension and discarded rows with the same singleton list on
every passive tuple, including when a whole active alphabet disappears. -/
@[expose] public section
noncomputable section
namespace SliceCore.TensorTransport.Power.Shared
open Classical Finset Rect

variable {I R F : Type} [Field F] {X : I → Type} {n : ℕ}

def extend (S : ∀ i, Finset (X i)) (T : R → (∀ i, S i) → F) (r : R) (x : ∀ i, X i) :=
  if h : ∀ i, x i ∈ S i then T r (fun i => ⟨x i,h i⟩) else 0

theorem extend_shared (S : ∀ i, Finset (X i)) {T : R → (∀ i, S i) → F}
    (ht : Shared T n) : Shared (extend S T) n := by
  obtain ⟨s,f,u⟩ := ht
  by_cases all : ∀ i, (S i).Nonempty
  · choose anchor ha using all
    let pick (i : I) (v : X i) : S i := if h : v ∈ S i then ⟨v,h⟩ else ⟨anchor i,ha i⟩
    let l (j : Fin n) (v : X (s j)) := if v ∈ S (s j) then f j (pick (s j) v) else 0
    refine ⟨s,l,fun r => ?_⟩
    obtain ⟨g,away,eq⟩ := u r
    let p (j : Fin n) (x : ∀ i, X i) := if ∀ i, i ≠ s j → x i ∈ S i then
      g j (fun i => pick i (x i)) else 0
    refine ⟨p,?_,?_⟩
    · intro j x y same
      have e : (∀ i, i ≠ s j → x i ∈ S i) ↔ (∀ i, i ≠ s j → y i ∈ S i) :=
        forall_congr' fun i => forall_congr' fun hi => by rw [same i hi]
      have v := away j (fun i => pick i (x i)) (fun i => pick i (y i))
        (fun i hi => congrArg (pick i) (same i hi))
      simp only [p,e,v]
    · intro x
      unfold extend
      split
      · rename_i hx
        rw [eq]
        apply sum_congr rfl
        intro j _
        simp [l,p,pick,hx]
      · rename_i hx
        symm
        apply sum_eq_zero
        intro j _
        by_cases hj : x (s j) ∈ S (s j)
        · have no : ¬∀ i, i ≠ s j → x i ∈ S i := by
            intro h
            apply hx
            intro i
            by_cases e : i = s j
            · subst i; exact hj
            · exact h i e
          simp [p,no]
        · simp [l,hj]
  · refine ⟨s,fun _ _ => 0,fun _ => ⟨fun _ _ => 0,fun _ _ _ _ => rfl,?_⟩⟩
    intro x
    have no : ¬∀ i, x i ∈ S i := fun h => all fun i => ⟨_,h i⟩
    simp [extend,no]

variable [Fintype I] [∀ i, Fintype (X i)]

theorem outside (S : ∀ i, Finset (X i)) (T : R → (∀ i, X i) → F) :
    Shared (fun r => T r - keep S (T r)) (∑ i, (univ \ S i).card) := by
  let J := Σ i, ↥(univ \ S i)
  let hit (x : ∀ i, X i) (j : J) := x j.1 = j.2.val
  let chosen (x : ∀ i, X i) : Option J :=
    if h : ∃ j, hit x j then some (Classical.choose h) else none
  have aux := indexed (fun r => T r - keep S (T r)) (fun j : J => j.1)
    (fun j v => if v = j.2.val then 1 else 0) (fun r => by
      let g (j : J) (x : ∀ i, X i) :=
        let y := Function.update x j.1 j.2.val
        if chosen y = some j then T r y else 0
      refine ⟨g,?_,?_⟩
      · intro j x y same
        have e : Function.update x j.1 j.2.val = Function.update y j.1 j.2.val := by
          funext i
          by_cases hi : i = j.1
          · subst i; simp
          · simp only [Function.update_of_ne hi,same i hi]
        simp only [g,e]
      · intro x
        rw [Pi.sub_apply]
        by_cases inside : ∀ i, x i ∈ S i
        · rw [keep,ite_eq_left inside,sub_self]
          symm
          apply sum_eq_zero
          intro j _
          have ne : x j.1 ≠ j.2.val := fun e => (mem_sdiff.mp j.2.property).2 (e ▸ inside j.1)
          rw [ite_eq_right ne,zero_mul]
        · have ex : ∃ j, hit x j := by
            obtain ⟨i,hi⟩ := not_forall.mp inside
            exact ⟨⟨i,x i,mem_sdiff.mpr ⟨mem_univ _,hi⟩⟩,rfl⟩
          let j := Classical.choose ex
          have hj : x j.1 = j.2.val := Classical.choose_spec ex
          have sel : chosen x = some j := by simp only [chosen,dite_eq_left ex,j]
          rw [keep,ite_eq_right inside,sub_zero,sum_eq_single j]
          · simp [g,← hj,sel]
          · intro k _ ne
            by_cases hk : x k.1 = k.2.val
            · simp [g,← hk,sel,Ne.symm ne]
            · rw [ite_eq_right hk,zero_mul]
          · exact fun hn => (hn (mem_univ _)).elim)
  simpa only [J,Fintype.card_sigma,Fintype.card_coe] using aux

theorem restore (S : ∀ i, Finset (X i)) (T : R → (∀ i, X i) → F)
    (valid : R → (∀ i, X i) → Prop) {U : R → (∀ i, S i) → F} (hu : Shared U n)
    (agree : ∀ r (y : ∀ i, S i), valid r (fun i => (y i).val) →
      U r y = T r (fun i => (y i).val)) :
    ∃ W : R → (∀ i, X i) → F, (∀ r x, valid r x → W r x = T r x) ∧
      Shared W (n + ∑ i, (univ \ S i).card) := by
  refine ⟨_,?_,(extend_shared S hu).add (outside S T)⟩
  intro r x hx
  by_cases h : ∀ i, x i ∈ S i
  · have e := agree r (fun i => ⟨x i,h i⟩) hx
    simp only [Pi.add_apply,Pi.sub_apply,extend,dite_eq_left h,keep,ite_eq_left h,e,sub_self,add_zero]
  · simp [extend,keep,h]

#print axioms extend_shared
#print axioms outside
#print axioms restore
end SliceCore.TensorTransport.Power.Shared
