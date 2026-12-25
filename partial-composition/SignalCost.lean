module
public import SignalModel

@[expose] public section
namespace PartialComposition.Secret.Linear.Signal
open LocalRead Finset
variable {N : ℕ}

/-- A nonseparating projection hides either ordering of the two distinct bits. -/
private theorem hide_pair (v : Valid N) (l : List ℕ) (p : Place N l)
    (J : Finset (Group N)) (fail : ¬ Stops v l p J) (b c : Bool) (bc : b ≠ c) :
    ∃ g h, Next v l p b g ∧ Next v l p c h ∧ ∀ j ∈ J, g j = h j := by
  unfold Stops at fail
  push Not at fail
  obtain ⟨x,y,g,h,hg,hh,agree,xy⟩ := fail
  have order : (x = b ∧ y = c) ∨ (x = c ∧ y = b) := by
    revert xy bc
    cases x <;> cases y <;> cases b <;> cases c <;> decide
  rcases order with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact ⟨g,h,hg,hh,agree⟩
  · exact ⟨h,g,hh,hg,fun j hj => (agree j hj).symm⟩

/-- A reading set must pay the local separation cost at enough parents
    to read the preceding level. -/
theorem product_lower (v : Valid N) (t : ℕ) (l : List ℕ) (a d : ℕ)
    (prev : ∀ S, Reads v l S → a ≤ S.card)
    (localCost : ∀ p J, Stops v l p J → d ≤ J.card)
    (S : Finset (Place N (t :: l))) (read : Reads v (t :: l) S) : a*d ≤ S.card := by
  by_contra! small
  obtain ⟨H,size,light⟩ := heavy_parents (X:=Place N l) (Y:=Group N) S small
  refine size.not_ge (prev H ?_)
  intro b c g h hg hh agree
  have extend (p : Place N l) : ∃ u w, Next v l p (g p) u ∧ Next v l p (h p) w ∧
      ∀ j, (p,j) ∈ S → u j = w j := by
    by_cases eq : g p = h p
    · rw [eq]
      let u := fun j => halfBit v j (node N l p (h p) 0 0) 0
      have hu : Next v l p (h p) u := ⟨0,0,fun _ => rfl⟩
      exact ⟨u,u,hu,hu,fun _ _ => rfl⟩
    obtain ⟨J,bound,cover⟩ := light p (fun hp => eq (agree p hp))
    have fail : ¬ Stops v l p J := fun stop => bound.not_ge (localCost p J stop)
    obtain ⟨u,w,hu,hw,matchJ⟩ := hide_pair v l p J fail _ _ eq
    exact ⟨u,w,hu,hw,fun j hj => matchJ j (cover j hj)⟩
  choose u w hu hw matchS using extend
  apply read b c (fun q => u q.1 q.2) (fun q => w q.1 q.2)
  · exact ⟨g,hg,hu⟩
  · exact ⟨h,hh,hw⟩
  · exact fun ⟨p,j⟩ hj => matchS p j hj

#check product_lower
#print axioms product_lower
end PartialComposition.Secret.Linear.Signal
