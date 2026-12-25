module
public import LinearIndex

@[expose] public section
namespace PartialComposition.Secret.Linear

variable {N : ℕ} {l : List ℕ}

noncomputable def accepted (v : Valid N) (l : List ℕ) (x : ℕ → Bool) (b : Bool) : Prop :=
  ∃ c : Choices N l, colorAt N l c = b ∧ ∀ p, x (keyAt v l c p) = true

/-- Test one old literal by a row and a binary pattern, independently choosing
    a letter in the prescribed half of each group. -/
def project (N t : ℕ) (l : List ℕ) (x : ℕ → Bool) (i : ℕ) : Bool :=
  decide (∃ r : Fin (weight (bits N) l), ∃ b : Group N → Bool,
    reader N b = Fin.ofNat (2^labels N) (i+1) ∧ ∀ j : Group N, ∃ a : Letter t,
      (halves t a).1 = b j ∧ x (flatten N t (weight (bits N) l) ((r,()),j,a)).val = true)

private theorem project_iff (v : Valid N) (t : ℕ) (l : List ℕ) (x : ℕ → Bool) (i : ℕ) :
    project N t l x i = true ↔ ∃ d : Fin (weight (bits N) l) × Digit N t,
      ∀ j : Group N, x (flatten N t (weight (bits N) l)
        ((d.1,()),j,symbol v t i d.2 j)).val = true := by
  let s := Fin.ofNat (2^labels N) (i+1)
  let e := selectPattern (reader N) s (v.count s) v.le
  rw [project, decide_eq_true_eq]
  constructor
  · rintro ⟨r,b,hb,h⟩
    choose a ha hx using h
    refine ⟨(r,e.symm ⟨b,hb⟩,fun j => (halves t (a j)).2), fun j => ?_⟩
    have he : symbol v t i (e.symm ⟨b,hb⟩,fun j => (halves t (a j)).2) j = a j := by
      change (halves t).symm ((e (e.symm ⟨b,hb⟩)).val j, (halves t (a j)).2) = a j
      rw [Equiv.apply_symm_apply]
      change (halves t).symm (b j, (halves t (a j)).2) = a j
      rw [← ha j, Prod.mk.eta, Equiv.symm_apply_apply]
    simpa only [he] using hx j
  · rintro ⟨⟨r,d⟩,h⟩
    refine ⟨r,(e d.1).val,(e d.1).property,fun j => ⟨symbol v t i d j,?_,h j⟩⟩
    unfold symbol
    simp only [Equiv.apply_symm_apply]
    rfl

theorem accepted_step (v : Valid N) (t : ℕ) (l : List ℕ) (x : ℕ → Bool) (s : Bool) :
    accepted v (t :: l) x s ↔ accepted v l (project N t l x) s := by
  constructor
  · rintro ⟨⟨c,d⟩,hc,h⟩
    exact ⟨c,hc,fun p => (project_iff v t l x _).mpr ⟨d p,fun j => h (p,j)⟩⟩
  · rintro ⟨c,hc,h⟩
    choose d hd using fun p => (project_iff v t l x _).mp (h p)
    refine ⟨(c,d),hc,?_⟩
    rintro ⟨p,j⟩
    exact hd p j

theorem Access.accepted_iff {n : ℕ} {P : Printed n} (a : Access N l P) (v : Valid N)
    (x : ℕ → Bool) (s : Bool) : accepted v l x s ↔ Outputs P.family (fun i => x i.val) s := by
  constructor
  · rintro ⟨c,hc,h⟩
    refine ⟨(a.unrank c).val,⟨(a.unrank c).property,?_⟩,(a.color c).trans hc⟩
    intro j
    obtain ⟨p,rfl⟩ := a.place.surjective j
    exact (congrArg x (a.key v c p)).trans (h p)
  · rintro ⟨w,⟨hw,h⟩,hc⟩
    obtain ⟨c,he⟩ := a.unrank.surjective ⟨w,hw⟩
    refine ⟨c,?_,fun p => ?_⟩
    · rw [← a.color, he]
      exact hc
    · rw [← a.key v, he]
      exact h (a.place p)

#check accepted
#print axioms accepted
#check project
#print axioms project
#check accepted_step
#print axioms accepted_step
#check Access.accepted_iff
#print axioms Access.accepted_iff
end PartialComposition.Secret.Linear
