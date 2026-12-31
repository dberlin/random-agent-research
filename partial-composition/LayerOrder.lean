module

public import WeightedComposition

@[expose] public section
noncomputable section
namespace PartialComposition.Weighted.Ordering
open Finset
open scoped Classical
variable {n : ℕ} (e : Equiv.Perm (Fin n)) {f : Promise (Cube (Fin n))}

def move (x : Cube (Fin n)) : Cube (Fin n) := fun i => x (e i)

lemma move_back (x : Cube (Fin n)) : move e.symm (move e x) = x := by
  funext i
  exact congrArg x (e.apply_symm_apply i)

lemma invariant (layer : Layered f) (x : Cube (Fin n)) : f (move e x) = f x := by
  apply layer
  simp only [sites,card_filter]
  exact Equiv.sum_comp e (fun i => if x i then (1 : ℕ) else 0)

lemma budget {w v : Fin n → ℕ} (h : ∀ i, w i = v (e i)) {p : Cube (Fin n) → ℝ} {d : ℕ}
    (hp : Budget w bit d p) : Budget v bit d (fun x => p (move e x)) := by
  induction hp with
  | const a => exact .const a
  | var i => rw [h]; exact Budget.var (x:=bit) (w:=v) (e i)
  | add _ _ ih jh => exact ih.add jh
  | mul _ _ ih jh => exact ih.mul jh
  | mono _ le ih => exact ih.mono le

lemma outer_subset (layer : Layered f) {w v : Fin n → ℕ} (h : ∀ i, w i = v (e i)) :
    outerApprox w f ⊆ outerApprox v f := by
  rintro d ⟨p,hp,unit,margin⟩
  exact ⟨_,budget e h hp,fun _ => unit _,fun x b hx => margin _ b ((invariant e layer x).trans hx)⟩

theorem outer_equal (layer : Layered f) (w : Fin n → ℕ) :
    outerApprox (fun i => w (e i)) f = outerApprox w f := by
  refine Set.Subset.antisymm (outer_subset e layer fun _ => rfl) (outer_subset e.symm layer ?_)
  intro i
  exact congrArg w (e.apply_symm_apply i).symm

variable {J : Fin n → Type} (g : ∀ i, Promise (Cube (J i)))

abbrev domains (J : Fin n → Type) (i : Fin n) := J (e i)

def rewire (x : Blocks J) : Blocks (domains e J) := fun i => x (e i)

def inputs (i : Fin n) : Promise (Cube (domains e J i)) := g (e i)

lemma agree (x : Blocks J) (s : Cube (Fin n)) :
    agrees (inputs e g) (rewire e x) (move e s) ↔ agrees g x s := by
  constructor
  · intro h i
    obtain ⟨j,rfl⟩ := e.surjective i
    exact h j
  exact fun h i => h (e i)

lemma full (x : Blocks J) (s : Cube (Fin n)) :
    complete (inputs e g) (rewire e x) (move e s) ↔ complete g x s := by
  constructor
  · intro h i
    obtain ⟨j,rfl⟩ := e.surjective i
    exact h j
  exact fun h i => h (e i)

lemma ordinary (layer : Layered f) (x : Blocks J) :
    composition f (inputs e g) (rewire e x) = composition f g x := by
  unfold composition
  split
  · rename_i a
    have key := (full e g x (move e.symm a.choose)).mp (by
      have back : move e (move e.symm a.choose) = a.choose := move_back e.symm a.choose
      rw [back]; exact a.choose_spec)
    have b : ∃ s, complete g x s := ⟨_,key⟩
    rw [dite_eq_left b,← invariant e layer b.choose]
    apply congrArg f
    funext i
    exact Option.some.inj ((a.choose_spec i).symm.trans (b.choose_spec (e i)))
  rename_i a
  have no : ¬ ∃ s, complete g x s := fun h => a ⟨_,(full e g x _).mpr h.choose_spec⟩
  rw [dite_eq_right no]

lemma force (layer : Layered f) (x : Blocks J) (b : Bool) :
    (∀ s, agrees (inputs e g) (rewire e x) s → f s = some b) ↔
      (∀ s, agrees g x s → f s = some b) := by
  constructor
  · intro all s hs
    exact (invariant e layer s).symm.trans (all _ ((agree e g x s).mpr hs))
  intro all s hs
  have back : move e (move e.symm s) = s := move_back e.symm s
  have a := (agree e g x (move e.symm s)).mp (by rw [back]; exact hs)
  exact (invariant e.symm layer s).symm.trans (all _ a)

lemma forced (layer : Layered f) (x : Blocks J) :
    wildcard f (inputs e g) (rewire e x) = wildcard f g x := by
  unfold wildcard
  split
  · rename_i h
    have a := (force e g layer x h.choose).mp h.choose_spec
    have t : ∃ b, ∀ s, agrees g x s → f s = some b := ⟨_,a⟩
    rw [dite_eq_left t]
    let s : Cube (Fin n) := fun i => (g i (x i)).getD false
    have ok : agrees g x s := by
      intro i b hb
      simp [s,hb]
    exact (a s ok).symm.trans (t.choose_spec s ok)
  · rename_i h
    have no : ¬ ∃ b, ∀ s, agrees g x s → f s = some b :=
      fun t => h ⟨t.choose,(force e g layer x _).mpr t.choose_spec⟩
    rw [dite_eq_right no]

end PartialComposition.Weighted.Ordering
