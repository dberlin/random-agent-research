module

public import DenseHCCompile
public import DenseHCSpine
public import Mathlib.Data.Finset.Card

@[expose] public section

namespace DenseHC
open Sum

variable {A S B O M X D T : Type}

/-- Literal occurrences belong to exactly-one lists; outputs label the data
    slots. Variables may be referenced arbitrarily often. -/
structure Controller (S O M X : Type) where
  owner : O → M
  pin : O → X × Bool
  output : S → X × Bool

def Lit (x : X → Bool) (l : X × Bool) : Prop := x l.1 = l.2

theorem routing_parts (g : S → B → Prop) (h : T → D → Prop) (act : S ⊕ T → Prop) :
    Routing (beside g h) act ↔ Routing g (act ∘ inl) ∧ Routing h (act ∘ inr) := by
  have e : Sum.elim (act ∘ inl) (act ∘ inr) = act := by
    funext i
    cases i <;> rfl
  have h' := routing_beside g h (act ∘ inl) (act ∘ inr)
  rw [e] at h'
  exact h'

theorem variable_routing (act : X × Bool → Prop) :
    Routing (fun i x => i.1 = x) act ↔ ∃ x : X → Bool, act = Lit x := by
  rw [exactlyOne (fun i : X × Bool => i.1)]
  constructor
  · intro h
    let w := fun i => Classical.choose (h i).exists
    have hw : ∀ i, (w i).1 = i ∧ act (w i) := fun i => Classical.choose_spec (h i).exists
    refine ⟨fun i => (w i).2, ?_⟩
    funext l
    apply propext
    change act l ↔ (w l.1).2 = l.2
    constructor
    · intro hl
      exact congrArg Prod.snd ((h l.1).unique (hw l.1) ⟨rfl,hl⟩)
    · intro he
      have eq : w l.1 = l := Prod.ext (hw _).1 he
      exact eq ▸ (hw l.1).2
  · rintro ⟨x,rfl⟩ i
    refine ⟨(i,x i),⟨rfl,rfl⟩,?_⟩
    rintro ⟨j,b⟩ ⟨h,hb⟩
    change j = i at h
    change x j = b at hb
    subst j b
    rfl

namespace Controller

variable (c : Controller S O M X)

def accepts (x : X → Bool) : Prop := ∀ m, ∃! o, c.owner o = m ∧ Lit x (c.pin o)

def label := Sum.elim c.output c.pin

def link (i : S ⊕ O) : Bool ↪ ((S ⊕ O) ⊕ X × Bool) where
  toFun b := if b then inr ((c.label i).1,!(c.label i).2) else inl i
  inj' := by
    intro b d h
    cases b <;> cases d <;> simp_all

noncomputable def links [Fintype S] [Fintype O] :=
  (Finset.univ : Finset (S ⊕ O)).toList.map c.link

theorem link_iff [Fintype S] [Fintype O] (act : (S ⊕ O) ⊕ X × Bool → Prop)
    (x : X → Bool) (e : act ∘ inr = Lit x) :
    Satisfies c.links act ↔ ∀ i, act (inl i) ↔ Lit x (c.label i) := by
  have eq : ∀ l, act (inr l) ↔ Lit x l := fun l => (congrFun e l).to_iff
  have law (i : S ⊕ O) : (act (c.link i false) ↔ ¬act (c.link i true)) ↔
      (act (inl i) ↔ Lit x (c.label i)) := by
    change (act (inl i) ↔ ¬act (inr ((c.label i).1,!(c.label i).2))) ↔ _
    rw [eq]
    simp only [Lit]
    cases (c.label i).2 <;> cases x (c.label i).1 <;> simp
  constructor
  · intro h i
    exact (law i).mp (h _ (List.mem_map.mpr ⟨i,by simp,rfl⟩))
  · intro h q hq
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hq
    exact (law i).mpr (h i)

def linkGo (g : S → B → Prop) :=
  beside (beside g (fun o m => c.owner o = m)) (fun i : X × Bool => fun x => i.1 = x)

theorem linkGo_iff [Fintype S] [Fintype O] (g : S → B → Prop) :
    (∃ act, Routing (c.linkGo g) act ∧ Satisfies c.links act) ↔
    ∃ x, c.accepts x ∧ Routing g (fun s => Lit x (c.output s)) := by
  constructor
  · rintro ⟨act,hr,hs⟩
    unfold linkGo at hr
    rw [routing_parts,routing_parts,variable_routing] at hr
    obtain ⟨⟨hg,ho⟩,x,he⟩ := hr
    have ha := (c.link_iff act x he).mp hs
    have hu : (act ∘ inl) ∘ inl = fun s => Lit x (c.output s) :=
      funext fun s => propext (ha (inl s))
    have hv : (act ∘ inl) ∘ inr = fun o => Lit x (c.pin o) :=
      funext fun o => propext (ha (inr o))
    rw [hu] at hg
    rw [hv,exactlyOne c.owner] at ho
    exact ⟨x,ho,hg⟩
  · rintro ⟨x,ho,hg⟩
    let act := Sum.elim (fun i => Lit x (c.label i)) (Lit x)
    refine ⟨act,?_,(c.link_iff act x rfl).mpr fun _ => Iff.rfl⟩
    unfold linkGo
    rw [routing_parts,routing_parts,variable_routing]
    exact ⟨⟨hg,(exactlyOne c.owner (fun o => Lit x (c.pin o))).mpr ho⟩,x,rfl⟩

variable [Fintype S] [Fintype O] [Fintype M] [Fintype X] [Fintype B]

def cost (S B O M X : Type) [Fintype S] [Fintype B] [Fintype O] [Fintype M] [Fintype X] :=
  4 * (Fintype.card S + Fintype.card O) + 3 * Fintype.card X + Fintype.card B + Fintype.card M

theorem compile [Nonempty X] {g : (A → Bool) → S → B → Prop} (hg : Balanced g)
    (back : S → B → Prop) (sub : ∀ x s b, g x s b → back s b) :
    ∃ (V : Type) (_ : Fintype V) (G : (A → Bool) → DGraph V),
      Fintype.card V = cost S B O M X ∧ Uniform G ∧
      ∀ y, Hamiltonian (G y) ↔ ∃ x, c.accepts x ∧ Routing (g y) (fun s => Lit x (c.output s)) := by
  have hc : 2 ≤ Fintype.card ((S ⊕ O) ⊕ X × Bool) := by
    have hp := Fintype.card_pos (α := X)
    simp only [Fintype.card_sum,Fintype.card_prod,Fintype.card_bool]
    omega
  obtain ⟨next,hn,hn'⟩ := spine hc
  have hb : Balanced (fun y => c.linkGo (g y)) :=
    (hg.parallel (Balanced.const _)).parallel (Balanced.const _)
  have hsub : ∀ y i j, c.linkGo (g y) i j → c.linkGo back i j := by
    rintro y ((i|i)|i) ((j|j)|j) h
    · exact sub y i j h
    all_goals exact h
  obtain ⟨V,fv,G,size,hu,he⟩ := compile_slots hn hn' hb (c.linkGo back) hsub c.links
  refine ⟨V,fv,G,?_,hu,fun y => (he y).trans (c.linkGo_iff (g y))⟩
  rw [size]
  simp [links,cost,Fintype.card_sum,Fintype.card_prod]
  omega

end Controller
end DenseHC
