module

public import BranchClock
public import AtomExact
import all AtomExact
import all BranchSteps
import all BranchProjection
import all UnorderedGap

@[expose] public section
noncomputable section
namespace Multi.UnorderedGap.Atoms
open Finset Branch Exec Schedule Classical
attribute [local instance high] Multi.UnorderedGap.tableEq
variable {s : ℕ}

/-- This describes evaluation on precisely the named parents in the
    trace. No extra truth columns may be used in the upper layers. -/
def Follows (s : ℕ) (L : List Entry) (f : Fin L.length → Table (Data s)) :=
  (∀ i : Fin L.length, ∀ a : A s, i.val = a.val → f i = atom s a) ∧
  ∀ i : Fin L.length, atoms s ≤ i.val → ∃ p q : Fin L.length, ∃ b : Bool,
    p.val < i.val ∧ q.val < i.val ∧ L[i.val].gate = some (p.val,q.val,b) ∧
    f i = if b then either (f p) (f q) else both (f p) (f q)

lemma unique {L : List Entry} {f g : Fin L.length → Table (Data s)}
    (hf : Follows s L f) (hg : Follows s L g) : f = g := by
  funext i
  have h (j : ℕ) (hj : j < L.length) : f ⟨j,hj⟩ = g ⟨j,hj⟩ := by
    induction j using Nat.strong_induction_on with
    | ind j ih =>
      by_cases small : j < atoms s
      · exact (hf.1 _ ⟨j,small⟩ rfl).trans (hg.1 _ ⟨j,small⟩ rfl).symm
      obtain ⟨p,q,b,hp,hq,e,u⟩ := hf.2 ⟨j,hj⟩ (le_of_not_gt small)
      obtain ⟨a,c,d,_,_,e',v⟩ := hg.2 ⟨j,hj⟩ (le_of_not_gt small)
      rw [e] at e'
      obtain ⟨r,rest⟩ := Prod.mk.inj (Option.some.inj e')
      obtain ⟨t,w⟩ := Prod.mk.inj rest
      have ep : p = a := Fin.ext r
      have eq : q = c := Fin.ext t
      subst a c d
      rw [u,v,show f p = g p from ih p.val hp p.isLt,show f q = g q from ih q.val hq q.isLt]
  exact h i.val i.isLt

def result (s : ℕ) (L : List Entry) (f : Fin L.length → Table (Data s)) :=
  dictionary s ∪ ((List.ofFn f).drop (atoms s)).toFinset

private lemma follows_nodes {d : ℕ} {L : List (LNode (atoms s))} (inv : StateInv d L) :
    ∃ f : Fin (L.map entry).length → Table (Data s), Follows s (L.map entry) f ∧
      List.ofFn f = L.map (fun a => a.formula.table (atom s)) := by
  have bound (i : Fin (L.map entry).length) : i.val < L.length := by simpa using i.isLt
  let f := fun i : Fin (L.map entry).length => (L[i.val]'(bound i)).formula.table (atom s)
  refine ⟨f,⟨?_,?_⟩,?_⟩
  · intro i a e
    have key : (⟨i.val,bound i⟩ : Fin L.length) =
        ⟨a.val,lt_of_lt_of_le a.isLt inv.init_le⟩ := Fin.ext e
    have eq : (L[i.val]'(bound i)) = ⟨.atom a,0,none⟩ :=
      (congrArg L.get key).trans (inv.init_atoms a)
    unfold f; rw [eq]; rfl
  · intro i hi
    have spec := inv.parents_spec _ (bound i)
    cases e : (L[i.val]'(bound i)).parents with
    | none => rw [e] at spec; exact False.elim (hi.not_gt spec)
    | some triple =>
      obtain ⟨p,q,b⟩ := triple
      rw [e] at spec
      obtain ⟨hp,hq,form,_⟩ := spec
      refine ⟨⟨p,lt_trans hp i.isLt⟩,⟨q,lt_trans hq i.isLt⟩,b,hp,hq,?_,?_⟩
      · rw [List.getElem_map]; exact e
      · unfold f
        rw [form]
        cases b <;> rfl
  · apply List.ext_getElem
    · simp
    intro j _ _
    rw [List.getElem_ofFn,List.getElem_map]

private lemma drop_columns {X Y : Type} (f : X → Y) (L : List X) (n : ℕ) :
    (L.map f).drop n = (L.drop n).map f := by
  induction n generalizing L with
  | zero => simp
  | succ n ih =>
    cases L with
    | nil => simp
    | cons a L => exact ih L

/-- The scanner certifies every partial path, even in the middle of a
    layer. The number of gates is exact, not just a cardinality bound. -/
theorem accepted_program {w : Writer} {d : ℕ} {L : List Entry} (ok : Correct w)
    (ac : Accepted w (atoms s) d L) (high : ∀ e ∈ L, e.level ≤ height s) :
    ∃ f : Fin L.length → Table (Data s), Follows s L f ∧
      AllGatesSet (result s L f) ((dictionary s).card + (L.length - atoms s)) ∧
      ∀ g ∈ result s L f, MonotoneTable g := by
  obtain ⟨nodes,inv,rfl⟩ := lift_prefix ok ac
  obtain ⟨f,follow,eq⟩ := follows_nodes (s:=s) inv
  obtain ⟨d,dict,atoms_eq⟩ := instance_exists s
  have top (u : ℕ) (hu : u < nodes.length) : nodes[u].layer ≤ height s :=
    high _ (List.mem_map.mpr ⟨nodes[u],List.getElem_mem hu,rfl⟩)
  have cert := stateTables_allGates (h:=height s) d nodes inv top
  have card : d.dictProg.length = (dictionary s).card := by
    rw [← dict,List.toFinset_card_of_nodup d.prog_nodup]
  refine ⟨f,follow,?_⟩
  unfold result
  rw [eq,drop_columns,List.length_map]
  unfold stateTables at cert
  rw [card,dict,atoms_eq] at cert
  exact cert

end Multi.UnorderedGap.Atoms
