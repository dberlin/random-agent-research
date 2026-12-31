module

public import AtomStages
import all UnorderedGap

@[expose] public section
noncomputable section
namespace Multi.UnorderedGap.Atoms
open Finset Classical Schedule
variable {s : ℕ}

private lemma closed_dictionary {S : Finset (Table (Data s))} (h : Closed (dictionary s) S)
    (g : Table (Data s)) (hg : g ∈ dictionary s) : Has S g := by
  obtain ⟨u,hu,rfl⟩ := mem_image.mp hg
  have en := (mem_filter.mp hu).2
  simp only [enabled] at en
  simp only [column]
  split
  · rename_i lo
    have ok : tests s u.2.1 u.2.2.2 := by
      rcases en with ⟨_,test,_⟩|⟨e,_⟩|e
      · exact test
      · omega
      · omega
    exact conjunction h _ _ _ ok _ lo
  · rename_i late
    split
    · rename_i eq
      apply disjunction h _ _ _ u.2.1.isLt
      rcases en with ⟨e,_⟩|⟨_,r,le,test⟩|e
      · omega
      · exact ⟨r,Nat.lt_succ_of_le le,test⟩
      · omega
    · obtain ⟨r,e⟩ := tests_nonempty s u.2.2.2
      have ok (b : Bit) := disjunction h _ b _ le_rfl ⟨r,r.isLt,e⟩
      exact Or.inr (h _ (atom_mem _) (.disj (ok 0) (ok 1)))

attribute [local instance high] Multi.UnorderedGap.tableEq

lemma exact_program (s : ℕ) : ∃ L : List (Table (Data s)),
    MonoProgram L ∧ L.Nodup ∧ L.toFinset = dictionary s :=
  complete (D:=Data s) (dictionary s) (fun _ hg => nonfree hg) (fun _ h => closed_dictionary h)

lemma universal_left (S : Finset (A s)) (small : S.card ≤ arity s) (f : A s → Bool) :
    ∃ X : Finset (Data s), 0 ∉ X ∧ ∀ i ∈ S, atom s i true X ↔ f i = true := by
  obtain ⟨r,e⟩ := restrict_rows S small f
  exact ⟨active s r,not_active r,fun i hi => (on_left i r).trans (e i hi)⟩

lemma universal_right (S : Finset (A s)) (small : S.card ≤ arity s) (f : A s → Bool) :
    ∃ X : Finset (Data s), 0 ∈ X ∧ ∀ i ∈ S, atom s i false X ↔ f i = true := by
  obtain ⟨r,e⟩ := restrict_rows S small f
  exact ⟨insert 0 (active s r),mem_insert_self ..,fun i hi => (on_right i r).trans (e i hi)⟩

private theorem instance_exists (s : ℕ) : ∃ d : AtomDict (dim s) (atoms s) (arity s),
    d.dictProg.toFinset = dictionary s ∧ d.atoms = atom s := by
  obtain ⟨L,p,nd,eq⟩ := exact_program s
  have nf : ∀ g ∈ L, ¬ Free g := fun _ hg => nonfree (eq ▸ List.mem_toFinset.mpr hg)
  have mem : ∀ i, atom s i ∈ L.toFinset := fun i => eq.symm ▸ atom_mem i
  have off : ∀ i X, 0 ∉ X → ¬atom s i false X := fun i _ h e =>
    h ((served (atom_mem i) e).1.resolve_left Bool.false_ne_true)
  have empty : ∀ i, ¬atom s i true ∅ := by
    intro i e
    obtain ⟨j,hj⟩ := (served (atom_mem i) e).2
    exact notMem_empty _ hj
  have zero' : ∀ i, ¬atom s i false {0} := by
    intro i e
    obtain ⟨j,hj⟩ := (served (atom_mem i) e).2
    exact Fin.succ_ne_zero j (mem_singleton.mp hj)
  exact ⟨⟨atom s,L,p,nd,nf,mem,atom_inj s,off,empty,zero',
    fun _ hg => proper (eq ▸ hg),universal_left,universal_right⟩,eq,rfl⟩

end Multi.UnorderedGap.Atoms
