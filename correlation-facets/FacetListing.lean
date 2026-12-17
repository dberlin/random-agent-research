module
public import FacetReduction

@[expose] public section
namespace CorrelationFacets
open Finset

variable {V H : Type} [DecidableEq V] [DecidableEq H] [Fintype V] [Fintype H]
    {g : Graph V} (P : Helpers g H) (L : OrderList (Item V H)) (k : ℤ) (D : Finset V)

instance completeDecidable (x y z : Item V H) : Decidable (completes P k x y z) := by
  unfold completes; infer_instance

/-- A single pass over the item list finds the third vertex for a
    charged pair. No search over subsets is involved. -/
def third (x y : Item V H) := L.data.find? fun z => decide (completes P k x y z)

theorem third_swap (x y : Item V H) : third P L k x y = third P L k y x := by
  unfold third
  have h : (fun z => decide (completes P k x y z)) = (fun z => decide (completes P k y x z)) := by
    funext z
    have he : completes P k x y z ↔ completes P k y x z := ⟨completes_swap P,completes_swap P⟩
    exact decide_eq_decide.mpr he
  rw [h]

theorem third_spec (x y : Item V H) (hc : charge P k x y ≠ 0) :
    ∃ z, third P L k x y = some z ∧ completes P k x y z := by
  unfold third
  cases h : L.data.find? (fun z => decide (completes P k x y z)) with
  | none =>
    obtain ⟨z,hz⟩ := completion P k x y hc
    exact False.elim ((List.find?_eq_none.mp h z (L.mem z)) (decide_eq_true hz))
  | some z =>
    have hz := List.find?_some h
    exact ⟨z,rfl,of_decide_eq_true hz⟩

def listTest : Bit V H → Bit V H → Test (Bit V H)
  | .inl a,.inl b => some (if a = b then {ctl a} else both (vertices D))
  | .inl b,.inr i | .inr i,.inl b => some (mix b {i})
  | .inr i,.inr j => if i = j then tieTest P i else
    if charge P k i j = 0 then some (mix false {i,j}) else
      (third P L k i j).map fun z => both {i,j,z}

theorem listTest_swap (x y : Bit V H) : listTest P L k D x y = listTest P L k D y x := by
  rcases x with a|i <;> rcases y with b|j
  · by_cases h : a = b
    · subst b; rfl
    simp [listTest,h,Ne.symm h]
  · rfl
  · rfl
  · by_cases h : i = j
    · subst j; rfl
    simp only [listTest,ite_eq_right h,ite_eq_right (Ne.symm h),charge_swap P k j i,
      third_swap P L k j i,pair_comm i j,insert_comm i j]

def listRows : Form (Bit V H) (Test (Bit V H))
  | none => some ∅
  | some e => Sym2.lift ⟨listTest P L k D,listTest_swap P L k D⟩ e

theorem list_schedule : Schedule P k D (listRows P L k D) := by
  refine ⟨rfl,fun x y => ?_⟩
  change task P k D x y (listTest P L k D x y)
  rcases x with a|i <;> rcases y with b|j
  · rfl
  · rfl
  · rfl
  · simp only [task,listTest]
    split
    · rfl
    split
    · rfl
    rename_i hc
    obtain ⟨z,hz,hc'⟩ := third_spec P L k i j hc
    exact ⟨z,hc',by rw [hz]; rfl⟩

/-- No upper bound on the clique number: this also lists an integral
    kernel basis in the invalid case. The unique `none` entry denotes
    the added unit row, which is discarded from the basis. -/
theorem list_integral_basis (hd : Clique g D) (he : (D.card : ℤ) = k) :
    KernelBasis P k (listRows P L k D) ∧
    (∀ i, listRows P L k D i = none ↔ i = starCol P) := by
  have h := list_schedule P L k D
  exact ⟨integral_basis_of_schedule P hd he h,schedule_none P h⟩

/-- Reduction on an arbitrary graph, without supplying helper witnesses.
    The last vertex is new and isolated. -/
abbrev Augmented (V : Type) := V ⊕ Fin 1

def augment (g : Graph V) := unionGraph false g (completeGraph 1)

def graphHelpers (g : Graph V) (l : OrderList V) :
    Helpers (augment g) (Augmented V × Augmented V) :=
  let u := l.plus (finList 1)
  greedy (augment g) (.inr 0) (by
    rintro (i|i)
    · rfl
    · have hi : i = 0 := Subsingleton.elim _ _
      subst i; exact (augment g).loop _) u.data u.mem

omit [DecidableEq V] [Fintype V] in
theorem augmented_upper (g : Graph V) {k : ℤ} (hk : 1 ≤ k) :
    Upper (augment g) k ↔ Upper g k := by
  constructor
  · intro hu S hs
    have h := hu _ (clique_sum hs (clique_nil _) (Or.inr (Or.inr rfl)))
    simpa using h
  · intro hu
    exact union_upper hu (fun S hs => ((complete_max 1).1 S hs).trans (by omega))

omit [DecidableEq V] [Fintype V] in
theorem augmented_maximum (g : Graph V) {k : ℤ} (hk : 2 ≤ k) :
    Maximum (augment g) k ↔ Maximum g k := by
  rw [Maximum,Maximum,augmented_upper g (by omega)]
  apply and_congr_right
  intro _
  constructor
  · rintro ⟨S,hs,he⟩
    obtain ⟨hl,hr⟩ := clique_parts hs
    have hright := (complete_max 1).1 _ hr
    have hc := card_toLeft_add_card_toRight (u := S)
    obtain ⟨i,hi⟩ := card_pos.mp (show 0 < S.toLeft.card by omega)
    have hem : S.toRight = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro j hj
      exact Bool.false_ne_true (hs _ (mem_toLeft.mp hi) _ (mem_toRight.mp hj) (by simp))
    rw [hem,card_empty] at hc
    exact ⟨_,hl,by omega⟩
  · rintro ⟨S,hs,he⟩
    exact ⟨_,clique_sum hs (clique_nil _) (Or.inr (Or.inr rfl)),by simp [he]⟩

theorem graph_reduction (g : Graph V) (l : OrderList V) (hk : 2 ≤ k) :
    let f := normal (graphHelpers g l) k
    (∀ i, Six k (f i)) ∧ (Valid f ↔ Upper g k) ∧
    (Facet cor f ↔ Maximum g k) ∧ (Facet cut (toCut f) ↔ Maximum g k) := by
  have hf := (facet_iff (graphHelpers g l) hk).trans (augmented_maximum g hk)
  exact ⟨normal_six _ _, (valid_iff _ (by omega)).trans (augmented_upper g (by omega)),
    hf,(cut_facet_iff _).trans hf⟩

#print axioms graph_reduction
#print axioms list_integral_basis
end CorrelationFacets
