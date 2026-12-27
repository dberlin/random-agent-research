module

public import RankGraph

@[expose] public section
noncomputable section
namespace PartitionRank
open Classical GraphWitness Finset

variable {X I E F : Type*} [Field F]

/-- No more than `p` independent diagonal witnesses can survive a contraction
whose nonscalar terms separate the two distinguished endpoints. -/
theorem Outer.diagonal (s : Finset X) {M : X → X → F} {p : ℕ} (h : Outer M p)
    (ne : ∀ i ∈ s, M i i ≠ 0) (zero : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → M i j = 0) : s.card ≤ p := by
  induction s using Finset.induction_on generalizing M p with
  | empty => simp
  | @insert a s ha ih =>
    have eq := ne a (mem_insert_self _ _)
    have hp : p ≠ 0 := fun e => eq (by rw [h.zero_of_cost_zero e]; rfl)
    have vanish (i : X) (hi : i ∈ s) : M i a = 0 := zero i (mem_insert_of_mem hi)
      a (mem_insert_self _ _) (fun e => ha (e ▸ hi))
    have aux : s.card ≤ p-1 := by
      apply ih (h.pivot a a eq)
      · intro i hi
        simpa only [vanish i hi,zero_mul,sub_zero] using ne i (mem_insert_of_mem hi)
      · intro i hi j hj hij
        simpa only [vanish i hi,zero_mul,sub_zero] using
          zero i (mem_insert_of_mem hi) j (mem_insert_of_mem hj) hij
    rw [card_insert_of_notMem ha]
    omega

/-- Remove edge `e` and extend the surviving roles by an isolated selector. -/
def reduced (l : E → I) (e : E) (a : {j : E // j ≠ e}) : Option I := some (l a.val)

def insertSelector (x : I → X) (c : X) : Option I → X := fun u => Option.elim u c x

variable {l r : E → I} {e : E} {T : (I → X) → F} {D : (Option I → X) → F}

theorem reduced_valid {x : I → X} (hx : Valid l r x) (c : X) :
    Valid (reduced l e) (reduced r e) (insertSelector x c) := fun j => hx j.val

theorem selector_diagonal (eq : ∀ y, Valid (reduced l e) (reduced r e) y →
    D y = selector (l e) (r e) T y) {x : I → X} (hx : Valid l r x) :
    D (insertSelector x (x (l e))) = T x := by
  rw [eq _ (reduced_valid hx _)]
  simp [selector,mark,insertSelector,hx e,Function.comp_def]

theorem selector_vanish (eq : ∀ y, Valid (reduced l e) (reduced r e) y →
    D y = selector (l e) (r e) T y) {x : I → X} (hx : Valid l r x) {c : X}
    (hi : c ≠ x (l e)) (hj : c ≠ x (r e)) : D (insertSelector x c) = 0 := by
  rw [eq _ (reduced_valid hx _)]
  simp [selector,mark,insertSelector,hi,hj]

/-- On an original admissible box, the entire row side may also be used on
the selector axis. The diagonal return only needs the original edge here. -/
theorem selector_box (eq : ∀ y, Valid (reduced l e) (reduced r e) y →
    D y = selector (l e) (r e) T y) {A : I → Set X} (ha : Admissible l r A)
    {x : I → X} (hx : Accepts A x) {c : X} (hc : c ∈ A (l e)) :
    D (insertSelector x c) = if c = x (l e) then T x else 0 := by
  by_cases hi : c = x (l e)
  · subst c; rw [ite_eq_left rfl,selector_diagonal eq (ha.valid hx)]
  · have ne : c ≠ x (r e) := fun h => Set.disjoint_left.mp (ha e) hc (h.symm ▸ hx (r e))
    rw [ite_eq_right hi,selector_vanish eq (ha.valid hx) hi ne]

/-- Removing the exceptional labels on every axis is compatible with the
union of old and fresh sides, including on nonedges with repeated labels. -/
theorem adjoin_fresh {A B : I → Set X} {L : Finset X}
    (ha : Admissible l r A) (hb : Admissible l r B)
    (old : ∀ i x, x ∈ A i → x ∈ L) (fresh : ∀ i x, x ∈ B i → x ∉ L) :
    Admissible l r (fun i => A i ∪ B i) := by
  intro j
  apply Set.disjoint_left.mpr
  rintro x (hx|hx) (hy|hy)
  · exact Set.disjoint_left.mp (ha j) hx hy
  · exact fresh _ _ hy (old _ _ hx)
  · exact fresh _ _ hx (old _ _ hy)
  · exact Set.disjoint_left.mp (hb j) hx hy

/-- From a single, simultaneous correction and the contracted diagonal
criterion to a global completion. Different boxes need not have the same rows. -/
theorem diagonal_completion [Nontrivial I] [Fintype I] [Fintype E] [Fintype X]
    (i : I) (L : Finset X) {U : (I → X) → F} {c p : ℕ} (hu : Cost U c)
    (matrix : ∀ A, Admissible l r A → (∀ j x, x ∈ A j → x ∉ L) →
      ∃ M : X → X → F, Outer M p ∧
        (∀ a ∈ A i, ∀ b ∈ A i, a ≠ b → M a b = 0) ∧
        ∀ x, Accepts A x → T x ≠ U x → M (x i) (x i) ≠ 0) :
    Completes l r T (c + (Fintype.card I * L.card + 4 ^ Fintype.card E * p)) := by
  apply completion T U i L hu
  intro A ha fresh
  obtain ⟨M,hm,zero,ne⟩ := matrix A ha fresh
  let s := univ.filter (fun a => a ∈ A i ∧ M a a ≠ 0)
  have count := Outer.diagonal s hm (fun _ h => (mem_filter.mp h).2.2)
    (fun _ h _ h' => zero _ (mem_filter.mp h).2.1 _ (mem_filter.mp h').2.1)
  let J := {a : X // ∃ x, Accepts A x ∧ x i = a ∧ T x ≠ U x}
  have mem (a : J) : a.val ∈ s := by
    obtain ⟨x,hx,e,h⟩ := a.property
    exact mem_filter.mpr ⟨mem_univ _,e ▸ hx i,e ▸ ne x hx h⟩
  let f : J → s := fun a => ⟨a.val,mem a⟩
  have inj : Function.Injective f := by
    intro a b he
    have eq := congrArg (fun w : s => w.val) he
    exact Subtype.ext eq
  exact (Fintype.card_le_of_injective f inj).trans ((Fintype.card_coe s).le.trans count)

end PartitionRank
end
