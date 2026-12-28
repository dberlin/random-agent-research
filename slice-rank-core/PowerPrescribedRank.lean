module

public import PowerPassiveInitial
public import PowerIterationRank

/-! The prescribed singleton rank is an actual minimum over decompositions
on the original axes. Currying does not grant a new singleton direction. -/
@[expose] public section
noncomputable section
namespace SliceCore.TensorTransport.Power.Prescribed
open Classical Finset

variable {I L F : Type} {X : I → Type} [Field F] (A : Finset I)

abbrev PassiveAxis (A : Finset I) := {i : I // i ∉ A}

def join (p : ∀ i : PassiveAxis A, X i.val) (x : ∀ i : A, X i.val) (i : I) : X i :=
  if h : i ∈ A then x ⟨i,h⟩ else p ⟨i,h⟩

@[simp] theorem join_active (p : ∀ i : PassiveAxis A, X i.val) (x : ∀ i : A, X i.val)
    (i : A) : join A p x i.val = x i := by
  simp [join,i.property]

@[simp] theorem join_passive (p : ∀ i : PassiveAxis A, X i.val) (x : ∀ i : A, X i.val)
    (i : PassiveAxis A) : join A p x i.val = p i := by
  simp [join,i.property]

@[simp] theorem join_parts (x : ∀ i, X i) :
    join A (fun i => x i.val) (fun i => x i.val) = x := by
  funext i
  unfold join
  split <;> rfl

variable (T : (∀ i, X i) → F)

def Admits (n : ℕ) : Prop :=
  ∃ (s : Fin n → A) (f : ∀ j, X (s j).val → F), Rect.Uses T (fun j => (s j).val) f

def curry (p : ∀ i : PassiveAxis A, X i.val) (x : ∀ i : A, X i.val) := T (join A p x)

/-- Only the unrestricted partners may depend on the passive tuple. -/
theorem admits_iff_shared (n : ℕ) : Admits A T n ↔ Shared (curry A T) n := by
  constructor
  · rintro ⟨s,f,g,away,eq⟩
    refine ⟨s,f,fun p => ⟨fun j x => g j (join A p x),?_,?_⟩⟩
    · intro j x y e
      apply away
      intro i hi
      unfold join
      split
      · exact e _ (fun h => hi (congrArg Subtype.val h))
      · rfl
    · intro x
      simpa only [curry,join_active] using eq (join A p x)
  · rintro ⟨s,f,per⟩
    choose g away eq using per
    refine ⟨s,f,fun j x => g (fun i => x i.val) j (fun i => x i.val),?_,?_⟩
    · intro j x y e
      have hp : (fun i : PassiveAxis A => x i.val) = (fun i : PassiveAxis A => y i.val) := by
        funext i
        exact e _ (fun h => i.property (h.symm ▸ (s j).property))
      change g (fun i => x i.val) j (fun i => x i.val) = g (fun i => y i.val) j (fun i => y i.val)
      rw [hp]
      exact away _ j _ _ (fun i hi => e _ (fun h => hi (Subtype.ext h)))
    · intro x
      simpa only [curry,join_parts] using eq (fun i => x i.val) (fun i => x i.val)

variable [∀ i, Fintype (X i)]

theorem exists_decomposition (ha : A.Nonempty) : ∃ n, Admits A T n := by
  obtain ⟨i,hi⟩ := ha
  let e := Fintype.equivFin (X i)
  refine ⟨Fintype.card (X i), fun _ => ⟨i,hi⟩, fun j v => if j = e v then 1 else 0,
    fun j x => T (Function.update x i (e.symm j)), ?_, ?_⟩
  · intro j x y same
    apply congrArg T
    funext k
    by_cases h : k = i
    · subst k; simp
    · simp only [Function.update_of_ne h, same k h]
  · intro x
    simp [ite_mul, Function.update_eq_self]

def rank (ha : A.Nonempty) := Nat.find (exists_decomposition A T ha)

theorem ranked (ha : A.Nonempty) : Admits A T (rank A T ha) :=
  Nat.find_spec (exists_decomposition A T ha)

theorem rank_le (ha : A.Nonempty) {n : ℕ} (h : Admits A T n) : rank A T ha ≤ n :=
  Nat.find_min' (exists_decomposition A T ha) h

variable [Fintype I] (G : SimpleGraph I) (a : ∀ i, X i → L)

def restrict (U : ∀ i, Finset (X i)) (x : ∀ i, U i) := T (fun i => (x i).val)

theorem maximizer (ha : A.Nonempty) :
    ∃ S, ValidBox G.Adj a S ∧ ∀ U, ValidBox G.Adj a U →
      rank A (restrict T U) ha ≤ rank A (restrict T S) ha := by
  let choices := univ.filter (ValidBox G.Adj a)
  obtain ⟨i,hi⟩ := ha
  have ne : choices.Nonempty := ⟨fun _ => ∅,mem_filter.mpr ⟨mem_univ _,fun x =>
    (notMem_empty _ (x i).property).elim⟩⟩
  obtain ⟨S,hS,best⟩ := choices.exists_max_image (fun U => rank A (restrict T U) ⟨i,hi⟩) ne
  exact ⟨S,(mem_filter.mp hS).2,fun U ok => best U (mem_filter.mpr ⟨mem_univ _,ok⟩)⟩

def maximumRank (ha : A.Nonempty) : ℕ :=
  rank A (restrict T (maximizer A T G a ha).choose) ha

theorem greatest (ha : A.Nonempty) : IsGreatest
    {n | ∃ S, ValidBox G.Adj a S ∧ rank A (restrict T S) ha = n} (maximumRank A T G a ha) := by
  have h := (maximizer A T G a ha).choose_spec
  refine ⟨⟨_,h.1,rfl⟩,?_⟩
  rintro _ ⟨S,ok,rfl⟩
  exact h.2 S ok

omit [Fintype I] in
theorem completion_exists (ha : A.Nonempty) :
    ∃ n, ∃ W : (∀ i, X i) → F, (∀ x, Valid G.Adj a x → W x = T x) ∧ rank A W ha = n :=
  ⟨_,T,fun _ _ => rfl,rfl⟩

def completionRank (ha : A.Nonempty) : ℕ := Nat.find (completion_exists A T G a ha)

omit [Fintype I] in
theorem least (ha : A.Nonempty) : IsLeast
    {n | ∃ W : (∀ i, X i) → F, (∀ x, Valid G.Adj a x → W x = T x) ∧ rank A W ha = n}
    (completionRank A T G a ha) :=
  ⟨Nat.find_spec (completion_exists A T G a ha),fun _ => Nat.find_min' (completion_exists A T G a ha)⟩

theorem maximum_le_completion (ha : A.Nonempty) :
    maximumRank A T G a ha ≤ completionRank A T G a ha := by
  obtain ⟨W,agree,hW⟩ := (least A T G a ha).1
  obtain ⟨S,ok,hS⟩ := (greatest A T G a ha).1
  rw [← hW,← hS]
  obtain ⟨s,f,g,away,eq⟩ := ranked A W ha
  exact rank_le A _ ha ⟨s,fun j v => f j v.val,fun j x => g j (fun i => (x i).val),
    fun j x y h => away j _ _ (fun i hi => congrArg Subtype.val (h i hi)),
    fun x => (agree _ (ok x)).symm.trans (eq _)⟩

#print axioms admits_iff_shared
#print axioms ranked
#print axioms greatest
#print axioms least
#print axioms maximum_le_completion
end SliceCore.TensorTransport.Power.Prescribed
