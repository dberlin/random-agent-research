module

public import PowerCoreAxes
public import PowerListPackInitial
public import PowerContractTest

/-! The maximum is over compatible tests on the presently available
active positions. The passive list is not reduced between trials. -/
@[expose] public section
noncomputable section
namespace SliceCore.TensorTransport.Power.Passive
open Classical Finset PivotSchedule ListPack

variable {I J F L : Type} [Fintype I] [Fintype J] [Field F]
  {X : I → Type} {Y : J → Type}
  (H : SimpleGraph I) (G : SimpleGraph J) (C : I → J → Prop)
  (a : ∀ i, X i → L) (b : ∀ j, Y j → L)
  (T : (∀ j, Y j) → (∀ i, X i) → F)
  {s α ε : ℝ} {S D : ∀ i, Finset (X i)} {Q P : Finset (∀ j, Y j)}

structure Test (D S : ∀ i, Finset (X i)) (Q : Finset (∀ j, Y j)) : Prop where
  inside : ∀ i, S i ⊆ D i
  good : Admissible H.Adj a S
  eligible : ∀ p ∈ Q, Valid G.Adj b p
  compatible : ∀ p ∈ Q, Compatible C a b S p

variable {H G C a b}

omit [Fintype J] in
theorem Test.restrict {U : ∀ i, Finset (X i)} (ok : Test H G C a b D S Q)
    (sub : ∀ i, U i ⊆ S i) (list : P ⊆ Q) : Test H G C a b D U P :=
  ⟨fun i => Subset.trans (sub i) (ok.inside i), admissible_subset ok.good sub,
   fun p hp => ok.eligible p (list hp), fun p hp i j e x hx =>
     ok.compatible p (list hp) i j e x (sub i hx)⟩

omit [Fintype J] in
/-- An arbitrary axis restriction of the packed list yields actual positions
and members of the test. No change of basis or new list index is required. -/
theorem Test.core {cap : ℕ} (ok : Test H G C a b D S Q) (hs : 1 < s) (ha : 0 < α)
    (box : AxesAt s (multiplier α) (fun _ : Unit => pack (subfamily T S Q)) ε cap) :
    ∃ U P, Test H G C a b D U P ∧ (∀ i, U i ⊆ S i) ∧ P ⊆ Q ∧
      (∀ i, (U i).card ≤ cap) ∧ P.card ≤ cap ∧
      (1-ε)*weighted s α (subfamily T S Q) ≤ weighted s α (subfamily T U P) := by
  obtain ⟨Z,cards,lower⟩ := box.finsets hs (multiplier_pos ha)
  let A : ∀ i, Finset (S i) := fun i => Z (some i)
  let U := flatten A
  let B : Finset ↥Q := Z none
  let P := B.image Subtype.val
  have list : P ⊆ Q := by
    intro p hp
    obtain ⟨q,_,rfl⟩ := mem_image.mp hp
    exact q.property
  refine ⟨U,P,ok.restrict (flatten_sub A) list,flatten_sub A,list,?_,?_,?_⟩
  · intro i
    rw [show (U i).card = (Z (some i)).card from flatten_size A i,cards]
    exact min_le_left _ _
  · rw [show P.card = (Z none).card from card_image_of_injective B Subtype.val_injective,cards]
    exact min_le_left _ _
  · let f : ∀ j, Z j → Axes P (fun i => ↥(U i)) j
      | none => fun z => ⟨z.val.val,mem_image.mpr ⟨z.val,z.property,rfl⟩⟩
      | some i => fun z => ⟨z.val.val,mem_image.mpr ⟨z.val,z.property,rfl⟩⟩
    exact lower.trans (energy_restrict_le hs (multiplier_pos ha) f id
      (fun _ : Unit => pack (subfamily T U P)))

variable [∀ i, Fintype (X i)] [∀ j, Fintype (Y j)]
  (H G C a b s α D)

theorem test_maximizer :
    ∃ S Q, Test H G C a b D S Q ∧ ∀ U P, Test H G C a b D U P →
      weighted s α (subfamily T U P) ≤ weighted s α (subfamily T S Q) := by
  let choices := univ.filter fun (u : (∀ i, Finset (X i)) × Finset (∀ j, Y j)) =>
    Test H G C a b D u.1 u.2
  have ne : choices.Nonempty := by
    refine ⟨(fun _ => ∅,∅),mem_filter.mpr ⟨mem_univ _,?_⟩⟩
    exact ⟨fun _ => empty_subset _,fun _ _ hx => (notMem_empty _ hx).elim,
      fun _ hp => (notMem_empty _ hp).elim, fun _ hp => (notMem_empty _ hp).elim⟩
  obtain ⟨u,h,best⟩ := choices.exists_max_image
    (fun p => weighted s α (subfamily T p.1 p.2)) ne
  exact ⟨u.1,u.2,(mem_filter.mp h).2,fun U P ok => best (U,P) (mem_filter.mpr ⟨mem_univ _,ok⟩)⟩

def trialMaximum : ℝ :=
  let S := (test_maximizer H G C a b T s α D).choose
  let Q := (test_maximizer H G C a b T s α D).choose_spec.choose
  weighted s α (subfamily T S Q)

theorem trial_max_attained : ∃ S Q, Test H G C a b D S Q ∧
    weighted s α (subfamily T S Q) = trialMaximum H G C a b T s α D := by
  have h := (test_maximizer H G C a b T s α D).choose_spec.choose_spec
  exact ⟨_,_,h.1,rfl⟩

variable {H G C a b D s α}

theorem Test.upper (ok : Test H G C a b D S Q) :
    weighted s α (subfamily T S Q) ≤ trialMaximum H G C a b T s α D :=
  (test_maximizer H G C a b T s α D).choose_spec.choose_spec.2 S Q ok

variable {T}

theorem trial_max_mono {U : ∀ i, Finset (X i)} (sub : ∀ i, D i ⊆ U i) :
    trialMaximum H G C a b T s α D ≤ trialMaximum H G C a b T s α U := by
  obtain ⟨S,Q,ok,eq⟩ := trial_max_attained H G C a b T s α D
  have large : Test H G C a b U S Q :=
    {ok with inside := fun i => Subset.trans (ok.inside i) (sub i)}
  exact eq.symm.trans_le (large.upper T)

theorem trial_max_le [Nonempty I] {r : ℕ} (hs : 1 < s) (ha : 0 < α)
    (hr : BoxBound H G C a b T r) :
    trialMaximum H G C a b T s α D ≤ tau G b * (r : ℝ) := by
  obtain ⟨S,Q,ok,eq⟩ := trial_max_attained H G C a b T s α D
  exact eq.symm.trans_le (initial_weighted H G C a b hs ha hr ok.good ok.eligible ok.compatible)

omit [Fintype I] [Fintype J] [∀ i, Fintype (X i)] [∀ j, Fintype (Y j)] in
private theorem multipliers (ha : 0 < α) (ha' : α ≤ 1) (i : Option I) : 1 ≤ multiplier α i := by
  unfold multiplier
  split
  · rw [← one_div]; exact (one_le_div ha).mpr ha'
  · exact le_rfl

theorem trial_max_floor (hs : 1 < s) (ha : 0 < α) (ha' : α ≤ 1)
    (pos : 0 < trialMaximum H G C a b T s α D) :
    1 ≤ ((Fintype.card I : ℝ)+1)^(s-1)*trialMaximum H G C a b T s α D := by
  obtain ⟨S,Q,_,eq⟩ := trial_max_attained H G C a b T s α D
  let W := fun _ : Unit => pack (subfamily T S Q)
  have ne : W ≠ 0 := by
    intro h
    have z := (energy_zero_iff hs (multipliers ha ha') W).mpr h
    exact pos.ne (z.symm.trans eq)
  have bound := energy_floor hs (multipliers ha ha') W ne
  rw [Fintype.card_option,Nat.cast_add,Nat.cast_one] at bound
  rw [← eq]
  exact bound

/-- A zero stage terminates even when some sides have already disappeared.
Singleton tests suffice; there is no assumption that the maximum stays positive. -/
theorem trial_vanishes (hs : 1 < s) (ha : 0 < α) (ha' : α ≤ 1)
    (zero : trialMaximum H G C a b T s α D ≤ 0)
    {p : ∀ j, Y j} {x : ∀ i, X i} (inside : ∀ i, x i ∈ D i)
    (valid : Valid H.Adj a x) (eligible : Valid G.Adj b p)
    (compat : ∀ i j, C i j → a i (x i) ≠ b j (p j)) : T p x = 0 := by
  let S := fun i => ({x i} : Finset (X i))
  let Q := ({p} : Finset (∀ j, Y j))
  have ok : Test H G C a b D S Q := by
    refine ⟨fun i => singleton_subset_iff.mpr (inside i),?_,?_,?_⟩
    · intro i u hu j _ edge v hv
      rw [mem_singleton.mp hu,mem_singleton.mp hv]
      exact valid i j edge
    · intro q hq
      rw [mem_singleton.mp hq]; exact eligible
    · intro q hq i j edge u hu
      rw [mem_singleton.mp hq,mem_singleton.mp hu]
      exact compat i j edge
  let W := fun _ : Unit => pack (subfamily T S Q)
  have z := (energy_zero_iff hs (multipliers ha ha') W).mp
    (le_antisymm ((ok.upper (s:=s) (α:=α) T).trans zero) (energy_nonneg hs (multiplier_pos ha) W))
  let y : ∀ j, Axes Q (fun i => ↥(S i)) j
    | none => ⟨p,mem_singleton_self _⟩
    | some i => ⟨x i,mem_singleton_self _⟩
  exact congrFun (congrFun z ()) y

#print axioms Test.core
#print axioms trial_max_attained
#print axioms trial_max_mono
#print axioms trial_max_le
#print axioms trial_max_floor
#print axioms trial_vanishes
end SliceCore.TensorTransport.Power.Passive
