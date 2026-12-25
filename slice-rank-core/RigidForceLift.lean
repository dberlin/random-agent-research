module

public import SlackProtectLift
public import SlackNest
public import TwoListGuardBase

@[expose] public section
noncomputable section
namespace SliceCore.Block.Rectangular
open Classical Slack Joint.TwoList
variable {I J F : Type} [Field F] {X : I → Type} [Fintype I] {l q : ℕ}
    {A : Box F X} {U : (∀ i, X i) → F} {p : Fin l → Pattern I}

/-- Only the reverse implication of Theorem 11, at a single table and list.
The decoded table is the actual projection for the competing sections. -/
def ReverseRigid (A : Box F X) (U : (∀ i, X i) → F) (p : Fin l → Pattern I) : Prop :=
  ∀ f trace, Rigid (A.project U) p f A.letters trace → Rigid U p f A.letters trace

/-- Theorem 12 at a single table and list, including all prescribed singletons. -/
def TraceLifts (A : Box F X) (U : (∀ i, X i) → F) (p : Fin l → Pattern I) : Prop :=
  ∀ a : Fin l → Finset I → (∀ i, X i) → F, LocalFactors p a →
    (∀ x, (∀ i, x i ∈ A.letters i) → U x = ∑ j, ∏ B ∈ (p j).parts, a j B x) →
    ∃ u : Fin l → Finset I → (∀ i, X i) → F, LocalFactors p u ∧
      (∀ x, U x = ∑ j, ∏ B ∈ (p j).parts, u j B x) ∧
      (∀ j B, B ∈ (p j).parts → ∀ x, (∀ i ∈ B, x i ∈ A.letters i) → u j B x = a j B x) ∧
      ∀ j i, {i} ∈ (p j).parts → ∀ x, u j {i} x = A.axis i (a j {i}) x

/-- No assumption on how the box was obtained, its size, or the nonemptiness
of its sides. The traces on the decoded table come from the supplied factors. -/
theorem ReverseRigid.lift (h : ReverseRigid A U p) : TraceLifts A U p := by
  intro a dep eq
  cases isEmpty_or_nonempty (∀ i, X i) with
  | inl empty => exact ⟨a,dep,fun x => (empty.false x).elim,fun _ _ _ _ _ => rfl,
      fun _ _ _ x => (empty.false x).elim⟩
  | inr nonempty =>
    obtain ⟨x₀⟩ := nonempty
    obtain ⟨u,hu,rep,pins,one⟩ := decode_list A U dep eq
    let f (j) (i : I) (v : X i) := u j {i} (Function.update x₀ i v)
    have hf (j i) (hi : {i} ∈ (p j).parts) (x) : u j {i} x = f j i (x i) := by
      apply hu j _ hi
      intro k hk; obtain rfl := Finset.mem_singleton.mp hk; simp
    obtain ⟨b,hb,total,keep,tr⟩ := h f a ⟨u,hu,rep,hf,pins⟩
    exact ⟨b,hb,total,tr,fun j i hi x => (keep j i hi x).trans
      ((hf j i hi x).symm.trans (one j i hi x))⟩

omit [Fintype I] in
theorem TraceLifts.extendsList (h : TraceLifts A U p) : Extends A.letters U p := by
  intro a dep eq
  obtain ⟨u,hu,rep,pins,_⟩ := h a dep eq
  exact ⟨u,hu,rep,pins⟩

theorem ReverseRigid.extendsList (h : ReverseRigid A U p) : Extends A.letters U p :=
  h.lift.extendsList

variable [Fintype J] {T : J → (∀ i, X i) → F}

/-- The full Theorem 11 tests, using the same sections on all mixtures. -/
def RigidPreserves (T : J → (∀ i, X i) → F) (q : ℕ) (A : Box F X) : Prop :=
  ∀ (E : Type) [Field E] (g : F →+* E) (c : J → E) (l : ℕ), l < q →
    ∀ (p : Fin l → Pattern I) f trace,
      Rigid (fun x => ∑ j, c j * g (T j x)) p f A.letters trace ↔
      Rigid (fun x => ∑ j, c j * g (A.project (T j) x)) p f A.letters trace

/-- Agreement and the fibre identities of `rigid_sections` suffice for the
projection formulation, for any choice of the decoded tables. -/
theorem RigidPreserves.of_sections (V : J → (∀ i, X i) → F)
    (agree : ∀ j x, (∀ i, x i ∈ A.letters i) → V j x = T j x)
    (fix : ∀ i j x, (A.decoder i).lift (fun v => V j (Function.update x i v)) (x i) = V j x)
    (same : ∀ (E : Type) [Field E] (g : F →+* E) (c : J → E) (l : ℕ), l < q →
      ∀ (p : Fin l → Pattern I) f trace,
        Rigid (fun x => ∑ j, c j * g (T j x)) p f A.letters trace ↔
        Rigid (fun x => ∑ j, c j * g (V j x)) p f A.letters trace) : RigidPreserves T q A := by
  have proj (j) : A.project (T j) = V j := by
    rw [← A.decode_eq _ Finset.univ.toList (by simp)]
    exact Rect.reconstruct _ _ _ (agree j) (fun i => fix i j) _ (by simp)
  intro E _ g c l hl p f trace
  simpa only [proj] using same E g c l hl p f trace

/-- Selecting a single tensor over the ground field supplies the individual
reverse tests for Theorem 22, without assuming a property of arbitrary mixtures. -/
theorem RigidPreserves.reverse (h : RigidPreserves T q A) (j : J) (hl : l < q)
    (p : Fin l → Pattern I) : ReverseRigid A (T j) p := by
  intro f trace
  simpa [Pi.single_apply] using (h F (RingHom.id F) (Pi.single j 1) l hl p f trace).mpr

theorem RigidPreserves.lifts (h : RigidPreserves T q A) (E : Type) [Field E]
    (g : F →+* E) (c : J → E) (l : ℕ) (hl : l < q) (p : Fin l → Pattern I) :
    TraceLifts (A.toField g) (fun x => ∑ j, c j * g (T j x)) p := by
  apply ReverseRigid.lift
  intro f trace
  rw [A.project_mixture T g c]
  exact (h E g c l hl p f trace).mpr

/-- Theorems 11 and 12 share the physical box and every ground-field section.
The quantitative bound applies to this single simultaneous witness. -/
theorem rigid_and_lift [∀ i, Fintype (X i)] [∀ i, Nonempty (X i)]
    (T : J → (∀ i, X i) → F) (q : ℕ) (hq : 0 < q) :
    ∃ A : Box F X, (∀ i, (A.letters i).card ≤ Fintype.card J * cost q (Fintype.card I - 1)) ∧
      RigidPreserves T q A ∧
      ∀ (E : Type) [Field E] (g : F →+* E) (c : J → E) (l : ℕ), l < q →
        ∀ p : Fin l → Pattern I, TraceLifts (A.toField g) (fun x => ∑ j, c j * g (T j x)) p := by
  obtain ⟨S,V,size,agree,sec,same⟩ := rigid_sections T q hq
  choose D fix using sec
  have h : RigidPreserves T q ⟨S,D⟩ := RigidPreserves.of_sections V agree fix same
  exact ⟨⟨S,D⟩,size,h,h.lifts⟩

#check ReverseRigid.lift
#print axioms ReverseRigid.lift
#check ReverseRigid.extendsList
#print axioms ReverseRigid.extendsList
#check RigidPreserves.of_sections
#print axioms RigidPreserves.of_sections
#check RigidPreserves.reverse
#print axioms RigidPreserves.reverse
#check rigid_and_lift
#print axioms rigid_and_lift
end SliceCore.Block.Rectangular
