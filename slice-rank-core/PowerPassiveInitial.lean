module

public import PowerSharedCover
public import PowerPassiveBoxMin

/-! Restrict each passive box to the coordinates actually used by a test.
The recombined product stays admissible. No two different list members
are compared with each other. -/
@[expose] public section
noncomputable section
namespace SliceCore.TensorTransport.Power.Passive
open Classical Finset PivotSchedule

variable {I J F L : Type} [Fintype I] [Fintype J] [Field F]
  {X : I → Type} {Y : J → Type}
  (H : SimpleGraph I) (G : SimpleGraph J) (C : I → J → Prop)
  (a : ∀ i, X i → L) (b : ∀ j, Y j → L)

def Compatible (S : ∀ i, Finset (X i)) (p : ∀ j, Y j) : Prop :=
  ∀ i j, C i j → ∀ x ∈ S i, a i x ≠ b j (p j)

def Cross (S : ∀ i, Finset (X i)) (B : Box G b) : Prop :=
  ∀ i j, C i j → ∀ x ∈ S i, ∀ y ∈ B.val j, a i x ≠ b j y

/-- All active and passive sides are tested as a product, with singleton
factors on active sides shared by every passive tuple of this product. -/
def BoxBound (T : (∀ j, Y j) → (∀ i, X i) → F) (r : ℕ) : Prop :=
  ∀ (S : ∀ i, Finset (X i)) (B : Box G b),
    Admissible H.Adj a S → Cross G C a b S B → ∃ n ≤ r,
      Shared (fun p : {p // Contains G b B p} => fun x : ∀ i, S i =>
        T p.val (fun i => (x i).val)) n

/-- Keep precisely the projections of the members lying in this box. -/
def projected (Q : Finset (∀ j, Y j)) (B : Box G b) : Box G b :=
  ⟨fun j => (B.val j).filter fun y => ∃ p ∈ Q, Contains G b B p ∧ p j = y, by
    intro i x hx j hj adj y hy
    exact B.property i x (mem_filter.mp hx).1 j hj adj y (mem_filter.mp hy).1⟩

omit [Fintype I] in
theorem projected_cross {Q : Finset (∀ j, Y j)} {S : ∀ i, Finset (X i)}
    (hc : ∀ p ∈ Q, Compatible C a b S p) (B : Box G b) :
    Cross G C a b S (projected G b Q B) := by
  intro i j edge x hx y hy
  obtain ⟨p,hp,_,rfl⟩ := (mem_filter.mp hy).2
  exact hc p hp i j edge x hx

theorem projected_shared {T : (∀ j, Y j) → (∀ i, X i) → F} {r : ℕ}
    (hr : BoxBound H G C a b T r) {S : ∀ i, Finset (X i)} (hs : Admissible H.Adj a S)
    {Q : Finset (∀ j, Y j)} (hc : ∀ p ∈ Q, Compatible C a b S p) (B : Box G b) :
    ∃ n ≤ r, Shared (fun p : {p : Q // Contains G b B p.val} => (subfamily T S Q) p.val) n := by
  obtain ⟨n,le,slot,f,h⟩ := hr S (projected G b Q B) hs (projected_cross G C a b hc B)
  refine ⟨n,le,slot,f,fun p => h ⟨p.val.val,fun j => ?_⟩⟩
  exact mem_filter.mpr ⟨p.property j,p.val.val,p.val.property,p.property,rfl⟩

variable [Nonempty I] [∀ j, Fintype (Y j)]

/-- Theorem 33, initial simultaneous energy. No list singleton is allowed,
and the minimizing fractional cover is chosen independently of the test. -/
theorem initial_energy {T : (∀ j, Y j) → (∀ i, X i) → F} {r : ℕ} {s : ℝ}
    (hp : 1 < s) (hr : BoxBound H G C a b T r) {S : ∀ i, Finset (X i)}
    (hs : Admissible H.Adj a S) {Q : Finset (∀ j, Y j)}
    (hv : ∀ p ∈ Q, Valid G.Adj b p) (hc : ∀ p ∈ Q, Compatible C a b S p) :
    energy s (fun _ => 1) (subfamily T S Q) ≤ tau G b * (r : ℝ) := by
  obtain ⟨w,hw,mass⟩ := (tau_least G b).1
  choose n le shared using projected_shared H G C a b hr hs hc
  refine (fractional_energy (T := subfamily T S Q) hp
    (fun B p => Contains G b B p.val) w n hw.1 (fun p => hw.2 p.val (hv _ p.property)) shared).trans ?_
  rw [← mass,Finset.sum_mul]
  exact sum_le_sum fun B _ => mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (le B)) (hw.1 B)

#print axioms projected_cross
#print axioms projected_shared
#print axioms initial_energy

end SliceCore.TensorTransport.Power.Passive
