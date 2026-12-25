module
public import LinearExpansion
public import LinearCircuitWidth
public import LinearSubstitution

@[expose] public section
namespace PartialComposition.Secret.Linear
open scoped Classical
noncomputable section

/-- The symbol at each group is read through one bit. -/
def Binary {T A S : Type} (decode : (T → A) → S) : Prop :=
  ∃ (β : A → Bool) (read : (T → Bool) → S), ∀ x, decode x = read (β ∘ x)

variable {I J L W R T A S : Type} {w d : ℕ}

def anyGate (e : J → I → Prop) (x : Cube I) : Cube J :=
  fun j => decide (∃ i, e j i ∧ x i = true)

def allGate (e : J → I → Prop) (x : Cube I) : Cube J :=
  fun j => decide (∀ i, e j i → x i = true)

/-- Two output ports of a shared, layered monotone circuit. Each new layer
    has at most w gates; edges run only from the preceding layer. -/
inductive Circuit (w : ℕ) : {I : Type} → ℕ → (Cube I → Bool → Prop) → Prop
  | ports {I : Type} (port : Bool → I) : Circuit w 0 (fun x b => x (port b) = true)
  | disj {I J : Type} [Fintype J] {d : ℕ} {f : Cube J → Bool → Prop}
      (e : J → I → Prop) (size : Fintype.card J ≤ w) (tail : Circuit w d f) :
      Circuit w (d+1) (fun x => f (anyGate e x))
  | conj {I J : Type} [Fintype J] {d : ℕ} {f : Cube J → Bool → Prop}
      (e : J → I → Prop) (size : Fintype.card J ≤ w) (tail : Circuit w d f) :
      Circuit w (d+1) (fun x => f (allGate e x))

def Outputs (F : Family I L W) (x : Cube I) (b : Bool) := F.colorOr b x

theorem seed_circuit (w : ℕ) : Circuit w 0 (Outputs Printed.seed.family) := by
  let port : Bool → Fin 2 := fun b => if b then 1 else 0
  have e : Outputs Printed.seed.family = fun x b => x (port b) = true := by
    funext x b; simp [Outputs, Family.colorOr, Printed.seed, Family.Hits, port]
  rw [e]; exact Circuit.ports port

theorem pad_circuit {n N : ℕ} (P : Printed n) (le : n ≤ N) (size : n ≤ w)
    (h : Circuit w d (Outputs P.family)) :
    Circuit w (d+1) (Outputs (P.pad le).family) := by
  let e : Fin n → Fin N → Prop := fun i j => Fin.castLE le i = j
  have eq : Outputs (P.pad le).family = fun x => Outputs P.family (anyGate e x) := by
    funext x b
    have a : anyGate e x = x ∘ (Fin.castLEEmb le) := by
      funext i; simp [anyGate, e]
    rw [a]; exact propext (remap_color P.family (Fin.castLEEmb le) x b)
  rw [eq]; exact Circuit.disj e (by simpa using size) h

private theorem three_layers [Fintype I] [Fintype R] [Fintype T] [Fintype L] [DecidableEq S]
    (F : Family I L W) (decode : (T → A) → S) (binary : Binary decode)
    (label : Option I → Unit → S) (wire : Family.Bits R Unit T A → J)
    (small : Fintype.card (R × T × Bool) ≤ w) (mid : Fintype.card (R × (T → Bool)) ≤ w)
    (last : Fintype.card I ≤ w) (h : Circuit w d (Outputs F)) :
    Circuit w (d+3) (Outputs ((F.expand R decode label).remap wire)) := by
  obtain ⟨β,read,hb⟩ := binary
  let e : R × T × Bool → J → Prop := fun z j =>
    ∃ a, β a = z.2.2 ∧ wire ((z.1,()),z.2.1,a) = j
  let g : R × (T → Bool) → R × T × Bool → Prop := fun z y =>
    ∃ t, (z.1,t,z.2 t) = y
  let o : I → R × (T → Bool) → Prop := fun i z => read z.2 = label (some i) ()
  have eq : Outputs ((F.expand R decode label).remap wire) =
      fun x => Outputs F (anyGate o (allGate g (anyGate e x))) := by
    funext x b
    have val : anyGate o (allGate g (anyGate e x)) = substituted β read label wire x := by
      funext i
      have row (r : R) (t : T) (u : Bool) : anyGate e x (r,t,u) = true ↔
          ∃ a, β a = u ∧ x (wire ((r,()),t,a)) = true := by
        simp only [anyGate, e, decide_eq_true_eq]
        constructor
        · rintro ⟨j,⟨a,v,rfl⟩,hit⟩; exact ⟨a,v,hit⟩
        · rintro ⟨a,v,hit⟩; exact ⟨_,⟨a,v,rfl⟩,hit⟩
      have pattern (r : R) (u : T → Bool) : allGate g (anyGate e x) (r,u) = true ↔
          ∀ t, ∃ a, β a = u t ∧ x (wire ((r,()),t,a)) = true := by
        simp only [allGate, decide_eq_true_eq]
        constructor
        · exact fun a t => (row r t _).mp (a _ ⟨t,rfl⟩)
        · rintro a _ ⟨t,rfl⟩; exact (row r t _).mpr (a t)
      apply Bool.eq_iff_iff.mpr
      simp only [anyGate, substituted, decide_eq_true_eq, Prod.exists, o, pattern]
    rw [val]
    exact propext (substitute_color F decode β read hb label wire x b)
  rw [eq]
  exact Circuit.disj e small (Circuit.conj g mid (Circuit.disj o last h))

theorem expand_circuit {N t : ℕ} {l : List ℕ} (large : 16 ≤ depth N) (fit : Fits N (t :: l))
    (chain : (t :: l).IsChain (fun t u => 2*u+1 ≤ 3*t))
    (P : Printed (inputs N l)) (D : Slot N t) (binary : Binary D.decode)
    (h : Circuit (N^2054) d (Outputs P.family)) :
    Circuit (N^2054) (d+3) (Outputs (expand P D (weight (bits N) l)).family) := by
  obtain ⟨small,mid,last⟩ := circuit_width large fit chain
  exact three_layers P.family D.decode binary (name N) (flatten N t (weight (bits N) l))
    (by simpa [Group] using small) (by simpa [Group] using mid) (by simpa using last) h

#check expand_circuit
#print axioms expand_circuit
end
end PartialComposition.Secret.Linear
