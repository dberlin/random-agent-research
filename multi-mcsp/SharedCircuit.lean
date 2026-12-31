module

public import OracleReplay
public import AdjacentReversal.Base

@[expose] public section
noncomputable section
namespace Multi.OracleReplay
open AdjacentReversal Classical Finset

/-- A wire denotes a function of the unknown edge oracle. A free wire
    must be the *same* input on every oracle. -/
abbrev Wire (D A : Type) := Table D → Table A

def Available {D A : Type} (W : Finset (Wire D A)) (f : Wire D A) :=
  (∃ g : Table A, Free g ∧ f = fun _ => g) ∨ f ∈ W

/-- Each port is wired once, before specialization. In particular the
    guard cannot be chosen separately for the different graphs. -/
structure Ports {D A : Type} (W : Finset (Wire D A)) (B : Type) where
  flag : Wire D A
  data : B → Wire D A
  flag_ok : Available W flag
  data_ok : ∀ i, Available W (data i)

variable {D A B : Type} {a p : ℕ} {W : Finset (Wire D A)} {f : Wire D A}

def Ports.read [Fintype B] (args : Ports W B) (oracle : Table D → Table B) : Wire D A :=
  fun F b X => oracle F (decide (args.flag F b X)) (univ.filter fun i => args.data i F b X)

/-- A single graph-independent circuit with unrestricted fan-out. The two
    counters charge ordinary gates and oracle gates, respectively. -/
inductive Circuit (D A : Type) [Fintype D] : ℕ → ℕ → Finset (Wire D A) → Type where
  | start : Circuit D A 0 0 ∅
  | conj {a p : ℕ} {W : Finset (Wire D A)} {f g : Wire D A} :
      Circuit D A a p W → Available W f → Available W g →
      Circuit D A (a+1) p (insert (fun F => both (f F) (g F)) W)
  | disj {a p : ℕ} {W : Finset (Wire D A)} {f g : Wire D A} :
      Circuit D A a p W → Available W f → Available W g →
      Circuit D A (a+1) p (insert (fun F => either (f F) (g F)) W)
  | inv {a p : ℕ} {W : Finset (Wire D A)} {f : Wire D A} : Circuit D A a p W → Available W f →
      Circuit D A (a+1) p (insert (fun F => neg (f F)) W)
  | plain {a p : ℕ} {W : Finset (Wire D A)} (net : Circuit D A a p W) (args : Ports W D) :
      Circuit D A a (p+1) (insert (args.read id) W)
  | masked {a p : ℕ} {W : Finset (Wire D A)}
      (net : Circuit D A a p W) (args : Ports W (D ⊕ D)) :
      Circuit D A a (p+1) (insert (args.read maskTable) W)

structure Generator (D A : Type) [Fintype D] (a p : ℕ) where
  wires : Finset (Wire D A)
  circuit : Circuit D A a p wires
  out : Wire D A
  ready : Available wires out

def specialize (F : Table D) (W : Finset (Wire D A)) := W.image (fun g => g F)

theorem Available.atOracle (hf : Available W f) (F : Table D) : Has (specialize F W) (f F) := by
  rcases hf with ⟨g,free,rfl⟩|mem
  · exact .inl free
  · exact .inr (mem_image_of_mem _ mem)

theorem Ports.atOracle [Fintype B] (args : Ports W B) (oracle : Table D → Table B) (F : Table D) :
    Call (specialize F W) (oracle F) (args.read oracle F) := by
  refine ⟨fun b X => decide (args.flag F b X),fun b X => univ.filter fun i => args.data i F b X,
    ?_,?_,rfl⟩
  · simpa using args.flag_ok.atOracle F
  · intro i; simpa using (args.data_ok i).atOracle F

variable [Fintype D]

/-- Evaluating the shared circuit on any one graph gives an ordinary
    fixed-graph Uses derivation without changing either counter. -/
theorem Circuit.atOracle (c : Circuit D A a p W) (F : Table D) :
    Uses F (maskTable F) a p (specialize F W) := by
  induction c with
  | start => rw [specialize,image_empty]; exact .start
  | conj _ left right ih =>
    rw [specialize,image_insert]; exact .gate ih (.conj (left.atOracle F) (right.atOracle F))
  | disj _ left right ih =>
    rw [specialize,image_insert]; exact .gate ih (.disj (left.atOracle F) (right.atOracle F))
  | inv _ input ih =>
    rw [specialize,image_insert]; exact .gate ih (.inv (input.atOracle F))
  | plain _ args ih =>
    rw [specialize,image_insert]; exact .probe ih (.inl (args.atOracle id F))
  | masked _ args ih =>
    rw [specialize,image_insert]; exact .probe ih (.inr (args.atOracle maskTable F))

theorem Generator.atOracle (g : Generator D A a p) (F : Table D) :
    Uses F (maskTable F) a p (specialize F g.wires) ∧ Has (specialize F g.wires) (g.out F) :=
  ⟨g.circuit.atOracle F,g.ready.atOracle F⟩

end Multi.OracleReplay
