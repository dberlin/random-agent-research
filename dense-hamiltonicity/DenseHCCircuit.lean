module

public import Mathlib.Data.Fintype.Basic

@[expose] public section

/-!
A circuit is a straight-line sequence of binary gates. The environment is the set
of available Boolean signals, so fan-out and reuse are free. A gate adds its
output without discarding either operand. The initial signals are projections.
-/
namespace DenseHC

abbrev Signal (X : Type) := X → Bool

def extend {X : Type} (S : Signal X → Prop) (f : Signal X) (g : Signal X) : Prop :=
  S g ∨ g = f

inductive Steps {X : Type} : (Signal X → Prop) → Nat → Signal X → Prop where
  | output {S : Signal X → Prop} {f : Signal X} (hf : S f) : Steps S 0 f
  | gate {S : Signal X → Prop} {f g out : Signal X} {n : Nat}
      (op : Bool → Bool → Bool) (hf : S f) (hg : S g)
      (rest : Steps (extend S (fun x => op (f x) (g x))) n out) :
      Steps S (n + 1) out

def Inputs {A : Type} (f : Signal (A → Bool)) : Prop := ∃ a : A, f = fun x => x a

def PromiseCircuit {A : Type} (Good F : (A → Bool) → Prop) (s : Nat) : Prop :=
  ∃ n ≤ s, ∃ f, Steps Inputs n f ∧ ∀ x, Good x → (f x = true ↔ F x)

def HasCircuit {A : Type} (F : (A → Bool) → Prop) (s : Nat) : Prop :=
  PromiseCircuit (fun _ => True) F s

def Signed {A E : Type} (p : (A → Bool) → E → Bool) : Prop :=
  ∀ e, ∃ a : A, ∃ u : Bool → Bool, ∀ x, p x e = u (x a)

def Distinct {I B : Type} (x : I × B → Bool) : Prop :=
  Function.Injective (fun (i : I) (j : B) => x (i, j))

/-- Absorb both input polarities into the gate table. A unary output map
can always be realized by a final gate, including for a bare input wire. -/
theorem Steps.substitute {X Y : Type} {S : Signal Y → Prop} {T : Signal X → Prop}
    {n : Nat} {f : Signal Y} (d : Steps S n f) (p : X → Y) (post : Bool → Bool)
    (h : ∀ g, S g → ∃ t, T t ∧ ∃ u : Bool → Bool, ∀ x, g (p x) = u (t x)) :
    Steps T (n + 1) (fun x => post (f (p x))) := by
  induction d generalizing T with
  | @output S f hf =>
    obtain ⟨t, ht, u, hu⟩ := h f hf
    apply Steps.gate (fun b _ => post (u b)) ht ht
    apply Steps.output
    exact Or.inr (funext fun x => congrArg post (hu x))
  | @gate S a b out n op ha hb _ ih =>
    obtain ⟨v, hv, u, hu⟩ := h a ha
    obtain ⟨w, hw, z, hz⟩ := h b hb
    apply Steps.gate (fun l r => op (u l) (z r)) hv hw
    apply ih
    intro g hg
    rcases hg with hold | rfl
    · obtain ⟨t, ht, i, hi⟩ := h g hold
      exact ⟨t, Or.inl ht, i, hi⟩
    · refine ⟨_, Or.inr rfl, id, ?_⟩
      intro x
      exact congrArg₂ op (hu x) (hz x)

theorem signed_complement {A E : Type} {p : (A → Bool) → E → Bool}
    {F Good : (E → Bool) → Prop} {s : Nat} (hp : Signed p) (hg : ∀ x, Good (p x))
    (hc : PromiseCircuit Good F s) : HasCircuit (fun x => ¬ F (p x)) (s + 1) := by
  obtain ⟨n, hn, f, d, hf⟩ := hc
  refine ⟨n + 1, Nat.succ_le_succ hn, fun x => !(f (p x)), ?_, ?_⟩
  · apply Steps.substitute d p Bool.not
    rintro g ⟨e, rfl⟩
    obtain ⟨a, u, hu⟩ := hp e
    exact ⟨fun x => x a, ⟨a, rfl⟩, u, hu⟩
  · intro x _
    change (!(f (p x))) = true ↔ ¬ F (p x)
    rw [← hf (p x) (hg x)]
    cases f (p x) <;> decide

theorem ed_of_hc {I B E : Type} {p : (I × B → Bool) → E → Bool}
    {F Good : (E → Bool) → Prop} {s : Nat} (hp : Signed p) (hg : ∀ x, Good (p x))
    (he : ∀ x, F (p x) ↔ ¬ Distinct x) (hc : PromiseCircuit Good F s) :
    HasCircuit (Distinct (I := I) (B := B)) (s + 1) := by
  have eq : (fun x => ¬ F (p x)) = (Distinct (I := I) (B := B)) := by
    funext x
    exact propext ((not_congr (he x)).trans not_not)
  rw [← eq]
  exact signed_complement hp hg hc

end DenseHC
