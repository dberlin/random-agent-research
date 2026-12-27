module

public import Mathlib

@[expose] public section

/-!
Unbounded fan-in AND/OR circuits over literals, with wire count and levels.
-/

namespace VectorScores

/-- AND/OR circuit with inputs `V` and gates `γ`. A gate reads literals `(wire, sign)` on
inputs or on gates of strictly smaller level. -/
structure ACircuit (V γ : Type) where
  isOr : γ → Bool
  ins : γ → Finset ((V ⊕ γ) × Bool)
  level : γ → ℕ
  wf : ∀ g p, p ∈ ins g → ∀ g', p.1 = Sum.inr g' → level g' < level g

namespace ACircuit

variable {V γ : Type}

/-- The value of a gate: an OR gate is true iff some literal it reads is true, an AND gate iff
all are. A literal `(w, s)` is true iff the wire `w` carries the value `s`. -/
def eval (c : ACircuit V γ) (x : V → Bool) (g : γ) : Bool :=
  if c.isOr g then
    decide (∃ p : {p // p ∈ c.ins g}, (match _h : p.1.1 with
      | .inl v => x v == p.1.2
      | .inr g' => eval c x g' == p.1.2) = true)
  else
    decide (∀ p : {p // p ∈ c.ins g}, (match _h : p.1.1 with
      | .inl v => x v == p.1.2
      | .inr g' => eval c x g' == p.1.2) = true)
termination_by c.level g
decreasing_by
  all_goals exact c.wf g _ (Subtype.prop _) g' ‹_›

/-- The value of a literal. -/
def lit (c : ACircuit V γ) (x : V → Bool) (p : (V ⊕ γ) × Bool) : Bool :=
  match p.1 with
  | .inl v => x v == p.2
  | .inr g => c.eval x g == p.2

@[simp] theorem lit_inl (c : ACircuit V γ) (x : V → Bool) (v : V) (s : Bool) :
    c.lit x (Sum.inl v, s) = (x v == s) := rfl

@[simp] theorem lit_inr (c : ACircuit V γ) (x : V → Bool) (g : γ) (s : Bool) :
    c.lit x (Sum.inr g, s) = (c.eval x g == s) := rfl

theorem eval_eq (c : ACircuit V γ) (x : V → Bool) (g : γ) :
    c.eval x g = if c.isOr g then decide (∃ p ∈ c.ins g, c.lit x p = true)
      else decide (∀ p ∈ c.ins g, c.lit x p = true) := by
  have key : ∀ p : {p // p ∈ c.ins g}, (match _h : p.1.1 with
      | .inl v => x v == p.1.2
      | .inr g' => eval c x g' == p.1.2) = c.lit x p.1 := by
    rintro ⟨⟨w, s⟩, hp⟩
    cases w <;> rfl
  rw [eval]
  simp only [key]
  split
  · exact decide_eq_decide.2 ⟨fun ⟨p, h⟩ => ⟨p.1, p.2, h⟩, fun ⟨p, hp, h⟩ => ⟨⟨p, hp⟩, h⟩⟩
  · exact decide_eq_decide.2 ⟨fun h p hp => h ⟨p, hp⟩, fun h p => h p.1 p.2⟩

theorem eval_or (c : ACircuit V γ) (x : V → Bool) {g : γ} (h : c.isOr g = true) :
    c.eval x g = true ↔ ∃ p ∈ c.ins g, c.lit x p = true := by
  rw [eval_eq]; simp [h]

theorem eval_and (c : ACircuit V γ) (x : V → Bool) {g : γ} (h : c.isOr g = false) :
    c.eval x g = true ↔ ∀ p ∈ c.ins g, c.lit x p = true := by
  rw [eval_eq]; simp [h]

/-- The number of wires: the total fan-in. -/
def wires [Fintype γ] (c : ACircuit V γ) : ℕ := ∑ g, (c.ins g).card

/-- Relabel the inputs. -/
def map {V' : Type} [DecidableEq V'] [DecidableEq γ] (c : ACircuit V γ) (f : V → V') :
    ACircuit V' γ where
  isOr := c.isOr
  ins g := (c.ins g).image (Prod.map (Sum.map f id) id)
  level := c.level
  wf := by
    intro g p hp g' hg'
    obtain ⟨⟨w, s⟩, hq, rfl⟩ := Finset.mem_image.1 hp
    cases w with
    | inl v => simp at hg'
    | inr g'' =>
      simp only [Prod.map_fst, Sum.map_inr, id_eq, Sum.inr.injEq] at hg'
      exact c.wf g _ hq g' (by rw [hg'])

theorem map_level {V' : Type} [DecidableEq V'] [DecidableEq γ] (c : ACircuit V γ) (f : V → V')
    (g : γ) : (c.map f).level g = c.level g := rfl

theorem map_wires {V' : Type} [DecidableEq V'] [DecidableEq γ] [Fintype γ] (c : ACircuit V γ)
    (f : V → V') : (c.map f).wires ≤ c.wires :=
  Finset.sum_le_sum fun _ _ => Finset.card_image_le

theorem map_eval {V' : Type} [DecidableEq V'] [DecidableEq γ] (c : ACircuit V γ) (f : V → V')
    (x : V' → Bool) (g : γ) : (c.map f).eval x g = c.eval (fun v => x (f v)) g := by
  induction hn : c.level g using Nat.strong_induction_on generalizing g with
  | _ n ih =>
    have key : ∀ p ∈ c.ins g, (c.map f).lit x (Prod.map (Sum.map f id) id p) =
        c.lit (fun v => x (f v)) p := by
      rintro ⟨w, s⟩ hp
      cases w with
      | inl v => rfl
      | inr g' =>
        have := ih _ (hn ▸ c.wf g _ hp g' rfl) g' rfl
        simp [this]
    rw [eval_eq, eval_eq]
    have hins : (c.map f).ins g = (c.ins g).image (Prod.map (Sum.map f id) id) := rfl
    have hor : (c.map f).isOr g = c.isOr g := rfl
    rw [hins, hor]
    simp only [Finset.exists_mem_image, Finset.forall_mem_image]
    split
    · exact decide_eq_decide.2 (exists_congr fun p => and_congr_right fun hp => by rw [key p hp])
    · exact decide_eq_decide.2 (forall_congr' fun p => forall_congr' fun hp => by rw [key p hp])

end ACircuit

end VectorScores
