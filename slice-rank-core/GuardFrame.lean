module

public import Support
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Fintype.Option
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

@[expose] public section
noncomputable section
namespace SliceCore.Guard

variable {I A : Type}

/-- The label of a private vertex records the entire partial edge and its part. -/
abbrev Vertex (I A : Type) := A ⊕ ((I → Option A) × I)

def complete (b : I → Option A) (t : I) : Vertex I A :=
  match b t with
  | some u => .inl u
  | none => .inr (b, t)

def part (axis : A → I) : Vertex I A → I
  | .inl u => axis u
  | .inr (_, t) => t

structure Valid (axis : A → I) (b : I → Option A) : Prop where
  placed : ∀ t u, b t = some u → axis u = t
  missing : ∃ t, b t = none

variable [Fintype I] [Fintype A]

def frame (axis : A → I) (P : (I → Option A) → Prop)
    (ok : ∀ b, P b → Valid axis b) : Support I (Vertex I A) := by
  classical
  refine ⟨part axis, (Finset.univ.filter P).image complete, ?_⟩
  intro x hx t
  obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hx
  unfold complete
  split
  · exact (ok b (Finset.mem_filter.mp hb).2).placed _ _ (by assumption)
  · rfl

lemma mem_frame {axis : A → I} {P : (I → Option A) → Prop}
    {ok : ∀ b, P b → Valid axis b} {x : I → Vertex I A} :
    x ∈ (frame axis P ok).edges ↔ ∃ b, P b ∧ complete b = x := by
  classical
  simp [frame]

private def code : Option A → ℕ
  | none => 0
  | some a => (Fintype.equivFin A a).val + 1

private lemma code_inj : Function.Injective (code (A := A)) := by
  intro a b h
  cases a <;> cases b <;> simp [code, Fin.val_inj] at h ⊢
  exact h

private def weight : Vertex I A → ℤ
  | .inl a => code (some a)
  | .inr (b, _) => -↑(∑ t, code (b t))

private lemma code_le {b c : I → Option A} {t : I}
    (h : weight (complete b t) ≤ weight (complete c t)) : code (b t) ≤ code (c t) := by
  cases hb : b t with
  | none => exact Nat.zero_le _
  | some u =>
    cases hc : c t <;> simp only [complete, hb, hc, weight, code] at h ⊢ <;> omega

/-- Positive codes suffice: domination would increase the code sum, but the
negative weight on any missing part of the dominating row forbids this. -/
lemma ordered_frame (axis : A → I) (P : (I → Option A) → Prop)
    (ok : ∀ b, P b → Valid axis b) : (frame axis P ok).Ordered := by
  refine ⟨weight, ?_⟩
  intro x hx y hy hxy
  obtain ⟨b, hb, rfl⟩ := mem_frame.mp hx
  obtain ⟨c, _, rfl⟩ := mem_frame.mp hy
  by_contra! h
  have hle (t : I) := code_le (h t)
  obtain ⟨t, ht⟩ := (ok b hb).missing
  have hsum : ∑ i, code (b i) ≤ ∑ i, code (c i) := by
    have hw := h t
    cases hc : c t with
    | none => simp only [complete, ht, hc, weight] at hw; omega
    | some u => simp only [complete, ht, hc, weight, code] at hw; omega
  have hne : c ≠ b := fun e => hxy (congrArg complete e.symm)
  obtain ⟨s, hs⟩ := Function.ne_iff.mp hne
  exact (not_lt_of_ge hsum) (Finset.sum_lt_sum (fun i _ => hle i)
    ⟨s, Finset.mem_univ _, lt_of_le_of_ne (hle s) (fun e => hs (code_inj e))⟩)

/-- Collapse every private filler with an eligible endpoint to one such
endpoint. This is a single map on vertices, so collisions can only save cost. -/
def charge (eligible : A → Prop) : Vertex I A → Vertex I A := by
  classical
  exact fun v => match v with
    | .inl u => .inl u
    | .inr (b, t) =>
      if h : ∃ u, eligible u ∧ ∃ i, b i = some u then .inl h.choose else .inr (b, t)

lemma paid [DecidableEq (Vertex I A)] {E : A → Prop} {b : I → Option A}
    {C : Finset (Vertex I A)}
    (he : ∃ u, E u ∧ ∃ i, b i = some u) (hit : ∃ t, complete b t ∈ C) :
    ∃ u, (∃ i, b i = some u) ∧ Sum.inl u ∈ C.image (charge E) := by
  classical
  obtain ⟨t, ht⟩ := hit
  cases h : b t with
  | some u =>
    refine ⟨u, ⟨t, h⟩, Finset.mem_image.mpr ⟨_, ht, ?_⟩⟩
    simp [complete, h, charge]
  | none =>
    refine ⟨he.choose, he.choose_spec.2, Finset.mem_image.mpr ⟨_, ht, ?_⟩⟩
    simp [complete, h, charge, he]

end SliceCore.Guard
