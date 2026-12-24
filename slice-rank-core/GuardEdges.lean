module

public import Support
public import GuardFrame
public import Mathlib.Tactic.DeriveFintype

@[expose] public section
noncomputable section
namespace SliceCore.Guard
open Finset

inductive Atom (r n p : ℕ) where
  | x (i : Fin r) (j : Fin n)
  | a (i : Fin r) (j : Fin n)
  | b (i : Fin r) (j : Fin n)
  | pad (j : Fin p)
  deriving DecidableEq, Fintype

variable {r n p : ℕ}
abbrev V (r n p : ℕ) := Vertex (Fin (r+1)) (Atom r n p)
abbrev Row (r n p : ℕ) := Fin (r+1) → Option (Atom r n p)
abbrev Tuple (r n : ℕ) := Fin r → Fin n

/-- Put A in one of the first two parts different from X, and B in the last. -/
def other (hr : 2 ≤ r) (i : Fin r) : Fin r :=
  if i.val = 0 then ⟨1, hr⟩ else ⟨0, by omega⟩

lemma other_ne (hr : 2 ≤ r) (i : Fin r) : other hr i ≠ i := by
  unfold other
  split <;> intro h <;> have := congrArg Fin.val h <;> simp at this <;> omega

def axis (hr : 2 ≤ r) : Atom r n p → Fin (r+1)
  | .x i _ => i.castSucc
  | .a i _ => (other hr i).castSucc
  | .b _ _ | .pad _ => Fin.last r

def eligible : Atom r n p → Prop
  | .x _ _ => False
  | _ => True

inductive Pair : Atom r n p → Atom r n p → Prop where
  | ab (i j) : Pair (.a i j) (.b i j)
  | xa (i j) : Pair (.x i j) (.a i j)
  | xb (i j l) (h : j ≠ l) : Pair (.x i j) (.b i l)

lemma Pair.distinct {u v : Atom r n p} (h : Pair u v) (hr : 2 ≤ r) : axis hr u ≠ axis hr v := by
  cases h with
  | xa i j => simpa [axis] using (other_ne hr i).symm
  | ab | xb => simp [axis]

def primary (e : Tuple r n) : Row r n p := fun t =>
  if h : t.val < r then some (.x ⟨t.val, h⟩ (e ⟨t.val, h⟩)) else none

def guardRow (hr : 2 ≤ r) (u v : Atom r n p) : Row r n p := fun t =>
  if t = axis hr u then some u else if t = axis hr v then some v else none

def padding (j : Fin p) : Row r n p := fun t =>
  if t = Fin.last r then some (.pad j) else none

inductive Edge (hr : 2 ≤ r) : Row r n p → Prop where
  | prim (e : Tuple r n) : Edge hr (primary e)
  | guard {u v : Atom r n p} (h : Pair u v) : Edge hr (guardRow hr u v)
  | pad (j : Fin p) : Edge hr (padding j)

lemma Edge.valid (hr : 2 ≤ r) (b : Row r n p) (h : Edge hr b) : Valid (axis hr) b := by
  cases h with
  | prim e =>
    refine ⟨?_, Fin.last r, by simp [primary]⟩
    intro t u hu
    unfold primary at hu
    split at hu
    · cases hu; rfl
    · contradiction
  | guard huv =>
    rename_i u v
    constructor
    · intro t a ha
      unfold guardRow at ha
      split at ha
      · cases ha; exact Eq.symm (by assumption)
      · split at ha
        · cases ha; exact Eq.symm (by assumption)
        · contradiction
    · have hh : ¬(univ : Finset (Fin (r+1))) ⊆ {axis hr u, axis hr v} := by
        intro hsub
        have hc := (card_le_card hsub).trans (card_insert_le _ _)
        simp at hc
        omega
      obtain ⟨t, _, ht⟩ := not_subset.mp hh
      simp at ht
      exact ⟨t, by simp [guardRow, ht.1, ht.2]⟩
  | pad j =>
    refine ⟨?_, (⟨0, by omega⟩ : Fin r).castSucc, by simp [padding]; omega⟩
    intro t u hu
    unfold padding at hu
    split at hu
    · cases hu; exact Eq.symm (by assumption)
    · contradiction

def graph (hr : 2 ≤ r) : Support (Fin (r+1)) (V r n p) :=
  frame (axis hr) (Edge hr) (Edge.valid hr)

def W (e : Tuple r n) : V r n p := .inr (primary e, Fin.last r)

@[simp] lemma complete_cast (e : Tuple r n) (i : Fin r) :
    complete (primary (p := p) e) i.castSucc = .inl (.x i (e i)) := by
  simp [complete, primary, i.isLt]

@[simp] lemma complete_last (e : Tuple r n) :
    complete (primary (p := p) e) (Fin.last r) = W e := by
  simp [complete, primary, W]

lemma W_injective : Function.Injective (W (r := r) (n := n) (p := p)) := by
  intro e f h
  have hrow : primary (p := p) e = primary f := (Prod.mk.inj (Sum.inr.inj h)).1
  funext i
  have := congrFun (congrArg complete hrow) i.castSucc
  simpa using this

lemma charge_W (e : Tuple r n) : charge eligible (W (p := p) e) = W e := by
  have hn : ¬∃ u, eligible u ∧ ∃ i, primary (p := p) e i = some u := by
    rintro ⟨u, hu, i, hi⟩
    unfold primary at hi
    split at hi
    · cases hi; exact hu
    · contradiction
  simp [charge, W, hn]

/-- Real-vertex constraints after private fillers have been charged. -/
structure Costs (D : Finset (V r n p)) : Prop where
  prim : ∀ e : Tuple r n, (∃ i, Sum.inl (.x i (e i)) ∈ D) ∨ W e ∈ D
  pair : ∀ {u v : Atom r n p}, Pair u v → Sum.inl u ∈ D ∨ Sum.inl v ∈ D
  pad : ∀ j, Sum.inl (.pad j) ∈ D

lemma costs_of_cover {hr : 2 ≤ r} {C : Finset (V r n p)} (hc : (graph hr).Covers C) :
    Costs (C.image (charge eligible)) := by
  have hit {b : Row r n p} (h : Edge hr b) : ∃ t, complete b t ∈ C :=
    hc _ (mem_frame.mpr ⟨b, h, rfl⟩)
  constructor
  · intro e
    obtain ⟨t, ht⟩ := hit (.prim e)
    have hm := mem_image_of_mem (charge eligible) ht
    induction t using Fin.lastCases with
    | last => right; simpa only [complete_last, charge_W] using hm
    | cast i => left; exact ⟨i, by simpa only [complete_cast, charge] using hm⟩
  · intro u v h
    have he : eligible v := by cases h <;> trivial
    obtain ⟨z, ⟨t, ht⟩, hz⟩ := paid
      ⟨v, he, axis hr v, by simp [guardRow, (h.distinct hr).symm]⟩ (hit (.guard h))
    unfold guardRow at ht
    split at ht
    · cases ht; exact .inl hz
    · split at ht
      · cases ht; exact .inr hz
      · contradiction
  · intro j
    obtain ⟨z, ⟨t, ht⟩, hz⟩ := paid (E := eligible)
      ⟨.pad j, trivial, Fin.last r, by simp [padding]⟩ (hit (.pad j))
    unfold padding at ht
    split at ht
    · cases ht; exact hz
    · contradiction

lemma Costs.covers {C : Finset (V r n p)} (h : Costs C) (hr : 2 ≤ r) : (graph hr).Covers C := by
  intro x hx
  obtain ⟨b, hb, rfl⟩ := mem_frame.mp hx
  cases hb with
  | prim e =>
    rcases h.prim e with ⟨i, hi⟩ | hw
    · exact ⟨i.castSucc, by simpa using hi⟩
    · exact ⟨Fin.last r, by simpa using hw⟩
  | guard huv =>
    rename_i u v
    rcases h.pair huv with hu | hv
    · exact ⟨axis hr u, by simpa [complete, guardRow] using hu⟩
    · exact ⟨axis hr v, by simpa [complete, guardRow, (huv.distinct hr).symm] using hv⟩
  | pad j => exact ⟨Fin.last r, by simpa [complete, padding] using h.pad j⟩

end SliceCore.Guard
