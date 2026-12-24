module

public import Support
public import GuardCost

@[expose] public section
namespace SliceCore

noncomputable section
namespace Guard
open Finset

variable {r n p : ℕ}

/-- Omit X and B at the chosen index and select A there instead. -/
def pick (e : Tuple r n) (i : Fin r) : Finset (V r n p) :=
  let s := univ.erase (e i)
  insert (.inl (.a i (e i)))
    (s.image (fun j => .inl (.x i j)) ∪ s.image (fun j => .inl (.b i j)))

def plan (e : Tuple r n) : Finset (V r n p) :=
  insert (W e) (univ.biUnion (pick e)) ∪ pads r n p

lemma pick_bound (e : Tuple r n) (i : Fin r) (hn : 1 ≤ n) :
    (pick (p := p) e i).card ≤ 2*n-1 := by
  unfold pick
  dsimp only
  refine (card_insert_le _ _).trans (Nat.add_le_add_right ((card_union_le _ _).trans
    (Nat.add_le_add card_image_le card_image_le)) 1 |>.trans ?_)
  rw [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]
  omega

lemma plan_bound (e : Tuple r n) (hn : 1 ≤ n) :
    (plan (p := p) e).card ≤ r * (2*n-1) + 1 + p := by
  have hu : (univ.biUnion (pick (p := p) e)).card ≤ r * (2*n-1) := by
    refine card_biUnion_le.trans ?_
    simpa using sum_le_sum (s := univ) (fun i _ => pick_bound (p := p) e i hn)
  exact (card_union_le _ _).trans (Nat.add_le_add
    ((card_insert_le _ _).trans (Nat.add_le_add_right hu 1)) (le_of_eq card_pads))

lemma plan_x (e : Tuple r n) (i : Fin r) (j : Fin n) :
    Sum.inl (.x i j) ∈ plan (p := p) e ↔ j ≠ e i := by
  simp [plan, pick, W, pads]

lemma plan_a (e : Tuple r n) (i : Fin r) : Sum.inl (.a i (e i)) ∈ plan (p := p) e := by
  simp [plan, pick, W, pads]

lemma plan_b (e : Tuple r n) (i : Fin r) (j : Fin n) (hj : j ≠ e i) :
    Sum.inl (.b i j) ∈ plan (p := p) e := by
  simp [plan, pick, W, pads, hj]

lemma plan_w (e : Tuple r n) : W e ∈ plan (p := p) e :=
  mem_union_left _ (mem_insert_self _ _)

lemma plan_costs (e : Tuple r n) : Costs (plan (p := p) e) := by
  constructor
  · intro f
    by_cases h : f = e
    · subst f; exact .inr (plan_w e)
    obtain ⟨i, hi⟩ := Function.ne_iff.mp h
    exact .inl ⟨i, (plan_x e i _).mpr hi⟩
  · intro u v h
    cases h with
    | ab i j =>
      by_cases hj : j = e i
      · subst j; exact .inl (plan_a e i)
      · exact .inr (plan_b e i j hj)
    | xa i j =>
      by_cases hj : j = e i
      · subst j; exact .inr (plan_a e i)
      · exact .inl ((plan_x e i j).mpr hj)
    | xb i j l hne =>
      by_cases hj : j = e i
      · subst j; exact .inr (plan_b e i l hne.symm)
      · exact .inl ((plan_x e i j).mpr hj)
  · intro j
    exact mem_union_right _ (mem_image_of_mem _ (mem_univ j))

lemma critical (hr : 2 ≤ r) (hn : 1 ≤ n) (e : Tuple r n) :
    (graph hr).Critical (r * (2*n-1) + 1 + p) (W (p := p) e) := by
  have hc := (plan_costs (p := p) e).covers hr
  refine ⟨plan e, le_antisymm (plan_bound e hn) (lower hn hc), hc, plan_w e,
    complete (primary e), mem_frame.mpr ⟨_, .prim e, rfl⟩, ?_⟩
  intro t ht
  induction t using Fin.lastCases with
  | last => exact complete_last e
  | cast i =>
    rw [complete_cast, plan_x] at ht
    exact (ht rfl).elim

end Guard
end

open Guard in
/-- For every padding length, the last part has at least `n^r` critical
vertices in an ordered support of cover number `r * (2*n-1) + 1 + p`. -/
theorem guarded_support (r n p : ℕ) (hr : 2 ≤ r) (hn : 1 ≤ n) :
    ∃ (V : Type) (_ : Fintype V) (G : Support (Fin (r+1)) V) (S : Finset V),
      G.Ordered ∧ n ^ r ≤ S.card ∧
      (∀ v ∈ S, G.part v = Fin.last r ∧ G.Critical (r * (2*n-1) + 1 + p) v) ∧
      (∀ C, G.Covers C → r * (2*n-1) + 1 + p ≤ C.card) := by
  refine ⟨Guard.V r n p, inferInstance, graph hr, Finset.univ.image W,
    ordered_frame _ _ _, ?_, ?_, fun _ h => lower hn h⟩
  · rw [Finset.card_image_of_injective _ W_injective]
    simp [Tuple]
  · intro v hv
    obtain ⟨e, _, rfl⟩ := Finset.mem_image.mp hv
    exact ⟨rfl, critical hr hn e⟩

#print axioms guarded_support
end SliceCore
