module

public import DenseHCGraph
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Fintype.Option

@[expose] public section

namespace DenseHC.Switch
open Sum
variable {V : Type}

abbrev Ext (V : Type) := V ⊕ Option Bool

def graph (G : DGraph V) (a b : Bool → V) : DGraph (Ext V)
  | inl i, inl j => G i j ∧ ∀ d, i = a d → j ≠ b d
  | inl i, inr (some d) => i = a d
  | inr (some d), inl j => j = b (!d)
  | inr none, inr (some _) => True
  | inr (some _), inr none => True
  | _, _ => False

/-- The directed order is old tail, near endpoint, middle, far endpoint,
    old head. The three internal vertices are reused in reverse order. -/
structure Trace (a b : Bool → V) (d : Bool) (g : Ext V → Ext V) : Prop where
  enter : g (inl (a d)) = inr (some d)
  near : g (inr (some d)) = inr none
  middle : g (inr none) = inr (some (!d))
  leave : g (inr (some (!d))) = inl (b d)

variable {G : DGraph V} {a b : Bool → V} {g : Ext V → Ext V} {d : Bool}

theorem bool_cases (d e : Bool) : e = d ∨ e = !d := by
  cases d <;> cases e <;> simp

theorem forced [Fintype V] (hg : Tour (graph G a b) g) : ∃ d, Trace a b d g := by
  obtain ⟨v,hv⟩ := hg.2.surj (inr none)
  have hadj := hg.1 v
  rw [hv] at hadj
  obtain ⟨d,hd⟩ : ∃ d, g (inr (some d)) = inr none := by
    rcases v with _|(_|d)
    · exact False.elim hadj
    · exact False.elim hadj
    · exact ⟨d,hv⟩
  have hm : g (inr none) = inr (some (!d)) := by
    have h := hg.1 (inr none)
    cases he : g (inr none) with
    | inl i => rw [he] at h; exact False.elim h
    | inr t =>
      cases t with
      | none => rw [he] at h; exact False.elim h
      | some e =>
        rcases bool_cases d e with rfl | eq
        · exact False.elim (hg.2.noPair hd he (k := inl (a e)) (by simp) (by simp))
        · rw [eq]
  have he : g (inl (a d)) = inr (some d) := by
    obtain ⟨w,hw⟩ := hg.2.surj (inr (some d))
    have h := hg.1 w
    rw [hw] at h
    rcases w with i|(_|e)
    · change i = a d at h
      rwa [← h]
    · rw [hm] at hw
      simp at hw
    · exact False.elim h
  refine ⟨d,he,hd,hm,?_⟩
  have h := hg.1 (inr (some (!d)))
  cases hw : g (inr (some (!d))) with
  | inl j =>
    rw [hw] at h
    change j = b (!(!d)) at h
    simp [h]
  | inr t =>
    cases t with
    | none =>
      have e := hg.2.inj (hw.trans hd.symm)
      simp at e
    | some e => rw [hw] at h; exact False.elim h

def contract (b : Bool → V) (d : Bool) (g : Ext V → Ext V) (i : V) : V :=
  (g (inl i)).elim id (fun _ => b d)

theorem Trace.old [Fintype V] (ht : Trace a b d g) (hc : OneCycle g) {i : V}
    (hi : i ≠ a d) : g (inl i) = inl (contract b d g i) := by
  unfold contract
  cases he : g (inl i) with
  | inl j => rfl
  | inr t =>
    cases t with
    | none =>
      have h := hc.inj (he.trans ht.near.symm)
      contradiction
    | some e =>
      rcases bool_cases d e with h|h
      · rw [h] at he
        exact False.elim (hi (inl.inj (hc.inj (he.trans ht.enter.symm))))
      · rw [h] at he
        have hh := hc.inj (he.trans ht.middle.symm)
        contradiction

theorem contract_cycle [Fintype V] (ht : Trace a b d g) (hc : OneCycle g) :
    OneCycle (contract b d g) := by
  intro P hs i hi j
  let Q : Ext V → Prop := Sum.elim P (fun _ => P (a d))
  have step : ∀ v, Q v → Q (g v) := by
    rintro (v|(_|e)) hv
    · by_cases h : v = a d
      · subst v
        rw [ht.enter]
        exact hv
      · rw [ht.old hc h]
        exact hs _ hv
    · rw [ht.middle]
      exact hv
    · rcases bool_cases d e with h|h
      · rw [h,ht.near]
        exact hv
      · rw [h,ht.leave]
        have h' := hs (a d) hv
        simpa [contract,ht.enter,Q] using h'
  exact hc Q step (inl i) hi (inl j)

theorem contract_tour [Fintype V] (fixed : ∀ d, G (a d) (b d)) (inj : Function.Injective a)
    (hg : Tour (graph G a b) g) (ht : Trace a b d g) :
    Tour G (contract b d g) ∧ ∀ e, contract b d g (a e) = b e ↔ e = d := by
  have old : ∀ i, i ≠ a d → G i (contract b d g i) ∧
      ∀ e, i = a e → contract b d g i ≠ b e := by
    intro i hi
    have h := hg.1 (inl i)
    rw [ht.old hg.2 hi] at h
    exact h
  refine ⟨⟨?_,contract_cycle ht hg.2⟩,?_⟩
  · intro i
    by_cases h : i = a d
    · subst i
      simpa [contract,ht.enter] using fixed d
    · exact (old i h).1
  · intro e
    constructor
    · intro he
      by_contra hn
      exact (old (a e) (fun h => hn (inj h))).2 e rfl he
    · rintro rfl
      simp [contract,ht.enter]

end DenseHC.Switch
