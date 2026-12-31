module

public import WorstCharges

@[expose] public section
noncomputable section
namespace PartialComposition.Secret.Linear.Worst
open Finset
open scoped Classical
variable {N : ℕ} {X : Board N} {l : List ℕ}

/-- Allowed differences of a signal, a slot bit and a within-half digit. -/
abbrev Moves := Bool → Bool → ℕ → Prop

def hides (P : Moves) (b c : Bool) := ∃ a, P b c a

structure Profile (l : List ℕ) (enabled : Bool) (C w : ℝ) (P : Moves) : Prop where
  nonneg : 0 ≤ w
  fixed : P false false 0
  light : w < C/10 → ∀ b c, hides P b c
  cheap : w < C → hides P true false
  pair : enabled = true → 2 ≤ l.length → w < 26/25*C → hides P true false ∨ hides P true true

/-- The same child-slot difference e is used throughout the group. -/
def parent (X : Board N) (l : List ℕ) (P : Group N → Moves) : Moves := fun b c a =>
  ∃ z e, raw X z = encode N (diff N l b c a) ∧ ∀ j, hides (P j) (z j) e

variable {P : Group N → Moves} {w : Group N → ℝ} {t : ℕ} {enabled : Bool} {C : ℝ}

lemma parent_fixed (pr : ∀ j, Profile (t::l) enabled C (w j) (P j)) :
    parent X l P false false 0 := by
  refine ⟨fun _ => false,false,?_,fun j => ⟨0,(pr j).fixed⟩⟩
  funext i
  rw [raw_zero,diff_zero,encode_bit _ (by positivity)]
  simp

lemma use_filter (pr : ∀ j, Profile (t::l) enabled C (w j) (P j)) {b c : Bool} {J : Finset (Group N)}
    (free : ∀ j ∉ J, hides (P j) true false)
    (e : ∃ a z, raw X z = encode N (diff N l b c a) ∧ ∀ j ∈ J, z j = false) :
    hides (parent X l P) b c := by
  obtain ⟨a,z,eq,h⟩ := e
  refine ⟨a,z,false,eq,fun j => ?_⟩
  by_cases p : z j = false
  · rw [p]; exact ⟨0,(pr j).fixed⟩
  have m := free j (fun hj => p (h j hj))
  cases z j
  · exact ⟨0,(pr j).fixed⟩
  exact m

lemma use_pins (pr : ∀ j, Profile (t::l) enabled C (w j) (P j)) {b c : Bool}
    (e : ∃ a z, raw X z = encode N (diff N l b c a) ∧ ∀ j ∈ heavy C w, z j = false) :
    hides (parent X l P) b c :=
  use_filter pr (fun j hj => (pr j).cheap
    (lt_of_not_ge fun le => hj (mem_filter.mpr ⟨mem_univ _,le⟩))) e

lemma parent_light (h : Separated X) (r : Room N l) (hc : 0 < C)
    (pr : ∀ j, Profile (t::l) enabled C (w j) (P j))
    (low : ∑ j, w j < factor X enabled l*C/10) (b c : Bool) :
    hides (parent X l P) b c := by
  have a := (factor_limits h r enabled).2.2
  have count : 100*(heavy C w).card < 38*groups N :=
    finite_count (fun j => (pr j).nonneg) hc (by push_cast; linarith [mul_lt_mul_of_pos_right a hc])
  apply use_pins pr
  refine ⟨0,pinned h (by omega) _ ?_⟩
  intro i sub
  have := card_le_card sub
  have := h.lower i
  omega

lemma parent_pair (h : Separated X) (r : Room N l) (hc : 0 < C)
    (pr : ∀ j, Profile (t::l) enabled C (w j) (P j)) (wide : 2 ≤ l.length)
    (low : ∑ j, w j < 26/25 * (factor X enabled l*C)) :
    hides (parent X l P) true false ∨ hides (parent X l P) true true := by
  have a := (factor_limits h r enabled).2.1
  have small : 100*(heavy C w).card < 42*groups N :=
    finite_count (fun j => (pr j).nonneg) hc (by push_cast; linarith [mul_lt_mul_of_pos_right a hc])
  by_cases sub : line X {targetIndex r} ⊆ heavy C w
  · right
    apply use_pins pr
    refine ⟨0,pinned h small _ ?_⟩
    intro i hi
    rw [only_one h _ small hi sub,diff_tied r wide]
  exact Or.inl (use_pins pr (escape h r small sub))

end PartialComposition.Secret.Linear.Worst
