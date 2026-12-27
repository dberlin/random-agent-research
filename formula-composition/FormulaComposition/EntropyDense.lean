module

public import FormulaComposition.EntropyPolarity
public import FormulaComposition.EntropyOverlap
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

namespace FormulaComposition.Entropy
open Finset Real FormulaComposition.Count
open scoped Classical
noncomputable section

variable {Ω ι : Type} [Fintype ι] [Nonempty ι] {s : Finset Ω}
    {x y : Ω → Row ι} {c : Ω → Mask ι} {a b : Ω → Data ι} {u w : Ω → Part ι}

structure Band (s : Finset Ω) (x y : Ω → Row ι) (c : Ω → Mask ι)
    (a b : Ω → Data ι) (u w : Ω → Part ι) : Prop where
  left : ∀ t ∈ s, Ground (c t) (x t) (u t)
  right : ∀ t ∈ s, Ground (flip (c t)) (y t) (w t)
  gate : ∀ t ∈ s, Plot (x t) (y t) (c t) (a t) (b t)
  light : Uniform s fun t => Light (w t)
  sign : ∀ d, Uniform s fun t => Enough (x t) (u t) d
  first : Uniform s fun t => Spread (x t) (w t) (a t)
  second : Uniform s fun t => Spread (x t) (w t) (b t)

omit [Nonempty ι] in
theorem Band.symm (h : Band s x y c a b u w) : Band s x y c b a u w :=
  ⟨h.left,h.right,fun t ht => (h.gate t ht).symm,h.light,h.sign,h.second,h.first⟩

theorem Band.heavy (h : Band s x y c a b u w) (hl : Large ι) (hr : Rich s x y)
    (ha : Small s ι a) (hb : Small s ι b) : ∀ t ∈ s, ¬Light (w t) := by
  rcases h.light with ht | ht
  · exact (sparse_impossible hl hr ha hb h.right ht h.gate h.first h.second).elim
  exact ht

theorem Band.clean (h : Band s x y c a b u w) (hl : Large ι) (hr : Rich s x y)
    (hc : Small s ι c) (ha : Small s ι a) (hb : Small s ι b) :
    ∀ t ∈ s, ∀ d, Enough (x t) (u t) d := by
  intro t ht d
  rcases h.sign d with hh | hh
  · exact hh t ht
  have hi := heavy_cost (C := fun t => flip (c t)) hl h.right (h.heavy hl hr ha hb)
  have hk : Knows s c (fun t => flip (c t)) := fun _ _ _ _ he => congrArg flip he
  exact (hr.swap.single hc ((cost_mono hk y).trans hi) (default_cost hl h.left d hh)).elim

theorem Band.exclusive (h : Band s x y c a b u w) (hl : Large ι) (hr : Rich s x y)
    (hc : Small s ι c) (ha : Small s ι a) (hb : Small s ι b)
    (hu : ∀ t ∈ s, ¬Light (u t)) : ∀ t ∈ s, ¬Spread (x t) (w t) (a t) := by
  rcases h.first with hh | hh
  · have hx := cheap_spread hl hh
    rcases h.second with hh' | hh'
    · have hy : cheap s (join a b) y := by
        apply cheap_line hl (fun p => flip (union p.1 p.2))
        intro t ht
        exact Close.pass (C := c t) (D := union (a t) (b t)) (X := x t) (Y := y t)
          (h.gate t ht) (h.left t ht) (h.clean hl hr hc ha hb t ht false).not_span
      have hp := volume_nn s ι
      unfold cheap at hy
      exact (hr.copy ha hb hx (cheap_spread hl hh') (by linarith)).elim
    have hy := pass_cost hl h.right h.symm.gate hh'
    exact (hr.conflict hc ha (heavy_cost hl h.left hu) hx hy).elim
  exact hh

theorem Band.full (h : Band s x y c a b u w) (hl : Large ι) (hr : Rich s x y)
    (hc : Small s ι c) (ha : Small s ι a) (hb : Small s ι b)
    (hu : ∀ t ∈ s, ¬Light (u t)) : cheap s (join c a) y :=
  pass_cost hl h.right h.symm.gate (h.symm.exclusive hl hr hc hb ha hu)

omit [Nonempty ι] in
theorem flip_small {α : Type} {f : Ω → ι → ι → α} (hf : Small s ι f) :
    Small s ι (fun t => flip (f t)) :=
  (Knows.le (s := s) (f := f) (g := fun t => flip (f t)) (fun _ _ _ _ he => congrArg flip he)).trans hf

theorem pair_entropy (h : Band s x y c a b u w)
    (k : Band s y x (fun t => flip (c t)) (fun t => flip (a t)) (fun t => flip (b t)) w u)
    (hl : Large ι) (hr : Rich s x y) (hc : Small s ι c) (ha : Small s ι a) (hb : Small s ι b) :
    total s ≤ H s (join c a) + 2 * volume s ι / 10^30 := by
  have hu := k.heavy hl hr.swap (flip_small ha) (flip_small hb)
  have hy := h.full hl hr hc ha hb hu
  have hx := k.full hl hr.swap (flip_small hc) (flip_small ha) (flip_small hb) (h.heavy hl hr ha hb)
  exact full_floor hr.inj (hx.mono (by intro i _ j _; simp [join]; grind)) hy

end
end FormulaComposition.Entropy

#print axioms FormulaComposition.Entropy.pair_entropy
