module

public import FormulaComposition.EntropyTriple
public import FormulaComposition.EntropyBucket
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

namespace FormulaComposition.Entropy
open Finset Real Filter FormulaComposition.Count
open scoped Classical
noncomputable section

variable {Ω ι : Type} [Fintype ι] [Nonempty ι]

abbrev Shade := Bool × (Bool → Bool) × Bool × Bool

def shade (x : Row ι) (a b : Data ι) (u w : Part ι) : Shade :=
  (decide (Light w),fun d => decide (Enough x u d),decide (Spread x w a),decide (Spread x w b))

variable {s : Finset Ω} {x y : Ω → Row ι} {c : Ω → Mask ι} {a b : Ω → Data ι} {u w : Ω → Part ι}

private theorem uniform_of {P : Ω → Prop} {b : Bool}
    (h : ∀ t ∈ s, decide (P t) = b) : Uniform s P := by
  cases b
  · exact .inr fun t ht => of_decide_eq_false (h t ht)
  exact .inl fun t ht => of_decide_eq_true (h t ht)

omit [Nonempty ι] in
theorem same_shade (hu : ∀ t ∈ s, Ground (c t) (x t) (u t))
    (hw : ∀ t ∈ s, Ground (flip (c t)) (y t) (w t))
    (hp : ∀ t ∈ s, Plot (x t) (y t) (c t) (a t) (b t))
    (d : Shade) (hd : ∀ t ∈ s, shade (x t) (a t) (b t) (u t) (w t) = d) :
    Band s x y c a b u w := by
  refine ⟨hu,hw,hp,uniform_of (b := d.1) ?_,fun e => uniform_of (b := d.2.1 e) ?_,
    uniform_of (b := d.2.2.1) ?_,uniform_of (b := d.2.2.2) ?_⟩
  · exact fun t ht => congrArg Prod.fst (hd t ht)
  · exact fun t ht => congrArg (fun z : Shade => z.2.1 e) (hd t ht)
  · exact fun t ht => congrArg (fun z : Shade => z.2.2.1) (hd t ht)
  · exact fun t ht => congrArg (fun z : Shade => z.2.2.2) (hd t ht)

/-- There are only 1024 subcases. The two orientations of a one-sided
recovery are deliberately not merged. -/
theorem color_branch (hs : s.Nonempty) (hp : ∀ t ∈ s, Plot (x t) (y t) (c t) (a t) (b t)) :
    ∃ (q : Finset Ω) (u w : Ω → Part ι), q.Nonempty ∧ q ⊆ s ∧ log s.card - log 1024 ≤ log q.card ∧
    Band q x y c a b u w ∧
    Band q y x (fun t => flip (c t)) (fun t => flip (a t)) (fun t => flip (b t)) w u := by
  choose! u hu using fun t ht => Close.ground (C := c t) (D := union (a t) (b t)) (X := x t)
    (Y := y t) (hp t ht)
  choose! w hw using fun t ht => Close.ground (C := flip (c t)) (D := flip (union (a t) (b t)))
    (X := y t) (Y := x t) (hp t ht).swap
  let F (t : Ω) := (shade (x t) (a t) (b t) (u t) (w t),
    shade (y t) (flip (a t)) (flip (b t)) (w t) (u t))
  obtain ⟨d,hd,hh⟩ := bucket hs F
  have hq : fiber s F d ⊆ s := fun _ h => (mem_fiber.mp h).1
  refine ⟨fiber s F d,u,w,hd,hq,?_,same_shade (fun t ht => hu t (hq ht)) (fun t ht => hw t (hq ht))
    (fun t ht => hp t (hq ht)) d.1 ?_,same_shade (fun t ht => hw t (hq ht)) (fun t ht => hu t (hq ht))
    (fun t ht => (hp t (hq ht)).swap) d.2 ?_⟩
  · norm_num [Shade] at hh ⊢; exact hh
  · exact fun _ ht => congrArg Prod.fst (mem_fiber.mp ht).2
  exact fun _ ht => congrArg Prod.snd (mem_fiber.mp ht).2

/-- Density loss in the actual entropy hypothesis of the pigeonholed
statement. For `c₀=0` or `10⁻¹²`, fixed polynomial losses are absorbed
by the same strict slack. -/
theorem rich_of_count {u : ℕ} {X Y : Ω → Row (Bits u)} (hs : s.Nonempty)
    (hxy : Knows s (join X Y) id) (h : (2-1/10^11) * info u ≤ log s.card) : Rich s X Y := by
  refine ⟨hs,hxy,?_⟩
  have h1 := mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α := ℝ) s.card)
  rw [mul_left_comm,bits_volume] at h1
  unfold total
  linarith [mul_le_mul_of_nonneg_right log_two_lt_d9.le (volume_nn s (Bits u)),volume_nn s (Bits u)]

/-- Formula-counting version: the entropy caps are stable under every
subbucket of the original collection, so no averaging of signed excesses
is necessary. -/
theorem branch_count {u : ℕ} {X Y : Ω → Row (Bits u)} {C : Ω → Mask (Bits u)} {A B : Ω → Data (Bits u)}
    (hl : Large (Bits u)) (hs : s.Nonempty) (hxy : Knows s (join X Y) id)
    (h : (2-1/10^11) * info u + log 1024 ≤ log s.card)
    (hp : ∀ t ∈ s, Plot (X t) (Y t) (C t) (A t) (B t))
    (hc : ∀ q ⊆ s, Small q (Bits u) C) (ha : ∀ q ⊆ s, Small q (Bits u) A)
    (hb : ∀ q ⊆ s, Small q (Bits u) B) : False := by
  obtain ⟨q,U,W,hq,hqs,hm,h1,h2⟩ := color_branch hs hp
  exact balanced_triple h1 h2 hl (rich_of_count hq (hxy.mono hqs) (by linarith))
    (hc q hqs) (ha q hqs) (hb q hqs)

end
end FormulaComposition.Entropy

#print axioms FormulaComposition.Entropy.branch_count
