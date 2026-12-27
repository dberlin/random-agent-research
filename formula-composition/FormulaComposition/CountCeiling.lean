module

public import FormulaComposition.CountCover
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

namespace FormulaComposition.Count

open Finset Real Filter
open scoped Classical
noncomputable section

variable {k u : ℕ} {R : Tables k (Bits u)} {K ε d : ℝ}

private def orient (g : Bool) (a : Tree k u) := if g then a.neg else a

private theorem orient_size (g : Bool) (a : Tree k u) : (orient g a).leaves = a.leaves := by
  cases g <;> simp [orient, Formula.leaves_neg]

private theorem decide_gate (c : Hole k u) (g : Bool) (a b : Tree k u)
    (h : ∀ x, ev (c.plug (.gate g a b)) x = xorValue R x) (x : Input k u) :
    xor g (xorValue R x) = (ev (orient g a) x || ev (orient g b) x) ∨
      (ctx c x false == ctx c x true) = true := by
  by_cases he : ctx c x false = ctx c x true
  · right; simp [he]
  left
  have hid (z : Bool) : ctx c x z = z := by
    have hm : ctx c x true = (ctx c x false || (ctx c x true && true)) :=
      Context.monotone_context_decomp (flatten x) c true
    cases h1 : ctx c x false <;> cases h2 : ctx c x true <;> cases z <;>
      simp [h1,h2] at he hm ⊢
  rw [← h]
  unfold ev
  rw [Context.eval_plug, show c.evalCtx (flatten x) ((Formula.gate g a b).eval (flatten x)) =
    (Formula.gate g a b).eval (flatten x) from hid _]
  cases g <;> simp [orient, Formula.eval_neg, Formula.gate, Formula.eval, Bool.not_and]

private theorem pointwise (y a b e : Bool) (h : y = (a || b) ∨ e = true) :
    1 ≤ boolSign y + 2 * (boolInd a + boolInd b + boolInd e) := by
  cases y <;> cases a <;> cases b <;> cases e <;> norm_num [boolSign, boolInd] at *

private theorem cover_split (h : Dense K R) (hk : 0 ≤ K) (c : Hole k u) (g : Bool)
    (a b : Tree k u) (he : ∀ x, ev (c.plug (.gate g a b)) x = xorValue R x)
    (hc : c.leavesCtx * price k u ≤ K/2)
    (ha : a.leaves * price k u ≤ K) (hb : b.leaves * price k u ≤ K)
    (ha' : 3 ≤ a.leaves) (hb' : 3 ≤ b.leaves) : False := by
  let Y (x : Input k u) := xor g (xorValue R x)
  let A := orient g a
  let B := orient g b
  let E (x : Input k u) := ctx c x false == ctx c x true
  have hh (x) : Y x = (ev A x || ev B x) ∨ E x = true := decide_gate c g a b he x
  have h1 := h.child hk g A (by simpa only [A, orient_size] using ha')
    (by simpa only [A,orient_size] using ha) E (by
      intro x hx; rcases hh x with hx' | hx'
      · left; change Y x = true; rw [hx', hx, Bool.true_or]
      · exact .inr hx')
  have h2 := h.child hk g B (by simpa only [B, orient_size] using hb')
    (by simpa only [B,orient_size] using hb) E (by
      intro x hx; rcases hh x with hx' | hx'
      · left; change Y x = true; rw [hx', hx, Bool.or_true]
      · exact .inr hx')
  have h3 : expUnif (fun x => boolInd (E x)) ≤ 1/1000 := h.context c _ hc he
  have point (x : Input k u) : 1 ≤ boolSign (Y x) + 2 * (boolInd (ev A x) + boolInd (ev B x) + boolInd (E x)) := by
    exact pointwise _ _ _ _ (hh x)
  have h4 := mean_lower _ point
  rw [expUnif_add, expUnif_mul, expUnif_add, expUnif_add] at h4
  have h5 : expUnif (fun x => boolSign (Y x)) ≤ 1/1000 := (abs_le.mp (h.bias hk g)).2
  linarith

private theorem side (s : Safe ε R) (hu : 2 ≤ u) (hk : 36 ≤ k) (he' : ε < 1)
    (c : Hole k u) (g : Bool) (a b : Tree k u)
    (h : Near R (noise (1/40) u) univ (bind force (ctx c) (bind (test g) (sub a) (sub b))))
    (hl : c.leavesCtx + a.leaves + b.leaves ≤ cap k u)
    (ha : a.leaves * price k u < 2*k - 3 - ε/2) :
    (k : ℝ) - ε/8 ≤ c.leavesCtx * price k u + b.leaves * price k u := by
  obtain ⟨w, hw, he⟩ := child_cut c g a b
  rw [bind_gate, bind_ctx, ← he, ← bind_ctx] at h
  by_contra! hsmall
  obtain ⟨i, hi⟩ := s.good.missing (by omega) (can_ctx w) (by rw [hw, Nat.cast_add, add_mul]; exact hsmall)
  have hn : Near R (grow u (noise (1/40) u)) (univ.erase i) (sub a) := h.pass (mem_univ i)
    (fun _ hj => ⟨mem_univ _, (mem_erase.mp hj).1⟩) s.sc.first hi force (fun _ => rfl)
  have hh := s.one _ (by simp) _ hn
  have hk' : (36 : ℝ) ≤ k := by exact_mod_cast hk
  exact (not_lt.mpr (ha.le.trans (size_price_ge (by omega) hu (by linarith))))
    (mul_lt_mul_of_pos_right hh (price_pos k u))

/-- Only one restriction level is needed at moderate arities. Even before
using the second cut the residual context is below the first sign cap. -/
theorem ceiling (hk : 36 ≤ k) (hu : 2 ≤ u) (he : 0 < ε) (he' : ε < 1)
    (hd : 0 < d) (hd' : d < 1/5) (hp : price k u < 1) (s : Safe ε R)
    (h : Dense ((1+d)*k + ε) R) (t : Tree k u) (hl : t.leaves ≤ cap k u)
    (ht : t.leaves * price k u < (2+d)*k + ε/4) (hf : ∀ x, ev t x = xorValue R x) : False := by
  have hk' : (36 : ℝ) ≤ k := by exact_mod_cast hk
  have hv := price_pos k u
  have hdk := mul_lt_mul_of_pos_right hd' (by linarith : 0 < (k : ℝ))
  have hdk' := mul_pos hd (by linarith : 0 < (k : ℝ))
  have hh : Near R (noise (1/40) u) univ (sub t) := by
    refine ⟨id, xorValue R, fun i _ => ?_, ?_⟩
    · simpa only [Bool.false_xor] using live_xor R false i
    · change prob (fun x => ev t x ≠ xorValue R x) ≤ _
      simp [hf, prob, expUnif]; unfold noise; positivity
  have lo := s.good.structure_bound s.sc hv (by linarith) t hl hh.all
  obtain ⟨c,g,a,b,rfl,hmin,ha,hb⟩ := split_tree t (2*k-3-ε/2) _ hv (by linarith) (by linarith)
  rw [Context.leaves_plug, Formula.leaves_gate, ← Nat.add_assoc] at hl ht
  push_cast at ht
  simp only [add_mul] at ht hmin
  rw [← bind_ctx, ← bind_gate] at hh
  have hswap := hh
  rw [bind_gate, gate_swap, ← bind_gate] at hswap
  have ha' := side s hu hk he' c g a b hh hl ha
  have hb' := side s hu hk he' c g b a hswap (by omega) hb
  refine cover_split h (by linarith) c g a b hf (by linarith) (by linarith) (by linarith) ?_ ?_
  · by_contra! hn
    have hu' : (a.leaves : ℝ) < 3 := by exact_mod_cast hn
    linarith [mul_lt_mul_of_pos_right hu' hv]
  · by_contra! hn
    have hu' : (b.leaves : ℝ) < 3 := by exact_mod_cast hn
    linarith [mul_lt_mul_of_pos_right hu' hv]

end
end FormulaComposition.Count

#print axioms FormulaComposition.Count.ceiling
