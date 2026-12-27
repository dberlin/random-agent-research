module

public import FormulaComposition.CountDense
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

@[expose] public section

namespace FormulaComposition.Count

open Real Finset Filter
open scoped Classical
noncomputable section

variable {k u : ℕ} {R : Tables k (Bits u)} {K : ℝ} {G : Input k u → Bool}

/-- Keep the additional `C[0]` cap, needed when using signs for both
entries of the two-way conjunction. -/
private theorem pieces5 (t : Tree k u) (ht : 3 ≤ t.leaves) :
    ∃ d f a b c : Tree k u,
      (∀ x, ev t x = (ev d x || (ev f x && ev c x) || (ev a x && ev b x && ev c x))) ∧
      3*d.leaves ≤ 2*t.leaves ∧ 2*f.leaves ≤ t.leaves ∧ 2*a.leaves ≤ t.leaves ∧
      2*b.leaves ≤ t.leaves ∧ 2*c.leaves ≤ t.leaves ∧ 3*(a.leaves + b.leaves) ≤ 2*t.leaves ∧
      6*(a.leaves + c.leaves) ≤ 5*t.leaves ∧ 6*(b.leaves + c.leaves) ≤ 5*t.leaves ∧
      6*(f.leaves + c.leaves) ≤ 5*t.leaves := by
  obtain ⟨D,w,he,hl,hh⟩ := binary_tree_one_separator t (by omega)
  have hs : D.leavesCtx + w.leaves = t.leaves := by rw [← Context.leaves_plug, he]
  let d := D.plug (.const false)
  let v := D.plug (.const true)
  have hd : d.leaves = D.leavesCtx := Context.leaves_plug_const D false
  have hv : v.leaves = D.leavesCtx := Context.leaves_plug_const D true
  have hp : ∃ y c : Tree k u, (∀ x, ev t x = (ev d x || (ev y x && ev c x))) ∧
      y.leaves + c.leaves = t.leaves ∧ c.leaves ≤ y.leaves ∧ 3*y.leaves ≤ 2*t.leaves := by
    have hh' (x : Input k u) : ev t x = (ev d x || (ev v x && ev w x)) := by
      rw [← he]; exact Context.monotone_context_formula_decomp _ _ _
    rcases le_total w.leaves v.leaves with h | h
    · exact ⟨v,w,hh',by omega,h,by omega⟩
    · exact ⟨w,v,by intro x; rw [hh', Bool.and_comm],by omega,h,hh⟩
  obtain ⟨y,c,hy,h1,h2,h3⟩ := hp
  obtain ⟨C,b,hb,hl',hh'⟩ := binary_tree_one_separator y (by omega)
  have hs' : C.leavesCtx + b.leaves = y.leaves := by rw [← Context.leaves_plug, hb]
  refine ⟨d,C.plug (.const false),C.plug (.const true),b,c,?_,?_⟩
  · intro x
    rw [hy, ← hb]
    unfold ev
    rw [Context.monotone_context_formula_decomp _ C b]
    simp only [Bool.and_or_distrib_right, Bool.or_assoc]
  · simp only [Context.leaves_plug_const]; omega

private theorem cap2 {a n : ℕ} {v K : ℝ} (h : 2*a ≤ n) (hv : 0 < v) (hm : n*v ≤ K) :
    a*v ≤ K/2 := by
  have ht : 2*(a : ℝ) ≤ n := by exact_mod_cast h
  linarith [mul_le_mul_of_nonneg_right ht hv.le]

private theorem cap3 {a n : ℕ} {v K : ℝ} (h : 3*a ≤ 2*n) (hv : 0 < v) (hm : n*v ≤ K) :
    a*v ≤ 2*K/3 := by
  have ht : 3*(a : ℝ) ≤ 2*n := by exact_mod_cast h
  linarith [mul_le_mul_of_nonneg_right ht hv.le]

private theorem cap6 {a b n : ℕ} {v K : ℝ} (h : 6*(a+b) ≤ 5*n) (hv : 0 < v) (hm : n*v ≤ K) :
    (a+(b : ℝ))*v ≤ 5*K/6 := by
  have ht : 6*(a+(b : ℝ)) ≤ 5*n := by exact_mod_cast h
  linarith [mul_le_mul_of_nonneg_right ht hv.le]

private theorem cover_error (x y z b E : Bool) (h : (x || y || z) = true → b = true ∨ E = true) :
    boolInd (x || y || z) ≤ -(boolInd x * boolSign b + boolInd y * boolSign b + boolInd z * boolSign b) +
      4 * boolInd E := by
  cases x <;> cases y <;> cases z <;> cases b <;> cases E <;> norm_num [boolInd, boolSign] at *

theorem Dense.child (h : Dense K R) (hk : 0 ≤ K) (g : Bool) (t : Tree k u) (ht : 3 ≤ t.leaves)
    (hl : t.leaves * price k u ≤ K) (E : Input k u → Bool)
    (he : ∀ x, ev t x = true → xor g (xorValue R x) = true ∨ E x = true) :
    expUnif (fun x => boolInd (ev t x)) ≤ 242/1000 + 4 * expUnif (fun x => boolInd (E x)) := by
  obtain ⟨d,f,a,b,c,hv,hd,hf,ha,hb,hc,hab,hac,hbc,hfc⟩ := pieces5 t ht
  have hp := price_pos k u
  have hs := h.bounds hk g d f a b c (cap3 hd hp hl) (cap2 hf hp hl) (cap2 ha hp hl)
    (cap2 hb hp hl) (cap2 hc hp hl) (by simpa only [Nat.cast_add] using cap3 hab hp hl)
    (cap6 hac hp hl) (cap6 hbc hp hl) (cap6 hfc hp hl)
  have hh (x : Input k u) := cover_error (ev d x) (ev f x && ev c x) (ev a x && ev b x && ev c x)
    (xor g (xorValue R x)) (E x) (by rw [← hv]; exact he x)
  have hx := expUnif_mono hh
  rw [expUnif_add, expUnif_mul] at hx
  have hneg (f : Input k u → ℝ) : expUnif (fun x => -f x) = -expUnif f := by
    simpa using expUnif_mul (-1) f
  rw [hneg, expUnif_add, expUnif_add] at hx
  simp_rw [hv]
  dsimp only [score] at hs
  linarith

private theorem forced_eq (a b z t : Bool) (h : (a || (b && z)) = t) :
    2 * boolInd (a == b) = boolSign a * boolSign t + boolSign b * boolSign t := by
  cases a <;> cases b <;> cases z <;> cases t <;> norm_num [boolInd, boolSign] at *

theorem Dense.context (h : Dense K R) (c : Hole k u) (t : Tree k u)
    (hl : c.leavesCtx * price k u ≤ K/2) (he : ∀ x, ev (c.plug t) x = xorValue R x) :
    expUnif (fun x => boolInd (ctx c x false == ctx c x true)) ≤ 1/1000 := by
  have hx (x : Input k u) := forced_eq (ctx c x false) (ctx c x true) (ev t x) (xorValue R x)
    (by rw [← he]; unfold ev ctx; rw [Context.eval_plug]; exact (Context.monotone_context_decomp _ _ _).symm)
  have hb (b : Bool) : expUnif (fun x => boolSign (ctx c x b) * boolSign (xorValue R x)) ≤ 1/1000 := by
    have hh := h.first.single (c.plug (.const b)) (by rwa [Context.leaves_plug_const]) false
    have ht := (abs_le.mp (hh.trans numeric_bounds.1)).2
    simpa [score, signTree, Context.eval_plug, Formula.eval, ctx] using ht
  have hm : 2 * expUnif (fun x => boolInd (ctx c x false == ctx c x true)) =
      expUnif (fun x => boolSign (ctx c x false) * boolSign (xorValue R x)) +
      expUnif (fun x => boolSign (ctx c x true) * boolSign (xorValue R x)) := by
    rw [← expUnif_mul, ← expUnif_add]; exact congrArg expUnif (funext hx)
  linarith [hb false, hb true]

end
end FormulaComposition.Count

#print axioms FormulaComposition.Count.Dense.child
