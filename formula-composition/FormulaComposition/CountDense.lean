module

public import FormulaComposition.CountUniform
public import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

@[expose] public section

namespace FormulaComposition.Count

open Real Finset Filter
open scoped Classical
noncomputable section

variable {k u : ℕ} {R : Tables k (Bits u)} {K c z : ℝ} {G : Input k u → Bool}

private theorem numeric (n : ℕ) (x : ℝ) (hx : 0 ≤ x) :
    2.718 ^ n * (1 + x / 32) ^ 32 ≤ exp (n + x) := by
  have ha := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2.718) (by linarith [exp_one_gt_d9] : 2.718 ≤ exp 1) n
  have hb := pow_le_pow_left₀ (by positivity : 0 ≤ 1 + x / 32)
    (by linarith [add_one_le_exp (x/32)] : 1 + x / 32 ≤ exp (x / 32)) 32
  have hh := mul_le_mul ha hb (by positivity) (by positivity)
  rw [← exp_nat_mul, ← exp_nat_mul, ← exp_add] at hh
  convert hh using 2; push_cast; ring

theorem numeric_bounds : exp (-7) ≤ 1/1000 ∧ exp (-(15/4)) ≤ 24/1000 ∧
    exp (-(41/25)) ≤ 1/5 := by
  have a := numeric 7 0 le_rfl
  have b := numeric 3 (3/4) (by norm_num)
  have c := numeric 1 (16/25) (by norm_num)
  norm_num at a b c
  refine ⟨?_,?_,?_⟩ <;> rw [exp_neg, inv_le_iff_one_le_mul₀ (exp_pos _)] <;> norm_num <;> linarith

/-- Simultaneous correlation bounds at three cost levels, for products of
signs (including the empty product). -/
structure Dense (K : ℝ) (R : Tables k (Bits u)) : Prop where
  first : Clean (K/2) 7 R
  second : Clean (2*K/3) (15/4) R
  third : Clean (5*K/6) (41/25) R

def ev (f : Tree k u) (x : Input k u) := f.eval (flatten x)

def score (G : Input k u → Bool) (f : Input k u → ℝ) := expUnif (fun x => f x * boolSign (G x))

theorem Clean.pair (h : Clean c z R) (a b : Tree k u) (hl : (a.leaves + (b.leaves : ℝ)) * price k u ≤ c)
    (g : Bool) : |score (fun x => xor g (xorValue R x)) (fun x => signTree a x * signTree b x)| ≤ exp (-z) := by
  let f := fun x => signTree a x * signTree b x
  have hh : score (fun x => xor g (xorValue R x)) f = boolSign g * corr R f := by
    rw [score, corr, ← expUnif_mul]
    congr 1; funext x; rw [sign_xor, sign_xorValue]; ring
  rw [show (fun x => signTree a x * signTree b x) = f from rfl, hh, abs_mul, abs_boolSign, one_mul]
  exact h a b hl

theorem Clean.single (h : Clean c z R) (a : Tree k u) (hl : a.leaves * price k u ≤ c) (g : Bool) :
    |score (fun x => xor g (xorValue R x)) (signTree a)| ≤ exp (-z) := by
  have hh := h.pair a (.const false) (by simpa [Formula.leaves] using hl) g
  simpa only [show ∀ x, signTree (.const false : Tree k u) x = 1 from fun _ => rfl, mul_one] using hh

theorem Dense.bias (h : Dense K R) (hk : 0 ≤ K) (g : Bool) :
    |expUnif (fun x => boolSign (xor g (xorValue R x)))| ≤ 1/1000 := by
  have hh := h.first.single (.const false) (by simp [Formula.leaves]; linarith) g
  refine le_trans ?_ numeric_bounds.1
  simpa [score, signTree, Formula.eval, boolSign] using hh

theorem score_single (d : Tree k u) (G : Input k u → Bool) :
    2 * score G (fun x => boolInd (ev d x)) =
      expUnif (fun x => boolSign (G x)) - score G (signTree d) := by
  rw [eq_sub_iff_add_eq, score, score, ← expUnif_mul, ← expUnif_add]
  congr 1; funext x; unfold ev signTree
  cases d.eval (flatten x) <;> cases G x <;> norm_num [boolSign, boolInd]

theorem score_pair (a b : Tree k u) (G : Input k u → Bool) :
    4 * score G (fun x => boolInd (ev a x && ev b x)) =
      expUnif (fun x => boolSign (G x)) + score G (fun x => signTree a x * signTree b x) -
      (score G (signTree a) + score G (signTree b)) := by
  unfold score
  rw [eq_sub_iff_add_eq, ← expUnif_mul, ← expUnif_add, ← expUnif_add, ← expUnif_add]
  congr 1; funext x; unfold ev signTree
  dsimp only
  cases a.eval (flatten x) <;> cases b.eval (flatten x) <;> cases G x <;> norm_num [boolSign, boolInd]

theorem score_triple (a b c : Tree k u) (G : Input k u → Bool) :
    8 * score G (fun x => boolInd (ev a x && ev b x && ev c x)) =
      expUnif (fun x => boolSign (G x)) + score G (fun x => signTree a x * signTree b x) +
      score G (fun x => signTree a x * signTree c x) + score G (fun x => signTree b x * signTree c x) -
      (score G (signTree a) + score G (signTree b) + score G (signTree c) +
        score G (fun x => signTree a x * signTree b x * signTree c x)) := by
  unfold score
  rw [eq_sub_iff_add_eq, ← expUnif_mul]
  simp only [← expUnif_add]
  congr 1; funext x; unfold ev signTree
  cases he : a.eval (flatten x) <;> cases hf : b.eval (flatten x) <;> cases hg : c.eval (flatten x) <;>
    cases ht : G x <;> norm_num [boolSign, boolInd, he, hf, hg, ht]

theorem score_top (a b c : Tree k u) (G : Input k u → Bool) :
    score G (fun x => signTree a x * signTree b x * signTree c x) ≤ 1 := by
  apply mean_upper
  intro x
  exact (le_abs_self _).trans (by simp [abs_mul, signTree])

/-- The two-block term uses its sign pair coefficient `1/4`, rather than
paying the full two-formula correlation threshold for its indicator. -/
theorem Dense.bounds (h : Dense K R) (hk : 0 ≤ K) (g : Bool) (d f a b c : Tree k u)
    (hd : d.leaves * price k u ≤ 2*K/3)
    (hf : f.leaves * price k u ≤ K/2)
    (ha : a.leaves * price k u ≤ K/2) (hb : b.leaves * price k u ≤ K/2)
    (hc : c.leaves * price k u ≤ K/2)
    (hab : (a.leaves + (b.leaves : ℝ)) * price k u ≤ 2*K/3)
    (hac : (a.leaves + (c.leaves : ℝ)) * price k u ≤ 5*K/6)
    (hbc : (b.leaves + (c.leaves : ℝ)) * price k u ≤ 5*K/6)
    (hfc : (f.leaves + (c.leaves : ℝ)) * price k u ≤ 5*K/6) :
    let G := fun x => xor g (xorValue R x);
    -(score G (fun x => boolInd (ev d x)) + score G (fun x => boolInd (ev f x && ev c x)) +
      score G (fun x => boolInd (ev a x && ev b x && ev c x))) ≤ 242/1000 := by
  intro G
  obtain ⟨ht,hu,hv⟩ := numeric_bounds
  have hd' := (abs_le.mp ((h.second.single d hd g).trans hu)).2
  have hf' := (abs_le.mp ((h.first.single f hf g).trans ht)).2
  have ha' := (abs_le.mp ((h.first.single a ha g).trans ht)).2
  have hb' := (abs_le.mp ((h.first.single b hb g).trans ht)).2
  have hc' := (abs_le.mp ((h.first.single c hc g).trans ht)).2
  have hab' := (abs_le.mp ((h.second.pair a b hab g).trans hu)).1
  have hac' := (abs_le.mp ((h.third.pair a c hac g).trans hv)).1
  have hbc' := (abs_le.mp ((h.third.pair b c hbc g).trans hv)).1
  have hfc' := (abs_le.mp ((h.third.pair f c hfc g).trans hv)).1
  linarith only [hd',hf',ha',hb',hc',hab',hac',hbc',hfc',(abs_le.mp (h.bias hk g)).1,
    score_single d G, score_pair f c G, score_triple a b c G, score_top a b c G]

end
end FormulaComposition.Count

#print axioms FormulaComposition.Count.Dense.bounds
