module

public import FormulaComposition.OuterResidual
public import FormulaComposition.SmoothAgreement
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

@[expose] public section

namespace FormulaComposition.Smooth.RandomOuter

open Real Finset
open scoped Classical

variable {X Y Ω : Type} [Fintype X] [Fintype Y]
  [Fintype Ω] [Nonempty Ω] {k u D : ℕ} {γ K : ℝ}

theorem prob_product (P : X × Y → Prop) :
    prob P = expUnif (fun x => prob (fun y => P (x, y))) := by
  unfold prob expUnif
  simp only [Fintype.sum_prod_type, Fintype.card_prod, Nat.cast_mul, ← sum_div]
  rw [div_div, mul_comm (Fintype.card Y : ℝ)]

private theorem prob_flip (P : X × Y → Prop) :
    prob P = expUnif (fun y => prob (fun x => P (x, y))) := by
  rw [prob_product]
  unfold prob
  rw [expUnif_swap]

private theorem rare_outer {R : Tables k (Bits u)}
    (hhi : (D : ℝ) ≤ 2 * (ratio * k)) (hk : 10000 ≤ k) :
    prob (fun h => Near R ∧ ¬ Small D R h) ≤ exceptional k := by
  by_cases hr : Near R
  · exact le_trans (prob_mono (fun _ hh => hh.2)) (small_tail hr hhi hk)
  · simp only [prob, hr, false_and, ite_false, expUnif_const]
    exact (exp_pos _).le

def Hard (h : Bits k → Bool) (γ L : ℝ) (R : Tables k (Bits u)) : Prop :=
  ∀ f : RawFormula (Coord k u), (f.leaves : ℝ) ≤ L →
    (expUnif fun x => boolInd (f.eval (flatten x) == h (output R x))) ≤ 1 / 2 + γ

private theorem agreement {h : Bits k → Bool} {R : Tables k (Bits u)}
    (hd : (D : ℝ) ≤ 2 * (ratio * k)) (hs : Small D R h) (hk : exp (-(k : ℝ) / 2000) ≤ γ)
    (f : (Fin k → Bits u) → Bool)
    (hc : |overlap (fun x => boolSign (f x)) (residual D R h)| ≤ γ / 2) :
    (expUnif fun x => boolInd (f x == h (output R x))) ≤ 1 / 2 + γ := by
  have he (x) : boolInd (f x == h (output R x)) ≤
      (1 / 2 + γ / 2) + boolSign (f x) * residual D R h x := by
    have hh := (low_uniform hd hs x).trans hk
    unfold residual
    cases f x <;> cases h (output R x) <;> norm_num [boolInd, boolSign] <;>
      linarith [(abs_le.mp hh).1, (abs_le.mp hh).2]
  refine (expUnif_mono he).trans ?_
  rw [expUnif_add, expUnif_const]
  unfold overlap at hc
  linarith [(abs_le.mp hc).2]

private theorem fixed_outer (hw : ApproxAt (γ / 4) K) (hK : 1 ≤ K) (hγ : 0 < γ)
    {sample : Ω → Bits u → Bool} (hr : RowBound sample (tilt 6))
    (hd : 1 ≤ D) (hk : 1 ≤ k) (hu : 1 ≤ u) (hdK : K ≤ D / 4096) (hdγ : 8 / γ ≤ D)
    (hn : 2 * 6 + 6 ≤ tilt 6 ^ 2 * (2 : ℝ) ^ u)
    (hlo : ratio * k ≤ D) (hhi : (D : ℝ) ≤ 2 * (ratio * k))
    (hkg : exp (-(k : ℝ) / 2000) ≤ γ) (h : Bits k → Bool) :
    prob (fun w : Fin k → Ω => Near (draw sample w) ∧ Small D (draw sample w) h ∧
      ¬ Hard h γ (leafBudget (tilt 6 ^ 2 / (6 * 4096 ^ 2 * K ^ 2) * ratio ^ 2) k u) (draw sample w)) ≤
        exp (-(tilt 6 ^ 2 * D) * 2 ^ u / 64) := by
  let G (w : Fin k → Ω) := if Near (draw sample w) ∧ Small D (draw sample w) h then
    residual D (draw sample w) h else fun _ => 0
  have hg (w) : Spectral D 6 (draw sample w) (G w) := by
    unfold G; split
    · next hh => exact residual_spectral hh.1 hlo h
    · exact spectral_zero _ _ _
  have hnrm (w) : expUnif (fun x => |G w x|) ≤ 1 := by
    apply expUnif_le_const
    intro x
    unfold G; split
    · next hh =>
      rw [residual, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      have he := (abs_sub _ _).trans (add_le_add (abs_boolSign (h (output (draw sample w) x))).le
        (low_uniform hhi hh.2 x))
      linarith [exp_le_one_iff.mpr (show -(k : ℝ) / 2000 ≤ 0 by linarith [Nat.cast_nonneg (α := ℝ) k])]
    · norm_num
  have hb : 8 * tilt 6 = exp (-(2 * 6 + 6) - 1) := by unfold tilt; ring
  refine le_trans (prob_mono ?_) (spectral_composition hw hK hγ hr (tilt_pos _) (by norm_num) hb
    hd hk hu hdK hdγ hn G hg hnrm (fun w => spectral_raw (hg w)))
  rintro w ⟨hnr, hs, hbad⟩
  by_contra hgood
  apply hbad
  intro f hf
  apply agreement hhi hs hkg (fun x => f.eval (flatten x))
  rw [← show G w = residual D (draw sample w) h from ite_eq_left (And.intro hnr hs)]
  have hc : 0 ≤ tilt 6 ^ 2 / (6 * 4096 ^ 2 * K ^ 2) := by positivity
  exact le_of_not_gt fun he => hgood ⟨f, hf.trans (budget_mono hc ratio_pos.le hlo), he⟩

theorem joint_bound (hw : ApproxAt (γ / 4) K) (hK : 1 ≤ K) (hγ : 0 < γ)
    {sample : Ω → Bits u → Bool} (hr : RowBound sample (tilt 6))
    (hd : 1 ≤ D) (hk : 10000 ≤ k) (hu : 1 ≤ u) (hdK : K ≤ D / 4096) (hdγ : 8 / γ ≤ D)
    (hn : 2 * 6 + 6 ≤ tilt 6 ^ 2 * (2 : ℝ) ^ u)
    (hlo : ratio * k ≤ D) (hhi : (D : ℝ) ≤ 2 * (ratio * k)) (hkg : exp (-(k : ℝ) / 2000) ≤ γ) :
    prob (fun p : (Bits k → Bool) × (Fin k → Ω) =>
      ¬ Hard p.1 γ (leafBudget (tilt 6 ^ 2 / (6 * 4096 ^ 2 * K ^ 2) * ratio ^ 2) k u) (draw sample p.2)) ≤
      exceptional k + (prob (fun w : Fin k → Ω => ¬ Near (draw sample w)) +
        exp (-(tilt 6 ^ 2 * D) * 2 ^ u / 64)) := by
  let A (p : (Bits k → Bool) × (Fin k → Ω)) := Near (draw sample p.2) ∧ ¬ Small D (draw sample p.2) p.1
  let B (p : (Bits k → Bool) × (Fin k → Ω)) := ¬ Near (draw sample p.2)
  let L := leafBudget (tilt 6 ^ 2 / (6 * 4096 ^ 2 * K ^ 2) * ratio ^ 2) k u
  let E (p : (Bits k → Bool) × (Fin k → Ω)) := Near (draw sample p.2) ∧ Small D (draw sample p.2) p.1 ∧
    ¬ Hard p.1 γ L (draw sample p.2)
  have hA : prob A ≤ exceptional k := by
    rw [prob_flip]
    exact expUnif_le_const (fun w => rare_outer (R := draw sample w) hhi hk)
  have hB : prob B = prob (fun w : Fin k → Ω => ¬ Near (draw sample w)) := by
    rw [prob_product]
    exact expUnif_const (X := Bits k → Bool) (prob (fun w : Fin k → Ω => ¬ Near (draw sample w)))
  have hE : prob E ≤ exp (-(tilt 6 ^ 2 * D) * 2 ^ u / 64) := by
    rw [prob_product]
    exact expUnif_le_const (fun h => fixed_outer hw hK hγ hr hd (by omega) hu hdK hdγ hn hlo hhi hkg h)
  refine (prob_split (P := A) (Q := fun p => B p ∨ E p) ?_).trans (add_le_add hA ?_)
  · intro p he
    by_cases hn' : Near (draw sample p.2)
    · by_cases hs : Small D (draw sample p.2) p.1
      · exact .inr (.inr ⟨hn', hs, he⟩)
      · exact .inl ⟨hn', hs⟩
    · exact .inr (.inl hn')
  · exact (prob_split (P := B) (Q := E) fun _ h => h).trans (add_le_add hB.le hE)

end FormulaComposition.Smooth.RandomOuter
