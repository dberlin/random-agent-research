module

public import FormulaComposition.SpectralTail
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

@[expose] public section

namespace FormulaComposition.Smooth

open Real Finset

variable {k u D : ℕ} {a B η K : ℝ} {Ω : Type} [Fintype Ω] [Nonempty Ω]

noncomputable def budget (c : ℝ) (D k u : ℕ) := c * (D : ℝ) ^ 2 * max 1 (blockScale k u)

private theorem size_le (ha : 0 < a) (ha' : a ≤ 1) (hK : 1 ≤ K) (hd : 1 ≤ D) :
    budget (a ^ 2 / (6 * 4096 ^ 2 * K ^ 2)) D k u ≤
      compositionSize K D (compositionScale k u (a ^ 2 * D) D) := by
  have hd0 : (0 : ℝ) < D := by exact_mod_cast hd
  have hK0 : 0 < K := by linarith
  unfold budget compositionSize compositionScale
  rw [show a ^ 2 * D * blockScale k u / D = a ^ 2 * blockScale k u by field_simp,
    show a ^ 2 / (6 * 4096 ^ 2 * K ^ 2) * D ^ 2 = (D : ℝ) ^ 2 / (6 * 4096 ^ 2 * K ^ 2) * a ^ 2 by ring,
    mul_assoc, mul_max_of_nonneg _ _ (sq_nonneg a)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact max_le_max (by nlinarith) le_rfl

private theorem small_error (hη : 0 < η) (hd : 8 / η ≤ D) :
    η / 4 + exp ((D : ℝ) / 4096) * exp (-(D : ℝ)) ≤ η / 2 := by
  rw [← exp_add]
  have h : exp ((D : ℝ) / 4096 + -D) ≤ η / 4 := by
    refine le_trans (exp_le_exp.mpr (show (D : ℝ) / 4096 + -D ≤ -(D / 2 : ℝ) by
      linarith [Nat.cast_nonneg (α := ℝ) D])) ?_
    rw [exp_neg, inv_eq_one_div, div_le_iff₀ (exp_pos _)]
    linarith [(div_le_iff₀ hη).mp hd,
      mul_le_mul_of_nonneg_left (add_one_le_exp (D / 2 : ℝ)) hη.le]
  linarith

theorem spectral_composition (hw : ApproxAt (η / 4) K) (hK : 1 ≤ K) (hη : 0 < η)
    {sample : Ω → Bits u → Bool} (hr : RowBound sample a) (ha : 0 < a)
    (hB : 0 ≤ B) (hb : 8 * a = exp (-(2 * B + 6) - 1))
    (hd : 1 ≤ D) (hk : 1 ≤ k) (hu : 1 ≤ u) (hdK : K ≤ D / 4096) (hdη : 8 / η ≤ D)
    (hn : 2 * B + 6 ≤ a ^ 2 * (2 : ℝ) ^ u)
    (G : (Fin k → Ω) → (Fin k → Bits u) → ℝ) (hg : ∀ w, Spectral D B (draw sample w) (G w))
    (hnorm : ∀ w, expUnif (fun x => |G w x|) ≤ 1)
    (hraw : ∀ w (T : Finset (Coord k u)), T.card < D →
      overlap (fun x => ∏ i ∈ T, boolSign (flatten x i)) (G w) = 0) :
    prob (fun w => ∃ f : RawFormula (Coord k u),
      (f.leaves : ℝ) ≤ budget (a ^ 2 / (6 * 4096 ^ 2 * K ^ 2)) D k u ∧
      η / 2 < |overlap (fun x => boolSign (f.eval (flatten x))) (G w)|) ≤
      exp (-(a ^ 2 * D) * 2 ^ u / 64) := by
  have hc : (Fintype.card (Bits u) : ℝ) = 2 ^ u := by simp [Bits]
  have ha' : a ≤ 1 := by
    have hh : exp (-(2 * B + 6) - 1) ≤ 1 := exp_le_one_iff.mpr (by linarith)
    linarith
  have ht (χ : (Fin k → Bits u) → ℝ) (hχ : ∀ x, |χ x| = 1) :
      prob (fun w => exp (-(D : ℝ)) < |overlap χ (G w)|) ≤
        1 * exp (-(a ^ 2 * D) * 2 ^ u / 32) := by
    refine (spectral_tail hr ha hB hb hd (by rwa [hc]) G hg χ hχ).trans ?_
    rw [hc, one_mul, exp_le_exp]; linarith [show 0 ≤ a ^ 2 * D * (2 : ℝ) ^ u by positivity]
  have h := weighted_composition hw (by positivity) hK hk hu (by positivity : 0 ≤ a ^ 2 * D)
    hdK zero_le_one (exp_pos _).le (small_error hη hdη) boolSign (.inl rfl) G hnorm ht
  rw [← one_mul (exp (-(a ^ 2 * D) * 2 ^ u / 64))]
  refine le_trans (prob_mono ?_) (h ?_)
  · rintro w ⟨f, hf, hh⟩
    exact ⟨f, hf.trans (size_le ha ha' hK hd), hh⟩
  · have hf : prob (fun _ : Fin k → Ω => False) = 0 := by simp [prob, expUnif]
    refine le_trans (prob_mono (Q := fun _ : Fin k → Ω => False) ?_) (by rw [hf]; positivity)
    rintro w ⟨T, hT, he⟩
    have hlt : T.card < D := by exact_mod_cast (show (T.card : ℝ) < D by linarith)
    rw [hraw w T hlt, abs_zero] at he
    exact (exp_pos _).not_gt he

end FormulaComposition.Smooth
