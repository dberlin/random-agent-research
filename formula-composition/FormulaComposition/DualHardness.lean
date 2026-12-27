module

public import FormulaComposition.SpectralComposition
public import FormulaComposition.RegularTables
public import FormulaComposition.BalancedRows
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

@[expose] public section

namespace FormulaComposition.Smooth

open Real Finset
open scoped Classical

variable {k u D : ℕ} {a C γ η K : ℝ} {Ω : Type} [Fintype Ω] [Nonempty Ω]

/-- The weight in `error` is a probability density relative to uniform
inputs. For balanced tables it is just the absolute value of ψ at the output. -/
def Hard (H : Bits k → Bool) (ψ : Bits k → ℝ) (γ η L : ℝ) (R : Tables k (Bits u)) : Prop :=
  Full R ∧ expUnif (fun x => |density ψ R x|) = 1 ∧
  ∀ f : RawFormula (Coord k u), (f.leaves : ℝ) ≤ L →
    let F := fun x => f.eval (flatten x)
    |overlap (fun x => boolSign (F x)) (density ψ R)| < η ∧
    (γ - η) / 2 < error H ψ R F ∧ F ≠ fun x => H (output R x)

theorem dual_hardness (hw : ApproxAt (η / 4) K) (hK : 1 ≤ K) (hη : 0 < η) (he : η < γ)
    {sample : Ω → Bits u → Bool} (hr : RowBound sample a) (ha : 0 < a)
    (hC : 0 ≤ C) (hb : 8 * a = exp (-(2 * (2 * C + 2) + 6) - 1))
    (hd : 1 ≤ D) (hk : 1 ≤ k) (hu : 1 ≤ u) (hdK : K ≤ D / 4096) (hdη : 8 / η ≤ D)
    (hn : 2 * (2 * C + 2) + 6 ≤ a ^ 2 * (2 : ℝ) ^ u)
    {H : Bits k → Bool} {ψ : Bits k → ℝ} (hψ : Dual D C γ H ψ) :
    prob (fun w : Fin k → Ω => Regular D (draw sample w) ∧
      ¬ Hard H ψ γ η (budget (a ^ 2 / (6 * 4096 ^ 2 * K ^ 2)) D k u) (draw sample w)) ≤
      exp (-(a ^ 2 * D) * 2 ^ u / 64) := by
  let G (w : Fin k → Ω) := if Regular D (draw sample w) then density ψ (draw sample w) else fun _ => 0
  have hg (w) : Spectral D (2 * C + 2) (draw sample w) (G w) := by
    unfold G; split
    · next h => exact hψ.spectral hC h
    · exact spectral_zero _ _ _
  have hnrm (w) : expUnif (fun x => |G w x|) ≤ 1 := by
    unfold G; split
    · next h => rw [density_norm h.full, hψ.normalized]
    · simp [expUnif_const]
  have hraw (w) (T : Finset (Coord k u)) (hT : T.card < D) :
      overlap (fun x => ∏ i ∈ T, boolSign (flatten x i)) (G w) = 0 := by
    unfold G; split
    · next h => exact raw_zero hψ.pure h.full T hT
    · simp [overlap, expUnif_const]
  refine le_trans (prob_mono ?_) (spectral_composition hw hK hη hr ha (by linarith) hb hd hk hu
    hdK hdη hn G hg hnrm hraw)
  rintro w ⟨hreg, hbad⟩
  by_contra hgood
  apply hbad
  refine ⟨hreg.full, (density_norm hreg.full _).trans hψ.normalized, ?_⟩
  intro f hf
  let F := fun x => f.eval (flatten x)
  have hlo : |overlap (fun x => boolSign (F x)) (G w)| ≤ η / 2 :=
    le_of_not_gt fun h => hgood ⟨f, hf, h⟩
  rw [show G w = density ψ (draw sample w) from ite_eq_left hreg] at hlo
  have hh := hlo.trans_lt (show η / 2 < η by linarith)
  have herr := dual_error hψ.aligned hreg.full F hh
  refine ⟨hh, herr, ?_⟩
  intro hsame
  have hsame' : F = fun x => H (output (draw sample w) x) := hsame
  have hz : error H ψ (draw sample w) F = 0 := by simp [error, hsame', boolInd, expUnif_const]
  linarith

end FormulaComposition.Smooth
