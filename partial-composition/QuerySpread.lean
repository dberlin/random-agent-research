module

public import QueryCutoff
public import QueryOpposite

@[expose] public section
noncomputable section
namespace PartialComposition.Quantum.Comparison
open Finset
open scoped Classical
variable {I J : Type} [Fintype J] {L t : ℕ} {U : J → Finset I}

/-- Incidence tail required of the sampled supports. The shift from `s`
    to its neighbor cannot activate outside this range. -/
def Spread (U : J → Finset I) (L t : ℕ) := ∀ s : Finset I, s.card ≤ L →
  L^2 * #{j | t ≤ (s ∩ U j).card} ≤ Fintype.card J

lemma rough [Nonempty J] (pos : 0 < L) (spread : Spread U L t) (i : I) (s : Finset I) :
    (Fintype.card J:ℝ)⁻¹ * (∑ j, (cutoff L t (U j) s - cutoff L t (U j) (twist i s))^2) ≤
      2/(L:ℝ)^2 := by
  by_cases h : s.card ≤ L
  · have hp : 0 < (Fintype.card J:ℝ) := by exact_mod_cast Fintype.card_pos
    have lp : 0 < (L:ℝ)^2 := by positivity
    rw [inv_mul_le_iff₀ hp]
    refine (sum_le_sum fun j _ => cutoff_change (t:=t) pos i s (U j)).trans ?_
    rw [sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,sum_boole]
    have bad : (L:ℝ)^2 * (#{j | t ≤ (s ∩ U j).card}:ℝ) ≤ Fintype.card J := by
      exact_mod_cast spread s h
    field_simp
    linarith only [bad]
  · have z (j) : cutoff L t (U j) s - cutoff L t (U j) (twist i s) = 0 :=
      Classical.byContradiction fun e => h (nearby i e).2
    simp only [z,zero_pow (by decide : 2 ≠ 0),sum_const_zero,mul_zero]
    positivity

variable [Fintype I]

def localBand (U : J → Finset I) (t : ℕ) (j : J) (s : Finset I) := (s ∩ U j).card ≤ t+1

theorem radial [Nonempty J] (pos : 0 < L) (spread : Spread U L t)
    {ρ : J → Cube I → ℝ} (nn : ∀ j x, 0 ≤ ρ j x) (unit : ∀ j, ∑ x, ρ j x = 1)
    (orth : ∀ j, Orthogonal (ρ j) (localBand U t j)) :
    Spectrum ρ (fun j => cutoff L t (U j)) (localBand U t) (2/(L:ℝ)^2) := by
  refine ⟨nn,unit,orth,fun j => ?_,fun j s => ?_,fun j s h => ?_,
    fun i j s e => (nearby i e).1,rough pos spread⟩
  · simp [cutoff,ramp,pos.ne']
  · obtain ⟨a,b⟩ := cutoff_bounds (L:=L) (t:=t) (U j) s
    rwa [abs_of_nonneg a]
  · exact (cutoff_active h).1.trans (Nat.le_succ _)

/-- In the chosen units the radial horizon L is a linear lower bound
    up to a factor 30, independent of the event multiplicities. -/
theorem horizon {Z : Type} [Fintype Z] {f : Promise (Cube I)} (pos : 0 < L)
    {P : Transfer I J fair (2/(L:ℝ)^2)} {Q : Transfer I Z fair (2/(L:ℝ)^2)}
    (yes : Heavy P f true) (no : Heavy Q f false) : L ≤ 15 * (queries f+1) * 2 := by
  refine price (fun x => by unfold fair; positivity) (fair_total I) (by positivity) yes no ?_
  rw [div_mul_cancel₀ _ (by positivity)]
  norm_num

end PartialComposition.Quantum.Comparison
