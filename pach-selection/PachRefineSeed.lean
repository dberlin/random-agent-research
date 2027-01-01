module

public import PachRefineMarked

@[expose] public section
noncomputable section
namespace PachSelection.Refine.Lists
open Matrix Finset Real WithLp Mark
variable {d : ℕ} {κ : Fin d → Type*} [∀ i, Fintype (κ i)]
  {Q : ∀ i, κ i → Mat d} {y : ∀ i, κ i → Vec d} {L : ∀ i, κ i → ℝ} {δ : ℝ}
  (h : Lists Q y L δ)
include h

lemma base_row (i) : (rowMoment L y i).PosSemidef :=
  posSemidef_sum _ fun j _ => (outer_psd (y i j)).smul (h.nn i j)

lemma row_dom (i) : (average Q L i - rowMoment L y i).PosSemidef := by
  unfold average rowMoment
  rw [← sum_sub_distrib]
  refine posSemidef_sum _ fun j _ => ?_
  rw [← smul_sub]
  exact (h.dom i j).smul (h.nn i j)

lemma row_trace (i) : (rowMoment L y i).trace ≤ 1 := by
  have t := (h.row_dom i).trace_nonneg
  rw [trace_sub] at t
  exact (sub_nonneg.mp t).trans (h.base_trace i)

lemma row_lower (i) : 1-10*δ^2 ≤ (rowMoment L y i).trace := by
  simpa only [rowMoment,trace_sum,trace_smul,smul_eq_mul,trace_vecMulVec] using h.mass i

lemma row_iso : (1-∑ i, rowMoment L y i).PosSemidef := by
  have p : ((∑ i, average Q L i) - ∑ i, rowMoment L y i).PosSemidef := by
    rw [← sum_sub_distrib]
    exact posSemidef_sum _ fun i _ => h.row_dom i
  simpa only [sub_add_sub_cancel] using h.iso.add p

lemma unit (i j) : ‖toLp 2 (y i j)‖ ≤ 1 := by
  have t := (h.dom i j).trace_nonneg
  rw [trace_sub,trace_vecMulVec] at t
  apply le_of_sq_le_sq _ zero_le_one
  rw [EuclideanSpace.real_norm_sq_eq,one_pow]
  simpa only [dotProduct,sq,ofLp_toLp] using (sub_nonneg.mp t).trans (h.tr i j)

/-- A seed of actual rows for any prescribed marked subset. This includes
S empty and has no dimension-dependent Stirling remainder. -/
theorem seed {x : ℝ} (xp : 0 ≤ x) (eq : δ = exp (-x)) (tiny : 20*δ ≤ 1)
    (hd : 0 < d) (S : Finset (Fin d)) (small : 2*S.card ≤ d) :
    ∃ I ⊆ S, ∃ v : Fin d → Vec d, (∀ i ∈ I, ∃ j, v i = y i j) ∧
      x*(S.card-I.card:ℕ) ≤ 3*S.card ∧ exp (-3*S.card) ≤ (rowGram v I).det := by
  subst δ
  have less : S.card < d := by omega
  obtain ⟨R,pr,_,cap,lo⟩ := marked_completion S less h.base_row h.row_trace h.row_iso
  obtain ⟨J,cost⟩ := Mark.select S x R L y pr h.nn h.sub h.row_trace h.row_lower tiny lo
  obtain ⟨I,sub,v,good,paid⟩ := marked_cost S small less y pr cap J cost
  refine ⟨I,sub,v,good,split_price xp paid ?_⟩
  intro i hi
  obtain ⟨j,e⟩ := good i hi
  rw [e]
  exact h.unit i j

end PachSelection.Refine.Lists
