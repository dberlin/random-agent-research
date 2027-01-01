module

public import PachRefinePack
public import PachRefineData
public import PachCapScale

@[expose] public section
noncomputable section
namespace PachSelection.Refine
open Finset Matrix WithLp Real
attribute [local instance] Stable.fin Stable.ne
variable {d : ℕ} {Ω : Fin d → Type} [∀ i, Fintype (Ω i)]
  {X : ∀ i, Ω i → Vec d} {p : ∀ i, Ω i → ℝ} {r : ℝ}
  (P : ∀ i, Pack (X i) (p i) r)

def packMix (ρ : ∀ i, (P i).I → ℝ) (i : Fin d) :=
  rowMix (ρ i) (P i).ν (fun l => ((P i).mask l).w)

lemma packMix_moment (ρ : ∀ i, (P i).I → ℝ) (i : Fin d) :
    average (fun i => (P i).Q) ρ i = frameMoment (packMix P ρ i) (X i) := by
  unfold average Pack.Q frameMoment packMix rowMix Pack.q
  simp only [Finset.smul_sum,smul_smul,sum_smul]
  exact sum_comm

lemma packMix_sub {ρ : ∀ i, (P i).I → ℝ} (lawρ : law ρ) (i : Fin d) :
    (∀ j, 0 ≤ packMix P ρ i j) ∧ ∑ j, packMix P ρ i j ≤ 1 :=
  mix_sub (lawρ.1 i) (lawρ.2 i) (P i).nn (P i).total (fun l => ((P i).mask l).box)

lemma packMix_dom (i : Fin d) (j : Ω i) : packMix P (fun i => (P i).L) i j ≤ p i j :=
  (sum_le_sum fun l _ => mul_le_mul_of_nonneg_left ((P i).q_le l j) ((P i).lnn l)).trans ((P i).dom j)

lemma packMix_iso (iso : ∑ i, frameMoment (p i) (X i) = 1) :
    (1 - ∑ i, average (fun i => (P i).Q) (fun i => (P i).L) i).PosSemidef := by
  rw [← iso,← sum_sub_distrib]
  apply posSemidef_sum
  intro i _
  rw [packMix_moment,frameMoment,frameMoment,← sum_sub_distrib]
  apply posSemidef_sum
  intro j _
  rw [← sub_smul]
  simpa only [star_trivial] using (posSemidef_vecMulVec_self_star (X i j)).smul
    (sub_nonneg.mpr (packMix_dom P i j))

lemma packLists (hd : 2 ≤ (d:ℝ)) (hr : 2 ≤ r*d) (hs : ∀ i, ∑ j, p i j = 1)
    (hu : ∀ i j, ‖toLp 2 (X i j)‖ = 1) (iso : ∑ i, frameMoment (p i) (X i) = 1) :
    Lists (fun i => (P i).Q) (fun i => (P i).y) (fun i => (P i).L) (4*r) := by
  refine ⟨fun i l => frameMoment_psd ((P i).q_nn l) _,
    fun i l => ((P i).Q_trace (hu i) l).trans_le ((P i).q_sub l),
    fun i l => bary_dom ((P i).q_nn l) ((P i).q_sub l) _,fun i => (P i).lnn,
    fun i => (P i).L_sub (hs i),packMix_iso P iso,?_,fun i => (P i).y_mass hd hr (hs i) (hu i)⟩
  have lower := sum_le_sum (s:=univ) fun i _ => (P i).trace_short hd (hs i) (hu i)
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at lower
  have dp : 0 < (d:ℝ) := by linarith
  refine le_trans (sub_le_sub_left lower _) ?_
  field_simp
  linarith only [hd]

lemma packMix_mixed (ρ : ∀ i, (P i).I → ℝ) :
    mixed (average (fun i => (P i).Q) ρ) = capZ (packMix P ρ) X 2 := by
  have eq : average (fun i => (P i).Q) ρ = rowMoment (packMix P ρ) X :=
    funext (packMix_moment P ρ)
  rw [mixed,eq,momentPencil_coefficient]
  simp only [capZ,capWeight,sq_abs]

lemma packMix_scale (ρ : ∀ i, (P i).I → ℝ) {s : Fin d → ℝ} (hs : ∀ i, 0 < s i) {G : ℝ}
    (bound : exp (2*((∑ i, log (s i))+G)) ≤ mixed (average (fun i => (P i).Q) ρ)) :
    exp G ^ 2 ≤ capZ (packMix P ρ) (capRescale X s) 2 := by
  rw [capZ_rescale hs,le_div_iff₀ (pow_pos (prod_pos fun i _ => hs i) _)]
  have twice (x : ℝ) : exp (2*x) = exp x ^ 2 := by rw [two_mul,exp_add,sq]
  rw [packMix_mixed,twice,exp_add,exp_sum] at bound
  simpa only [exp_log (hs _),mul_pow,mul_comm (exp G ^ 2)] using bound

end PachSelection.Refine
