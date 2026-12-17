import EntropyData
import Mathlib.Algebra.BigOperators.Field

/-! Uniform restricted entropy and the likelihood ratio used for fair masks. -/
noncomputable section
namespace GrowingBudget.Law
open Finset Real RestrictionEnvelope
open scoped Classical
variable {m r w : ℕ} {L : Lists m r w} (μ : Law L)

private theorem uniform_mass {α : Type} (Y : ↥μ.X → α) (x : ↥μ.X) (S : Finset (Input m))
    (hs : S ⊆ μ.X) (he : ∀ y : ↥μ.X, Y y = Y x ↔ y.val ∈ S) :
    fibreMass μ.prob Y (Y x) = (S.card:ℝ) / μ.X.card := by
  unfold fibreMass prob
  have eq : (univ.filter fun y : ↥μ.X => Y y = Y x).image Subtype.val = S := by
    ext y
    simp only [mem_image, mem_filter, mem_univ, true_and, he]
    exact ⟨by rintro ⟨u,h,rfl⟩; exact h, fun h => ⟨⟨y,hs h⟩,h,rfl⟩⟩
  have hc := congrArg Finset.card eq
  rw [card_image_of_injective _ Subtype.val_injective] at hc
  rw [← sum_filter, sum_const, hc, nsmul_eq_mul, div_eq_mul_inv]

theorem entropy_eq (hne : μ.X.Nonempty) :
    entropy μ.prob (fun x => x.val) = log μ.X.card / log 2 := by
  have hp : 0 < (μ.X.card:ℝ) := by exact_mod_cast card_pos.mpr hne
  have hc (x : ↥μ.X) : fibreMass μ.prob (fun _ => ()) () = 1 := by
    simpa only [div_self hp.ne'] using μ.uniform_mass (fun _ => ()) x μ.X (by rfl)
      (fun y => iff_of_true rfl y.property)
  have hj (x : ↥μ.X) : fibreMass μ.prob (fun u => ((),u.val)) ((),x.val) =
      1 / (μ.X.card:ℝ) := by
    simpa using μ.uniform_mass (fun u => ((),u.val)) x {x.val} (singleton_subset_iff.mpr x.property)
      (fun y => by simp)
  obtain ⟨x,hx⟩ := hne
  unfold entropy conditionalEntropy
  simp only [hc ⟨x,hx⟩, hj, log_one, one_div, log_inv, zero_sub, neg_neg, prob,
    sum_const, card_univ, Fintype.card_coe, nsmul_eq_mul]
  field_simp

theorem label_cell_iff (I : Finset (Fin r)) (x y : ↥μ.X) :
    μ.labels I y = μ.labels I x ↔ y.val ∈ μ.cell x.val I := by
  simp only [cell, mem_filter, y.property, true_and]
  constructor
  · intro he i hi
    simpa [labels,hi] using congrFun he.symm i
  · intro h
    funext i
    by_cases hi : i ∈ I
    · simp [labels,hi,h i hi]
    · simp [labels,hi]

theorem log_cell (hne : μ.X.Nonempty) (I : Finset (Fin r)) (x : ↥μ.X) :
    log (fibreMass μ.prob (μ.labels I) (μ.labels I x)) -
      log (fibreMass μ.prob (fun y => (μ.labels I y,y.val)) (μ.labels I x,x.val)) =
    log (μ.cell x.val I).card := by
  have hp : 0 < (μ.X.card:ℝ) := by exact_mod_cast card_pos.mpr hne
  have hc : 0 < ((μ.cell x.val I).card:ℝ) := by
    exact_mod_cast card_pos.mpr ⟨x.val,(μ.label_cell_iff I x x).mp rfl⟩
  have hj := μ.uniform_mass (fun u => (μ.labels I u,u.val)) x {x.val}
    (singleton_subset_iff.mpr x.property) (fun y => by
      simp only [Prod.mk.injEq,mem_singleton]
      exact ⟨And.right,fun h => ⟨congrArg _ (Subtype.ext h),h⟩⟩)
  rw [μ.uniform_mass _ _ (μ.cell x.val I) (filter_subset _ _) (μ.label_cell_iff I x), hj, card_singleton,
    Nat.cast_one, log_div hc.ne' hp.ne', log_div one_ne_zero hp.ne', log_one]
  ring

theorem log_bit (hne : μ.X.Nonempty) (I : Finset (Fin r)) (x : ↥μ.X) (j : Fin m) :
    log (fibreMass μ.prob (μ.labels I) (μ.labels I x)) -
      log (fibreMass μ.prob (fun y => (μ.labels I y,y.val j)) (μ.labels I x,x.val j)) =
    -log (((μ.cell x.val I).filter fun y => y j = x.val j).card / ((μ.cell x.val I).card:ℝ)) := by
  have hp : 0 < (μ.X.card:ℝ) := by exact_mod_cast card_pos.mpr hne
  have hx := (μ.label_cell_iff I x x).mp rfl
  have hc : 0 < ((μ.cell x.val I).card:ℝ) := by exact_mod_cast card_pos.mpr ⟨_,hx⟩
  let F := (μ.cell x.val I).filter fun y => y j = x.val j
  have hf : 0 < (F.card:ℝ) := by exact_mod_cast card_pos.mpr (show F.Nonempty from ⟨_,mem_filter.mpr ⟨hx,rfl⟩⟩)
  have hj := μ.uniform_mass (fun u => (μ.labels I u,u.val j)) x F
    ((filter_subset _ _).trans (filter_subset _ _)) (fun y => by
      simp only [Prod.mk.injEq, F, mem_filter, μ.label_cell_iff])
  rw [μ.uniform_mass _ _ (μ.cell x.val I) (filter_subset _ _) (μ.label_cell_iff I x), hj,
    log_div hc.ne' hp.ne', log_div hf.ne' hp.ne', log_div hf.ne' hc.ne']
  ring

theorem total_eq (hne : μ.X.Nonempty) (R : Finset (Fin r)) :
    μ.totalCorrelation R = (μ.X.card:ℝ) * log 2 * μ.tc (univ \ R) := by
  have hp : 0 < (μ.X.card:ℝ) := by exact_mod_cast card_pos.mpr hne
  have hlog : 0 < log 2 := by positivity
  unfold tc conditionalEntropy
  simp only [log_cell μ hne, log_bit μ hne, ← sum_div, ← sub_div]
  rw [sum_comm, ← sum_sub_distrib, mul_assoc, mul_div_cancel₀ _ hlog.ne']
  unfold totalCorrelation
  rw [← sum_attach, mul_sum]
  apply sum_congr rfl
  intro x _
  have hx := (μ.label_cell_iff (univ \ R) x x).mp rfl
  have hc : 0 < ((μ.cell x.val (univ \ R)).card:ℝ) := by exact_mod_cast card_pos.mpr ⟨_,hx⟩
  have hn (j : Fin m) (_ : j ∈ μ.live) :
      (((μ.cell x.val (univ \ R)).filter fun y => y j = x.val j).card:ℝ) /
        (μ.cell x.val (univ \ R)).card ≠ 0 := by
    apply div_ne_zero _ hc.ne'
    refine Nat.cast_ne_zero.mpr (Nat.ne_of_gt (card_pos.mpr ?_))
    exact ⟨x.val,mem_filter.mpr ⟨hx,rfl⟩⟩
  simp only [reference, log_mul hc.ne' (prod_ne_zero_iff.mpr hn), log_prod hn,
    ← mul_sum, sum_neg_distrib, prob]
  field_simp
  ring

#print axioms total_eq
end GrowingBudget.Law
