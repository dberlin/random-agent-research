module

public import PlackettEdges
public import PachFourEdges

@[expose] public section
noncomputable section
namespace PachSelection.Orthant
open Matrix Real Flux
open scoped Matrix.Norms.Operator
variable {ι : Type} [DecidableEq ι]

omit [DecidableEq ι] in
lemma segment_deriv (I : Finset ι) (A B : ArrayOn ι) (t : ℝ) :
    HasDerivAt (fun s => block I (segment A B s)) (block I B - block I A) t := by
  have eq : (fun s => block I (segment A B s)) =
      fun s : ℝ => (1-s) • block I A + s • block I B := rfl
  rw [eq]
  have h := (((hasDerivAt_const t (1:ℝ)).sub (hasDerivAt_id' t)).smul_const (block I A)).add
    ((hasDerivAt_id' t).smul_const (block I B))
  refine h.congr_deriv ?_
  simp only [zero_sub,neg_smul,one_smul]
  exact (sub_eq_neg_add _ _).symm

/-- Local form: only the covariance block at the evaluation point must
    be positive definite. The segment itself is defined on the full line. -/
theorem ratio_deriv {I : Finset ι} {A B : ArrayOn ι} {t : ℝ}
    (p : Positive I (segment A B t)) (same : ∀ i ∈ I, A i i = B i i) :
    HasDerivAt (fun u => ratio I (segment A B u)) (edgeSum I A B (segment A B t) / π) t := by
  let H := block I B - block I A
  have hd : ∀ i, H i i = 0 := fun i => sub_eq_zero.mpr (same _ i.property).symm
  let P := (block I (segment A B t))⁻¹
  have hp := block_posDef p
  have nz : test false (bell P) ≠ 0 := (mass_pos hp).ne'
  have hn := integral_deriv true (segment_deriv I A B) hp
  have hz := integral_deriv false (segment_deriv I A B) hp
  have h := ((hn.div hz nz).const_mul ((2:ℝ)^I.card))
  rw [cancel hp.inv H (full_cancel p hd) nz] at h
  rw [← edge_total p same]
  simp only [ratio,probability_eq]
  exact h

/-- Plackett's reduction formula on arbitrary selected positive definite
    blocks, with the ordered-pair normalization of `edgeSum`. -/
theorem plackett (ι : Type) [DecidableEq ι] : Plackett ι := by
  intro I A B ha hb same t ht
  exact ratio_deriv (positive_segment_closed ha hb ht) same

end PachSelection.Orthant
