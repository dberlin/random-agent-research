module

public import PlackettConditional
public import PlackettTest

@[expose] public section
noncomputable section
namespace PachSelection.Orthant.Flux
open Matrix Real MeasureTheory
open scoped MatrixOrder Matrix.Norms.L2Operator
variable {ι : Type} [DecidableEq ι] {I : Finset ι} {A : ArrayOn ι}

def normalizer (I : Finset ι) (A : ArrayOn ι) := test false (kernel I A)

private lemma factor_exists {κ : Type} [Fintype κ] [DecidableEq κ] {M : Matrix κ κ ℝ}
    (hp : M.PosDef) : ∃ B : Matrix κ κ ℝ, B.det ≠ 0 ∧ B * Bᵀ = M := by
  have hn := hp.posSemidef.nonneg
  let B := CFC.sqrt M
  have hu : IsUnit B := (CFC.isUnit_sqrt_iff _ hn).mpr hp.isUnit
  have hb : Bᵀ = B := by
    have he : Bᴴ = B := (CFC.sqrt_nonneg M).isSelfAdjoint
    simpa using he
  exact ⟨B,(B.isUnit_iff_isUnit_det.mp hu).ne_zero,by rw [hb]; exact CFC.sqrt_mul_sqrt_self _ hn⟩

lemma mass (hp : (block I A).PosDef) :
    normalizer I A = (√(2*π)) ^ I.card * √((block I A).det) := by
  obtain ⟨B,hn,e⟩ := factor_exists hp
  have h := integral_factor hn e (f := fun _ => (1:ℝ)) measurable_const
  have hp' : IsProbabilityMeasure (iid (↥I)) := by unfold iid; infer_instance
  simp only [integral_const,probReal_univ,one_smul,one_mul,Fintype.card_coe,abs_inv,inv_pow,
    ← mul_inv] at h
  have d : √((block I A).det) = |B.det| := by rw [← e,det_mul,det_transpose,← sq,sqrt_sq_eq_abs]
  rw [normalizer,full,d]
  have nz : (√(2*π)) ^ I.card * |B.det| ≠ 0 := by positivity
  apply mul_left_cancel₀ (inv_ne_zero nz)
  rw [inv_mul_cancel₀ nz]
  exact h.symm

lemma mass_pos (hp : (block I A).PosDef) : 0 < normalizer I A := by
  rw [mass hp]
  exact mul_pos (by positivity) (sqrt_pos.mpr hp.det_pos)

lemma mass_split (p : Positive I A) (i j : ↥I) (ne : i ≠ j) :
    normalizer I A = 2 * π * √(pairDet A i j) *
      normalizer (remaining i j) (conditional A i j) := by
  obtain ⟨pd,ps,det,_⟩ := conditioning p i j ne
  rw [mass (block_posDef p),mass ps,det,sqrt_mul pd.le,remaining_size i j ne,pow_add,
    sq_sqrt (by positivity : 0 ≤ 2*π)]
  ring

lemma probability_eq (I : Finset ι) (A : ArrayOn ι) :
    probability I A = test true (kernel I A) / normalizer I A := by
  rw [normalizer,full]; rfl

end PachSelection.Orthant.Flux
