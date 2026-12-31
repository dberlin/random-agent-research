module

public import Guard7Proj
public import GuardSparse2

@[expose] public section

/-! The normals used by the sparse-difference guard are rational. Both kinds
of normals use the same selected Gram inverse. In particular, choosing a
projection over the reals does not give the algorithm a sign oracle. -/

namespace ThresholdCounting.ProjectionGuard.Sparse2
open Finset GuardPanel ThresholdCounting.Guard7
noncomputable section

variable {ι D : Type} [Fintype D] [DecidableEq ι]
variable {L : ι → D → ℚ} (I : IndependentSet (realRows L))

/-- The rational normal for a prescribed vector of inner products. -/
def normalQ (v : ↥I.val → ℚ) : D → ℚ := ∑ i : I.val, solve L I.val v i • L i

private theorem dot_cast (u v : D → ℚ) :
    realVec u ⬝ᵥ realVec v = ((u ⬝ᵥ v : ℚ) : ℝ) := by
  simp only [dotProduct, realVec, Rat.cast_sum, Rat.cast_mul]

theorem normal_dot (v : ↥I.val → ℚ) (i : ↥I.val) :
    realVec (normalQ I v) ⬝ᵥ realRows L i = (v i : ℝ) := by
  rw [dotProduct_comm]
  change realVec (L i) ⬝ᵥ realVec (normalQ I v) = _
  rw [dot_cast, normalQ, dotProduct_sum]
  simp only [dotProduct_smul, smul_eq_mul, solve_spec (indep_rat I.property)]

private theorem normal_eval (v : ↥I.val → ℚ) (x : D → ℝ) :
    realVec (normalQ I v) ⬝ᵥ x =
      ∑ i : I.val, (solve L I.val v i : ℝ) * (realRows L i ⬝ᵥ x) := by
  have he : realVec (normalQ I v) = ∑ i : I.val, (solve L I.val v i : ℝ) • realRows L i := by
    funext k
    rw [realVec, normalQ, Finset.sum_apply, Finset.sum_apply]
    simp only [Pi.smul_apply, smul_eq_mul, Rat.cast_sum, Rat.cast_mul, realRows]
  rw [he, sum_dotProduct]
  simp only [smul_dotProduct, smul_eq_mul]

/-- Pair the projection equation with the selected rational normal. -/
theorem normal_pair (v : ↥I.val → ℚ) {b : ι → ℝ} {c : D → ℝ}
    (p : Projection (realRows L) b c I.val) :
    ∑ i : I.val, (solve L I.val v i : ℝ) * b i - realVec (normalQ I v) ⬝ᵥ c =
      ∑ i : I.val, p.coeff i * (v i : ℝ) := by
  have he := congrArg (fun x => realVec (normalQ I v) ⬝ᵥ x) p.normal
  rw [dotProduct_sub, normal_eval I v p.point, dotProduct_sum,
    ← Finset.sum_coe_sort I.val (fun i => realVec (normalQ I v) ⬝ᵥ (p.coeff i • realRows L i))] at he
  have hr (i : ↥I.val) : realRows L i ⬝ᵥ p.point = b i := p.onRow i i.property
  simpa only [hr, dotProduct_smul, smul_eq_mul, normal_dot] using he

/-- The centre term of the multiplier is the negative dual normal. -/
def multQ (i : ↥I.val) : D → ℚ := -normalQ I (Pi.single i 1)

theorem mult_ne_zero (i : ↥I.val) : multQ I i ≠ 0 := by
  intro hz
  have hn : normalQ I (Pi.single i 1) = 0 := neg_eq_zero.mp hz
  have h := normal_dot I (Pi.single i 1) i
  rw [hn, show realVec (0 : D → ℚ) = 0 by funext k; simp [realVec], zero_dotProduct] at h
  simp at h

theorem mult_eq (i : ↥I.val) {b : ι → ℝ} {c : D → ℝ}
    (p : Projection (realRows L) b c I.val) :
    p.coeff i = (∑ k : I.val, (solve L I.val (Pi.single i 1) k : ℝ) * b k) +
      realVec (multQ I i) ⬝ᵥ c := by
  have h := normal_pair I (Pi.single i 1) p
  have one : (∑ k : I.val, p.coeff k * (((Pi.single i 1 : ↥I.val → ℚ) k) : ℝ)) = p.coeff i := by
    rw [sum_eq_single i (fun k _ hk => by simp [hk]) (fun hn => absurd (mem_univ i) hn)]
    simp
  rw [one] at h
  have e : realVec (multQ I i) = -realVec (normalQ I (Pi.single i 1)) := by
    funext k; simp [multQ, realVec]
  rw [e, neg_dotProduct, ← sub_eq_add_neg]
  exact h.symm

/-- The right-hand side for the orthogonal projection of an arbitrary row. -/
def crossQ (j : ι) (i : ↥I.val) : ℚ := L j ⬝ᵥ L i

def residualQ (j : ι) : D → ℚ := L j - normalQ I (crossQ I j)

theorem slack_eq (j : ι) {b : ι → ℝ} {c : D → ℝ}
    (p : Projection (realRows L) b c I.val) :
    realRows L j ⬝ᵥ p.point - b j =
      ((∑ i : I.val, (solve L I.val (crossQ I j) i : ℝ) * b i) - b j) +
        realVec (residualQ I j) ⬝ᵥ c := by
  have h := normal_pair I (crossQ I j) p
  have hp := congrArg (fun x => realRows L j ⬝ᵥ x) p.normal
  rw [dotProduct_sub, dotProduct_sum, ← Finset.sum_coe_sort I.val
    (fun i => realRows L j ⬝ᵥ (p.coeff i • realRows L i))] at hp
  have hd (i : ↥I.val) : realRows L j ⬝ᵥ realRows L i = (crossQ I j i : ℝ) :=
    dot_cast (L j) (L i)
  simp only [dotProduct_smul, smul_eq_mul, hd] at hp
  have he : realVec (residualQ I j) = realRows L j - realVec (normalQ I (crossQ I j)) := by
    funext k; simp [realVec, realRows, residualQ]
  rw [he,sub_dotProduct]
  linarith only [h,hp]

end
end ThresholdCounting.ProjectionGuard.Sparse2
