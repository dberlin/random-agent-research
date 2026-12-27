module

public import ProjectionGuard

@[expose] public section

/-!
# Simultaneous perturbation of projection guards

Move each offset by a signed, distinct positive power of a common parameter.
An off-set row evaluated on a projection is affine in the selected offsets
alone. Thus its own perturbation cannot cancel in the slack polynomial.
-/

namespace ThresholdCounting.ProjectionGuard
noncomputable section
open Finset Filter Topology Polynomial

variable {ι D : Type*} [Fintype D]

/-- The coefficients depend on the selected rows and the test row, not on
any offsets or on the centre. Project the test normal onto the row span. -/
theorem projection_row_affine {L : ι → D → ℝ} {I : Finset ι}
    (ind : LinearIndependent ℝ (fun i : I => L i)) (j : ι) :
    ∃ a : ι → ℝ, ∀ (b : ι → ℝ) (c : D → ℝ) (p : Projection L b c I),
      L j ⬝ᵥ p.point = L j ⬝ᵥ c + ∑ i ∈ I, a i * (b i - L i ⬝ᵥ c) := by
  obtain ⟨q⟩ := projection_exists ind (fun i => L i ⬝ᵥ L j) 0
  refine ⟨q.coeff, fun b c p => ?_⟩
  have he : (p.point - c) ⬝ᵥ L j = (p.point - c) ⬝ᵥ q.point := by
    rw [p.normal, sum_dotProduct, sum_dotProduct]
    refine sum_congr rfl fun i hi => ?_
    rw [smul_dotProduct, smul_dotProduct, q.onRow i hi]
  rw [← sub_eq_iff_eq_add', ← dotProduct_sub, dotProduct_comm, he,
    dotProduct_comm, ← sub_zero q.point, q.normal, sum_dotProduct]
  refine sum_congr rfl fun i hi => ?_
  rw [smul_dotProduct, smul_eq_mul, dotProduct_sub, p.onRow i hi]

/-- `weak i = true` means a tie is accepted. -/
def originalAnswer (weak : ι → Bool) (L : ι → D → ℝ) (b : ι → ℝ) (y : D → ℝ)
    (i : ι) : Bool :=
  if weak i then decide (b i ≤ L i ⬝ᵥ y) else decide (b i < L i ⬝ᵥ y)

/-- The row with label `e i` gets exponent `e i + 1`, never exponent zero. -/
def perturb (e : ι → ℕ) (weak : ι → Bool) (b : ι → ℝ) (t : ℝ) (i : ι) : ℝ :=
  b i + (if weak i then -1 else 1) * t ^ (e i + 1)

variable {e : ι → ℕ} (weak : ι → Bool) (L : ι → D → ℝ) (b : ι → ℝ) (c y : D → ℝ)

/-- A single unselected row fails genericity at only finitely many parameters,
even if its normal is zero or belongs to the span of the selected rows. -/
private theorem cofinite_row (inj : Function.Injective e) (I : Finset ι)
    (ind : LinearIndependent ℝ (fun i : I => L i)) (j : ι) (hj : j ∉ I) :
    ∀ᶠ t : ℝ in cofinite, ∀ p : Projection L (perturb e weak b t) c I,
      L j ⬝ᵥ p.point ≠ perturb e weak b t j := by
  obtain ⟨a, ha⟩ := projection_row_affine ind j
  let B (i : ι) : ℝ[X] := C (b i - L i ⬝ᵥ c) +
    C (if weak i then -1 else 1) * X ^ (e i + 1)
  let F : ℝ[X] := B j - ∑ i ∈ I, C (a i) * B i
  have hz : (∑ i ∈ I, C (a i) * B i).coeff (e j + 1) = 0 := by
    change lcoeff ℝ (e j + 1) _ = 0
    rw [map_sum]
    refine sum_eq_zero fun i hi => ?_
    have hne : e j ≠ e i := fun h => hj (inj h ▸ hi)
    change (C (a i) * B i).coeff (e j + 1) = 0
    rw [coeff_C_mul]
    simp [B, hne]
  have hF : F ≠ 0 := by
    intro h
    have hc := congrArg (fun f : ℝ[X] => f.coeff (e j + 1)) h
    simp only [F, coeff_sub, hz, sub_zero, coeff_zero] at hc
    cases hw : weak j <;> simp [B, hw] at hc
  have hne : ∀ᶠ t : ℝ in cofinite, F.eval t ≠ 0 := by
    rw [eventually_cofinite]
    simpa only [ne_eq, not_not, IsRoot.def] using finite_setOfPred_isRoot hF
  refine hne.mono fun t ht p he => ht ?_
  have hev (i : ι) : (B i).eval t = perturb e weak b t i - L i ⬝ᵥ c := by
    simp only [B, eval_add, eval_C, eval_mul, eval_pow, eval_X, perturb]
    ring
  rw [ha _ _ p] at he
  simp only [F, eval_sub, eval_finsetSum, eval_mul, eval_C, hev]
  exact sub_eq_zero.mpr (sub_eq_iff_eq_add'.mpr he.symm)

variable [Finite ι]

/-- All independent subsets and all solutions of their projection equations
are generic at once, outside a finite set of exceptional parameters. -/
theorem cofinite_perturb_offSet (inj : Function.Injective e) :
    ∀ᶠ t : ℝ in cofinite, ∀ I : Finset ι, LinearIndependent ℝ (fun i : I => L i) →
      ∀ p : Projection L (perturb e weak b t) c I, p.OffSet := by
  refine eventually_all.mpr fun I => eventually_all.mpr fun ind => ?_
  have rows : ∀ᶠ t : ℝ in cofinite, ∀ j ∉ I,
      ∀ p : Projection L (perturb e weak b t) c I, L j ⬝ᵥ p.point ≠ perturb e weak b t j :=
    eventually_all.mpr fun j => eventually_all.mpr fun hj => cofinite_row weak L b c inj I ind j hj
  exact rows.mono fun _ ht p j hj => ht j hj p

/-- For every sufficiently small positive parameter the original answers
are realized strictly, with arbitrarily small changes to every offset. -/
theorem eventually_perturb_answers (e : ι → ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ i, |perturb e weak b t i - b i| < ε ∧
      if originalAnswer weak L b y i then perturb e weak b t i < L i ⬝ᵥ y
      else L i ⬝ᵥ y < perturb e weak b t i := by
  refine eventually_all.mpr fun i => ?_
  have lim : Tendsto (fun t => perturb e weak b t i) (𝓝[>] 0) (𝓝 (b i)) := by
    have tid : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
    simpa [perturb] using (tendsto_const_nhds (x := b i)).add
      ((tendsto_const_nhds (x := if weak i then (-1 : ℝ) else 1)).mul (tid.pow (e i + 1)))
  refine ((lim.sub_const (b i)).abs.eventually_lt_const (by simpa using hε)).and ?_
  rcases lt_trichotomy (b i) (L i ⬝ᵥ y) with h | h | h
  · simpa [originalAnswer, h, h.le] using lim.eventually_lt_const h
  · have hpos : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
    refine hpos.mono fun t ht => ?_
    cases hw : weak i <;> simp [originalAnswer, perturb, hw, h, pow_pos ht]
  · simpa [originalAnswer, h.not_ge, h.not_gt] using lim.eventually_const_lt h

/-- One common parameter works even for a finite family of offsets and test
points. In particular the ordering of the exponents need not depend on the input. -/
theorem eventually_perturb_family {α : Type*} [Finite α] (inj : Function.Injective e)
    (offsets : α → ι → ℝ) (points : α → D → ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ x,
      (∀ i, |perturb e weak (offsets x) t i - offsets x i| < ε ∧
        if originalAnswer weak L (offsets x) (points x) i then
          perturb e weak (offsets x) t i < L i ⬝ᵥ points x
        else L i ⬝ᵥ points x < perturb e weak (offsets x) t i) ∧
      ∀ I : Finset ι, LinearIndependent ℝ (fun i : I => L i) →
        ∀ p : Projection L (perturb e weak (offsets x) t) c I, p.OffSet := by
  refine eventually_all.mpr fun x =>
    (eventually_perturb_answers weak L (offsets x) (points x) e hε).and ?_
  exact (cofinite_perturb_offSet weak L (offsets x) c inj).filter_mono
    ((nhdsGT_le_nhdsNE 0).trans (nhdsNE_le_cofinite 0))

/-- Arbitrarily close generic offsets realizing the prescribed weak or strict
answers by strict inequalities, without choosing an enumeration in advance. -/
theorem exists_perturb {ε : ℝ} (hε : 0 < ε) :
    ∃ b' : ι → ℝ, (∀ i, |b' i - b i| < ε ∧
        if originalAnswer weak L b y i then b' i < L i ⬝ᵥ y else L i ⬝ᵥ y < b' i) ∧
      ∀ I : Finset ι, LinearIndependent ℝ (fun i : I => L i) →
        ∀ p : Projection L b' c I, p.OffSet := by
  obtain ⟨e, inj⟩ := Countable.exists_injective_nat ι
  obtain ⟨t, ht⟩ := (eventually_perturb_family weak L c inj (fun _ : Unit => b)
    (fun _ => y) hε).exists
  exact ⟨perturb e weak b t, ht ()⟩

end
end ThresholdCounting.ProjectionGuard
