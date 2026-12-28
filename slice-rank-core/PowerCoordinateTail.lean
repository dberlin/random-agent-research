module

public import PowerTensorMarginals
public import TensorDelete

/-! Original coordinate levels need not be a permutation of the marginal
levels in an adapted basis. Their positive tails and total mass contract. -/
@[expose] public section
noncomputable section
namespace SliceCore.TwoFlags
open Classical Module Finset Submodule

variable {F X J : Type*} [Field F] [Fintype X] {b : Basis J F (X → F)}
  {p : J → ℝ} {q : X → ℝ}

private theorem coord_span_le (h : ∀ x, CoordLevel b p x (q x)) {t : ℝ} (ht : 0 < t) :
    levelSpan F (Pi.basisFun F X) q t ≤ levelSpan F b p t := by
  apply span_le.mpr
  rintro _ ⟨x, hx, rfl⟩
  exact ((h x).mem_iff t ht).mpr hx

variable [Fintype J]

theorem CoordLevel.tail (h : ∀ x, CoordLevel b p x (q x)) {t : ℝ} (ht : 0 < t) :
    #{x | t ≤ q x} ≤ #{j | t ≤ p j} := by
  rw [← rank_basis_image (Pi.basisFun F X), ← rank_basis_image b]
  exact finrank_mono (coord_span_le h ht)

/-- Split the two nested systems of spans in a common basis. This makes
comparison pointwise without requiring the coordinate basis to be adapted. -/
theorem CoordLevel.sum_le (h : ∀ x, CoordLevel b p x (q x)) (hp : ∀ j, 0 ≤ p j) :
    ∑ x, q x ≤ ∑ j, p j := by
  obtain ⟨c, u, v, hu, hv⟩ := exists_common_transport b (Pi.basisFun F X) q b p
  rw [← hu.sum_eq (fun x => (h x).nonneg) (fun z => z) rfl (fun _ hz => hz.le),
    ← hv.sum_eq hp (fun z => z) rfl (fun _ hz => hz.le)]
  refine sum_le_sum fun j _ => ?_
  rcases (hu.nonneg j).eq_or_lt with eq | pos
  · exact eq.ge.trans (hv.nonneg j)
  exact hv.le_of_mem (coord_span_le h pos ((hu.mem_iff pos j).mpr le_rfl))

#print axioms CoordLevel.tail
#print axioms CoordLevel.sum_le
end SliceCore.TwoFlags

namespace SliceCore.TensorTransport.Power
open Classical Module Finset TwoFlags
open CoverEnergy (marginal marginal_nonneg)

variable {I F R : Type*} [Fintype I] [Field F] {X : I → Type*} [∀ i, Fintype (X i)]
  {a : ℝ} {ρ : I → ℝ} {b d : ∀ i, Basis (X i) F (X i → F)}
  {T : R → (∀ i, X i) → F} {w : ∀ i, X i → ℝ}

/-- In any prescribed adapted bases, realize the marginals by masses on
actual supported tuples. Original coordinate levels are measured in the
original flags, including the price change on a packed list axis. -/
theorem Optimum.adapted_coordinate_tails (opt : Optimum (PowerDual.s a) ρ T b w)
    (ha : 1 ≤ a) (hr : ∀ i, 0 < ρ i)
    (hd : ∀ i, Adapted (d i) (fun t : {t : ℝ // 0 < t} => levelSpan F (b i) (w i) t)) :
    let M := pathEnergy (PowerDual.s a) ρ w
    ∃ (v : ∀ i, X i → ℝ) (μ : FamilySupported d T → ℝ) (q : ∀ i, X i → ℝ),
      (∀ i, Transport (b i) (w i) (d i) (v i)) ∧ TupleMarginals a ρ Subtype.val v μ ∧
      M = ∑ e, μ e ∧ ∀ i,
        let p := fun j : X i => marginal (fun e : FamilySupported d T => edge e.val) μ ⟨i,j⟩
        (∀ x, CoordLevel (d i) p x (q i x)) ∧ (∑ x, q i x) ≤ M ∧
        ∀ t : ℝ, 0 < t →
          (∀ x, Pi.basisFun F (X i) x ∈ levelSpan F (b i) (w i) ((ρ i)⁻¹ ^ a * t ^ a) ↔
            t ≤ q i x) ∧ #{x | t ≤ q i x} ≤ #{j | t ≤ p j} ∧
          (#{x | t ≤ q i x} : ℝ) ≤ M / t := by
  obtain ⟨v, μ, tr, cert, mass⟩ := opt.adapted_marginals ha hr hd
  let p := fun i (j : X i) => marginal (fun e : FamilySupported d T => edge e.val) μ ⟨i,j⟩
  choose q hq using fun i x => exists_coordLevel (d i) (p i) x
  refine ⟨v, μ, q, tr, cert, mass, fun i => ?_⟩
  have bound : ∑ x, q i x ≤ pathEnergy (PowerDual.s a) ρ w :=
    (CoordLevel.sum_le (hq i) (fun j => marginal_nonneg
      (fun e : FamilySupported d T => edge e.val) cert.optimal.nonneg ⟨i,j⟩)).trans_eq
      ((cert.axis i).trans (cert.cost_eq_mass.trans mass.symm))
  refine ⟨hq i, bound, fun t ht => ⟨?_, CoordLevel.tail (hq i) ht, ?_⟩⟩
  · intro x
    have pos := mul_pos (Real.rpow_pos_of_pos (inv_pos.mpr (hr i)) a) (Real.rpow_pos_of_pos ht a)
    rw [← (tr i).span_eq _ pos, ← cert.flag ha hr i (d i) ht]
    exact (hq i x).mem_iff t ht
  · apply (le_div_iff₀ ht).mpr
    rw [← nsmul_eq_mul, ← sum_const]
    exact (sum_le_sum fun x hx => (mem_filter.mp hx).2).trans
      ((sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun x _ _ => (hq i x).nonneg)).trans bound)

#print axioms Optimum.adapted_coordinate_tails
end SliceCore.TensorTransport.Power
