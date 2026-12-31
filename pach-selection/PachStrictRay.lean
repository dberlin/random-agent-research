module

public import PachBodyChart
public import PachFinite

@[expose] public section
noncomputable section
namespace PachSelection
open Matrix Finset Filter Topology
variable {k : ℕ}
namespace StrictRay

def lift (y : PachPoint k) : Fin (k+1) → ℝ := Fin.cons 1 (fun j : Fin k => y j)

def project (r : Fin (k+1) → ℝ) : PachPoint k :=
  WithLp.toLp 2 (fun j => (r 0)⁻¹*r j.succ)

lemma continuous_lift : Continuous (lift (k := k)) := by
  apply continuous_pi
  intro j
  cases j using Fin.cases with
  | zero => exact continuous_const
  | succ i => exact PiLp.continuous_apply 2 (fun _ : Fin k => ℝ) i

lemma height {x : Fin (k+1) → PachPoint k} {r w : Fin (k+1) → ℝ}
    (he : w ᵥ* ballAugment x = r) : ∑ i, w i = r 0 := by
  simpa [vecMul_eq_sum,Finset.sum_apply] using congrFun he 0

lemma mem_hull {x : Fin (k+1) → PachPoint k} {y : PachPoint k} {w : Fin (k+1) → ℝ}
    (hw : ∀ i, 0 < w i) (he : w ᵥ* ballAugment x = lift y) :
    y ∈ convexHull ℝ (Set.range x) := by
  have hs : ∑ i, w i = 1 := height he
  have hy : ∑ i, w i • x i = y := by
    ext j
    simpa [vecMul_eq_sum,Finset.sum_apply,WithLp.ofLp_sum,lift] using congrFun he j.succ
  rw [← hy]
  exact (convex_convexHull ℝ _).sum_mem (fun i _ => (hw i).le) hs
    (fun i _ => subset_convexHull ℝ _ (Set.mem_range_self i))

/-- Strict coefficients are stable as the affine point varies, because
its barycentric coordinates are obtained by a fixed invertible matrix. -/
theorem interior_of_ray {x : Fin (k+1) → PachPoint k} (hx : AffineIndependent ℝ x)
    {r w : Fin (k+1) → ℝ} (hw : ∀ i, 0 < w i) (he : w ᵥ* ballAugment x = r) :
    project r ∈ interior (convexHull ℝ (Set.range x)) := by
  have hd := isUnit_iff_ne_zero.mpr (BodyCone.augmented_ne x hx)
  have hr : 0 < r 0 := (sum_pos (fun i _ => hw i) univ_nonempty).trans_eq (height he)
  have hl : lift (project r) = (r 0)⁻¹ • r := by
    funext j
    cases j using Fin.cases with
    | zero => exact (inv_mul_cancel₀ hr.ne').symm
    | succ i => rfl
  let f (y : PachPoint k) := lift y ᵥ* (ballAugment x)⁻¹
  have hf : f (project r) = (r 0)⁻¹ • w := by
    unfold f
    rw [hl,smul_vecMul,← he,vecMul_vecMul,mul_nonsing_inv _ hd,vecMul_one]
  have hpos (i : Fin (k+1)) : ∀ᶠ y in 𝓝 (project r), 0 < f y i := by
    have hc : Continuous (fun y => f y i) := by
      unfold f vecMul dotProduct
      exact continuous_finsetSum _ (fun a _ => ((continuous_apply a).comp continuous_lift).mul
        continuous_const)
    have hi : 0 < f (project r) i := by rw [hf]; exact mul_pos (inv_pos.mpr hr) (hw i)
    exact hc.continuousAt.eventually (Ioi_mem_nhds hi)
  rw [mem_interior_iff_mem_nhds]
  filter_upwards [eventually_all.mpr hpos] with y hy
  apply mem_hull hy
  unfold f
  rw [vecMul_vecMul,nonsing_inv_mul _ hd,vecMul_one]

end StrictRay

/-- The same selected indices and common point satisfy ordinary closed
containment, upgraded to interior containment for independent inputs. -/
def WeightedSelection (k : ℕ) (c : ℝ) : Prop :=
  ∀ (η : Fin (k+1) → Type) [∀ i, Fintype (η i)] [∀ i, Nonempty (η i)]
    (P : ∀ i, η i → ℝ), (∀ i j, 0 < P i j) → (∀ i, ∑ j, P i j = 1) →
    ∀ x : ∀ i, η i → PachPoint k,
      ∃ (T : ∀ i, Finset (η i)) (z : PachPoint k), (∀ i, c ≤ ∑ j ∈ T i, P i j) ∧
        ∀ J : ∀ i, η i, (∀ i, J i ∈ T i) →
          z ∈ convexHull ℝ (Set.range fun i => x i (J i)) ∧
          ((∀ K : ∀ i, η i, AffineIndependent ℝ (fun i => x i (K i))) →
            z ∈ interior (convexHull ℝ (Set.range fun i => x i (J i))))

theorem WeightedRays.selection {c : ℝ} (h : WeightedRays k c) (hc : 0 < c) : WeightedSelection k c := by
  classical
  intro η _ _ P hp hs x
  by_cases ha : ∀ K : ∀ i, η i, AffineIndependent ℝ (fun i => x i (K i))
  · let V := fun i j => StrictRay.lift (x i j)
    obtain ⟨T,hT,r,hr⟩ := h η P hp hs V (fun J => BodyCone.augmented_ne _ (ha J))
    refine ⟨T,StrictRay.project r,hT,fun J hJ => ?_⟩
    obtain ⟨w,hw,he⟩ := hr J hJ
    have hi := StrictRay.interior_of_ray (r := r) (ha J) hw he
    exact ⟨interior_subset hi,fun _ => hi⟩
  obtain ⟨T,z,hT,hz⟩ := h.weighted hc η P hp hs x
  exact ⟨T,z,hT,fun J hJ => ⟨hz J hJ,fun h' => (ha h').elim⟩⟩

end PachSelection
