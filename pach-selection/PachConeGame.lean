module

public import PachUpperBasis
public import PachUpperSupport

@[expose] public section
noncomputable section
namespace PachSelection
open MeasureTheory Finset Matrix
variable {k : ℕ}
local notation "ι" => Fin (k+1)

/-- The outer player chooses a separate compactly supported absolutely
continuous probability law in every color. -/
structure CompactColor (k : ℕ) where
  μ : Measure (PachPoint k)
  prob : IsProbabilityMeasure μ
  ac : μ ≪ volume
  compact : ∃ K : Set (PachPoint k), IsCompact K ∧ μ Kᶜ = 0

instance (C : CompactColor k) : IsProbabilityMeasure C.μ := C.prob

/-- One nondegenerate auxiliary simplex, with labeled vertices, and one
common translation. There is no ball restriction on the cones. -/
structure ConeFamily (k : ℕ) where
  x : Fin (k+1) → PachPoint k
  p : PachPoint k
  nondegenerate : (ballAugment x).det ≠ 0

namespace ConeFamily
variable (D : ConeFamily k)

def cone (i : ι) := {z : PachPoint k | ∃ t : ι → ℝ, (∀ j, 0 ≤ t j) ∧
  z = D.p + ∑ j, t j • (D.x j-D.x i)}

/-- Closed cones already suffice. A separating functional would be
strictly smaller on all representatives than at the apex, which fails
at the minimizing auxiliary vertex. -/
theorem rainbow (y : ι → PachPoint k) (hy : ∀ i, y i ∈ D.cone i) :
    D.p ∈ convexHull ℝ (Set.range y) := by
  by_contra h
  obtain ⟨f,a,hs,hp⟩ := geometric_hahn_banach_closed_point (convex_convexHull ℝ _)
    ((Set.finite_range y).isClosed_convexHull ℝ) h
  obtain ⟨i,_,hi⟩ := exists_min_image univ (fun j => f (D.x j)) univ_nonempty
  obtain ⟨t,ht,he⟩ := hy i
  have hlt := (hs (y i) (subset_convexHull ℝ _ (Set.mem_range_self i))).trans hp
  rw [he,map_add,map_sum] at hlt
  apply hlt.not_ge
  apply le_add_of_nonneg_right
  apply sum_nonneg
  intro j hj
  rw [map_smul,smul_eq_mul,map_sub]
  exact mul_nonneg (ht j) (sub_nonneg.mpr (hi j hj))

/-- Canonical simplex, used to see the inner supremum has an index
independently of any positive selection lower bound. -/
def standard (k : ℕ) : ConeFamily k where
  p := 0
  x i := WithLp.toLp 2 fun j : Fin k => if i = j.succ then (1:ℝ) else 0
  nondegenerate := by
    intro he
    obtain ⟨w,hw,h⟩ := exists_vecMul_eq_zero_iff.mpr he
    rw [vecMul_eq_sum] at h
    have hsum : ∑ i, w i = 0 := by simpa using congrFun h 0
    have hs (j : Fin k) : w j.succ = 0 := by
      simpa [mul_ite] using congrFun h j.succ
    apply hw
    funext i
    cases i using Fin.cases with
    | zero => simpa [Fin.sum_univ_succ,hs] using hsum
    | succ j => exact hs j

def payoff (C : ι → CompactColor k) := univ.inf' univ_nonempty fun i => (C i).μ.real (D.cone i)

lemma le_payoff (C : ι → CompactColor k) {b : ℝ} (h : ∀ i, b ≤ (C i).μ.real (D.cone i)) :
    b ≤ D.payoff C := by
  rw [payoff,Finset.le_inf'_iff]
  exact fun i _ => h i

lemma payoff_le (C : ι → CompactColor k) (i : ι) : D.payoff C ≤ (C i).μ.real (D.cone i) :=
  Finset.inf'_le _ (mem_univ i)

lemma payoff_le_one (C : ι → CompactColor k) : D.payoff C ≤ 1 := by
  refine (D.payoff_le C 0).trans ?_
  exact (measureReal_mono (μ := (C 0).μ) (Set.subset_univ (D.cone 0))).trans_eq probReal_univ

end ConeFamily

/-- The order of choices in the translated-cone minimax expression. -/
def coneResponse (C : ι → CompactColor k) := ⨆ D : ConeFamily k, D.payoff C

def coneMinimax (k : ℕ) := ⨅ C : Fin (k+1) → CompactColor k, coneResponse C

lemma ConeFamily.le_response (D : ConeFamily k) (C : ι → CompactColor k) : D.payoff C ≤ coneResponse C :=
  le_ciSup (f := fun E : ConeFamily k => E.payoff C) ⟨1,by rintro _ ⟨E,rfl⟩; exact E.payoff_le_one C⟩ D

lemma coneResponse_nonneg (C : ι → CompactColor k) : 0 ≤ coneResponse C :=
  ((ConeFamily.standard k).le_payoff C (fun _ => measureReal_nonneg)).trans ((ConeFamily.standard k).le_response C)

lemma coneMinimax_le (C : ι → CompactColor k) : coneMinimax k ≤ coneResponse C :=
  ciInf_le (f := coneResponse) ⟨0,by rintro _ ⟨C,rfl⟩; exact coneResponse_nonneg C⟩ C

end PachSelection
