module

public import LogTruncation

@[expose] public section
noncomputable section
namespace PachSelection.LogLift
open ApexSlope.Bary MeasureTheory Metric Finset
abbrev Fiber (n : ℕ) := EuclideanSpace ℝ (Fin n)
variable {k : ℕ} {K L T : Set (Chart k)}

def body (K : Set (Chart k)) (n : ℕ) : Set (Chart k × Fiber n) :=
  {p | p.1 ∈ K ∧ p.1 ∈ closedBall 0 (n:ℝ) ∧ ‖p.2‖ ≤ height n p.1}

lemma body_compact (h : IsClosed K) (n : ℕ) : IsCompact (body K n) := by
  let B := closedBall (0:Chart k) (n:ℝ)
  have c : IsCompact B := isCompact_closedBall _ _
  obtain ⟨x,_,hx⟩ := c.exists_isMaxOn (show B.Nonempty from ⟨0,mem_closedBall_self (Nat.cast_nonneg n)⟩)
    (height_continuous n).continuousOn
  apply (c.prod (isCompact_closedBall (0:Fiber n) (height n x))).of_isClosed_subset
  · exact (h.preimage continuous_fst).inter
      ((isClosed_closedBall.preimage continuous_fst).inter
        (isClosed_le continuous_snd.norm ((height_continuous n).comp continuous_fst)))
  intro p hp
  refine ⟨hp.2.1,?_⟩
  rw [mem_closedBall,dist_zero_right]
  exact hp.2.2.trans (hx hp.2.1)

lemma height_mix {a b : ℝ} (hab : a+b=1) (n : ℕ) (x y : Chart k) :
    height n (a • x+b • y) = a*height n x+b*height n y := by
  simp only [height,Pi.add_apply,Pi.smul_apply,smul_eq_mul,sum_add_distrib,← mul_sum]
  linear_combination -hab

lemma body_mix {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a+b=1)
    (sub : ∀ x ∈ K, ∀ y ∈ L, a • x+b • y ∈ T) (n : ℕ) :
    ∀ x ∈ body K n, ∀ y ∈ body L n, a • x+b • y ∈ body T n := by
  intro x hx y hy
  refine ⟨sub _ hx.1 _ hy.1,convex_closedBall _ _ hx.2.1 hy.2.1 ha hb hab,?_⟩
  change ‖a • x.2+b • y.2‖ ≤ height n (a • x.1+b • y.1)
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg ha,abs_of_nonneg hb,
    height_mix hab]
  exact add_le_add (mul_le_mul_of_nonneg_left hx.2.2 ha) (mul_le_mul_of_nonneg_left hy.2.2 hb)

lemma body_convex (h : Convex ℝ K) (n : ℕ) : Convex ℝ (body K n) := by
  intro x hx y hy a b ha hb hab
  exact body_mix ha hb hab (fun _ h₁ _ h₂ => h h₁ h₂ ha hb hab) n x hx y hy

end PachSelection.LogLift
