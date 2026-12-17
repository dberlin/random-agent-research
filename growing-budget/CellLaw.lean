module

public import BernoulliLayers
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

@[expose] public section
noncomputable section
namespace GrowingBudget.Law
open Real Finset
variable {m r w : ℕ} {L : Lists m r w} (μ : Law L) (R : Finset (Fin r))

abbrev block (x : Input m) := μ.cell x (univ \ R)

theorem mem_block {x y : Input m} : y ∈ μ.block R x ↔ y ∈ μ.X ∧ L.SameWhite R x y := by
  classical
  simp [block,cell,Lists.SameWhite]

theorem block_self (z : ↥μ.X) : z.val ∈ μ.block R z :=
  (μ.mem_block R).mpr ⟨z.property,fun _ _ => rfl⟩

theorem block_eq {x y : Input m} (hy : y ∈ μ.block R x) : μ.block R x = μ.block R y := by
  have eq := ((μ.mem_block R).mp hy).2
  ext z
  rw [mem_block,mem_block]
  exact and_congr_right fun _ => ⟨fun h i hi => (eq i hi).symm.trans (h i hi),
    fun h i hi => (eq i hi).trans (h i hi)⟩

def high (γ : ℝ) (x : Input m) := μ.live.filter fun j => γ ≤ μ.minority (x,j) (univ \ R)

theorem high_eq {x y : Input m} (hy : y ∈ μ.block R x) (γ : ℝ) :
    μ.high R γ x = μ.high R γ y := by
  unfold high minority
  simp only [μ.block_eq R hy,block]

/-- Off the live set, keep the common fixed bit. -/
def marginal (z : ↥μ.X) (j : Fin m) (b : Bool) :=
  if j ∈ μ.live then (((μ.block R z).filter fun y => y j = b).card:ℝ) / (μ.block R z).card
  else if z.val j = b then 1 else 0

theorem marginal_sum (z : ↥μ.X) (j : Fin m) : μ.marginal R z j false + μ.marginal R z j true = 1 := by
  have he : 0 < ((μ.block R z).card:ℝ) :=
    Nat.cast_pos.mpr (card_pos.mpr ⟨z,μ.block_self R z⟩)
  by_cases hj : j ∈ μ.live
  · have e := card_filter_add_card_filter_not (s := μ.block R z) (fun y => y j = false)
    simp only [Bool.not_eq_false] at e
    simp only [marginal,hj,ite_true,← add_div,← Nat.cast_add,e,div_self he.ne']
  · cases hv : z.val j <;> simp [marginal,hj,hv]

def layer (γ : ℝ) (hγ : 0 ≤ γ) (z : ↥μ.X) : BernoulliLayer m where
  p := μ.marginal R z
  nonneg := by intro j b; unfold marginal; split <;> [positivity; split <;> norm_num]
  norm := μ.marginal_sum R z
  high := μ.high R γ z
  γ := γ
  pos := hγ
  both := by
    intro j hj b
    obtain ⟨hj,hmin⟩ := mem_filter.mp hj
    unfold marginal
    rw [ite_eq_left hj]
    apply hmin.trans
    unfold minority
    apply div_le_div_of_nonneg_right _ (by positivity)
    apply Nat.cast_le.mpr
    cases b
    · exact min_le_right _ _
    · exact min_le_left _ _

theorem conditional_product {x : Input m} (z : ↥μ.X) (hx : x ∈ μ.block R z) :
    ∏ j, μ.marginal R z j (x j) =
    ∏ j ∈ μ.live, ((((μ.block R x).filter fun y => y j = x j).card:ℝ) / (μ.block R x).card) := by
  rw [← μ.block_eq R hx]
  have hx' := ((μ.mem_block R).mp hx).1
  have he : ∏ j ∈ μ.live, μ.marginal R z j (x j) = ∏ j, μ.marginal R z j (x j) := by
    apply prod_subset (subset_univ _)
    intro j _ hj
    simp [marginal,hj,μ.fixed z z.property x hx' j hj]
  rw [← he]
  exact prod_congr rfl fun j hj => by simp [marginal,hj]

variable {γ : ℝ} (hγ : 0 ≤ γ)

/-- Represent the product reference as a mixture over all marked points.
Equal-label points occur exactly as many times as the size of their cell. -/
theorem reference_mixture (x : Input m) (hx : x ∈ μ.X) :
    μ.reference R x = ∑ z : ↥μ.X, if x ∈ μ.block R z then
      ∑ f, (μ.layer R γ hγ z).prob f x else 0 := by
  classical
  let q := ∏ j ∈ μ.live, ((((μ.block R x).filter fun y => y j = x j).card:ℝ) / (μ.block R x).card)
  have eq (z : ↥μ.X) : (if x ∈ μ.block R z then ∑ f, (μ.layer R γ hγ z).prob f x else 0) =
      if z.val ∈ μ.block R x then q else 0 := by
    have symm : x ∈ μ.block R z ↔ z.val ∈ μ.block R x := by
      rw [mem_block,mem_block]
      exact ⟨fun h => ⟨z.property,fun i hi => (h.2 i hi).symm⟩,fun h => ⟨hx,fun i hi => (h.2 i hi).symm⟩⟩
    by_cases hz : x ∈ μ.block R z
    · rw [ite_eq_left hz,ite_eq_left (symm.mp hz),BernoulliLayer.recover]
      exact μ.conditional_product R z hz
    · rw [ite_eq_right hz,ite_eq_right (symm.not.mp hz)]
  rw [sum_congr rfl (fun z _ => eq z)]
  change μ.reference R x = ∑ z ∈ μ.X.attach, if z.val ∈ μ.block R x then q else 0
  rw [Finset.sum_attach μ.X (fun z => if z ∈ μ.block R x then q else 0)]
  rw [← sum_filter]
  have e : μ.X.filter (fun z => z ∈ μ.block R x) = μ.block R x := by
    ext z; rw [mem_filter,mem_block]; tauto
  rw [e,sum_const,nsmul_eq_mul]
  rfl

theorem reference_mass : ∑ x ∈ μ.X, μ.reference R x ≤ (μ.X.card:ℝ) := by
  classical
  let B := μ.layer R 0 le_rfl
  rw [sum_congr rfl (μ.reference_mixture R (γ := 0) le_rfl),sum_comm]
  have e (z : ↥μ.X) : (∑ x ∈ μ.X, if x ∈ μ.block R z then ∑ f, (B z).prob f x else 0) ≤ 1 := by
    rw [← sum_filter]
    apply (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun x _ _ =>
      sum_nonneg (fun f _ => (B z).prob_nonneg f x))).trans
    rw [sum_comm]
    exact (B z).normalized.le
  exact (sum_le_sum fun z _ => e z).trans (by simp)

#print axioms reference_mixture
#print axioms reference_mass
end GrowingBudget.Law
