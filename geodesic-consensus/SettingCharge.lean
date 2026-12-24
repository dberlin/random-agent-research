module

public import SettingFlow

@[expose] public section
namespace GeodesicConsensus.Reference
open Finset Equiv Real Settings
open scoped Classical
noncomputable section

variable {I A : Type} [Fintype I] [DecidableEq I] [Fintype A] {S : Word I} {p : ℝ}

/-- Jensen only needs the start fibres which occur in the orbit. -/
theorem conditional_power (S : Word I) (g : Perm I → ℝ) (nn : ∀ σ, 0 ≤ g σ) (hp : 1 ≤ p) :
    Fintype.card (Perm I) * layerMean (ones S) (fun s => conditional S g s ^ p) ≤
      ∑ σ, g σ ^ p := by
  rw [← orbit_identity _ (rfl : ones S = _),← recover S (fun σ => g σ ^ p)]
  refine sum_le_sum fun τ _ => ?_
  have weights : ∀ σ ∈ univ, 0 ≤ given S (S ∘ τ) σ := by
    intros; unfold given; split <;> positivity
  have j := (convexOn_rpow hp).map_sum_le (p := g) weights (given_mass S τ) (fun σ _ => nn σ)
  simpa only [smul_eq_mul,conditional] using j

namespace Switch

omit [DecidableEq I] in
lemma price_nonneg (t : Switch S) (D : Menu I A) (σ : Perm I) : 0 ≤ t.settingPrice D σ := by
  unfold settingPrice VectorSplit.variation
  refine sum_nonneg fun z _ => mul_nonneg ?_ (abs_nonneg _)
  cases z with
  | none => norm_num [reference]
  | some a => exact div_nonneg (D.nn a) (by norm_num)

private lemma vertex_power (t : Switch S) (D : Menu I A) (hp : 1 ≤ p) (y : Word I) :
    (∑ σ ∈ atVertex t.Y y, t.settingPrice D σ ^ p) ≤
      ∑ _σ ∈ atVertex t.Y y, ((2*√D.H + 2*√p) / t.scale) ^ p := by
  rcases (atVertex t.Y y).eq_empty_or_nonempty with empty|⟨σ,hs⟩
  · simp [empty]
  let v := fun z (i : Sites y t.b) => Settings.density D.base (D.event y i) D.H z
  let g := fun x => VectorSplit.variation (reference D.base) v t.k x
  have fibre : (∑ τ ∈ atVertex t.Y y, t.settingPrice D τ ^ p) =
      (atVertex t.Y y).card * layerMean t.k (fun x => g x ^ p) := by
    refine Eq.trans ?_ (uniform_split S t.Y y t.b (fun x => g x ^ p))
    refine sum_congr rfl fun τ hτ => ?_
    unfold settingPrice; rw [(mem_filter.mp hτ).2]
  rw [fibre,sum_const,nsmul_eq_mul]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  have sz := t.size hs
  have lt : t.k < Fintype.card (Sites y t.b) := by rw [sz]; exact t.right
  have bound := variation_moment (show 0 < t.k from t.left) lt D.base D.nn D.unit
    (fun i : Sites y t.b => D.event y i) D.width hp
  unfold VectorSplit.smaller at bound
  rw [sz] at bound
  have pos : 0 < p := by linarith
  have nn : 0 ≤ layerMean t.k (fun x => g x ^ p) := by
    unfold layerMean
    refine div_nonneg (sum_nonneg fun x _ => rpow_nonneg ?_ _) (Nat.cast_nonneg _)
    refine sum_nonneg fun z _ => mul_nonneg ?_ (abs_nonneg _)
    cases z with
    | none => norm_num [reference]
    | some a => exact div_nonneg (D.nn a) (by norm_num)
  have out := rpow_le_rpow (rpow_nonneg nn _) bound pos.le
  rwa [← rpow_mul nn,one_div_mul_cancel pos.ne',rpow_one] at out

/-- The coupling charge is averaged at fixed start, but the split estimate is
applied at fixed vertex, where the menu does not depend on the original word. -/
theorem setting_moment (t : Switch S) (D : Menu I A) (hp : 1 ≤ p) :
    (layerMean (ones S) (fun s => (∑ x, ∑ u, t.settingEdge D s x u * mismatch x u) ^ p)) ^
      (1/p) ≤ (2*√D.H + 2*√p) / t.scale := by
  simp_rw [fun s => (t.setting_coupling D s).2.2.2.2]
  have b := sum_le_sum (s := univ) fun y _ => t.vertex_power D hp y
  unfold atVertex at b
  rw [sum_fiberwise,sum_fiberwise,sum_const,card_univ,nsmul_eq_mul] at b
  have pos : (0 : ℝ) < Fintype.card (Perm I) := by positivity
  have h := (mul_le_mul_iff_right₀ pos).mp ((conditional_power S _ (t.price_nonneg D) hp).trans b)
  have nn : 0 ≤ layerMean (ones S) (fun s => conditional S (t.settingPrice D) s ^ p) := by
    unfold layerMean
    refine div_nonneg (sum_nonneg fun s _ => rpow_nonneg ?_ _) (Nat.cast_nonneg _)
    refine sum_nonneg fun σ _ => mul_nonneg ?_ (t.price_nonneg D σ)
    unfold given; split <;> positivity
  have pp : 0 < p := by linarith
  have out := rpow_le_rpow nn h (show 0 ≤ 1/p by positivity)
  have cost : 0 ≤ (2*√D.H + 2*√p) / t.scale := div_nonneg (by positivity) t.scale_pos.le
  rwa [← rpow_mul cost,mul_one_div_cancel pp.ne',rpow_one] at out

end Switch
end
end GeodesicConsensus.Reference
