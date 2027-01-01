module

public import FaceRestrictedSmall
public import FacePositiveRows

@[expose] public section
noncomputable section
namespace PachSelection.FacetWeights
open Finset Orthant GramLift
variable {n q : ℕ} (F : FacetWeights n)
local notation "ι" => Fin (n+2)

lemma nonnegative_row_bound (hr : F.PositiveRows q) (hp : ∀ i j, i ≠ j → 0 ≤ F.x i j)
    {I : Finset ι} (hi : I.card = q) (i : ι) (h : i ∈ I) :
    (∑ j ∈ I, |F.signedEntry i j|) ≤ 1/2000 := by
  have h₁ := hr i (I.erase i) (notMem_erase _ _) (by rw [card_erase_add_one h,hi])
  rw [← sum_erase_add _ _ h,show F.signedEntry i i = 0 by simp [signedEntry],abs_zero,add_zero]
  refine le_trans (sum_le_sum (fun j hj => ?_)) h₁
  have hij := (ne_of_mem_erase hj).symm
  rw [signedEntry,ite_eq_right hij,abs_of_nonneg (hp i j hij)]
  exact le_max_right _ _

lemma local_small_trial {m Z : ℝ} (hw : ∀ i, F.w i ≤ m) (hq : 4 ≤ q) (hqn : q ≤ n)
    (he : (q:ℝ)*m ≤ 0.001) {I : Finset ι} (hi : I.card = q) (hz : 0 < Z) (hs : Z/8 ≤ F.S I)
    (hy : (∑ i ∈ I, |F.y i|) ≤ 3*Z)
    (hv : ∀ v : ι → ℝ, (∀ i ∈ I, v i = 1 ∨ v i = -1) → F.signValue (1+5*(q*m)) I v ≤ 4*Z)
    (hr : ∀ i ∈ I, (∑ j ∈ I, |F.signedEntry i j|) ≤ 0.0012) :
    trial (block I (regular n)) 1 < trial (block I F.covariance) 1 := by
  have hh := F.small_weight_savings hw hq he hi hz hy hv (by
    intro v; rw [neg_mul]; exact (abs_le.mp (F.row_to_rayleigh hr v)).1)
  refine F.small_trial (by omega) (by omega) ?_ hz hs hh ?_
  · have hsn := (F.small_area_bounds hw hq he).2.1
    rw [hi]
    linarith only [mul_le_mul_of_nonneg_left hsn (Nat.cast_nonneg q),he,
      show 0 ≤ s n by unfold s; positivity]
  · intro v
    exact (abs_le.mp (F.row_to_rayleigh hr v)).2.trans
      (mul_le_mul_of_nonneg_right (by norm_num) (by positivity))

end PachSelection.FacetWeights

namespace PachSelection.FacetSimplex
open FacetWeights Real
variable {n q : ℕ} (T : FacetSimplex n)

/-- The large-cost estimate and the small-row section witness together
cover every nonobtuse simplex in the explicit quadratic range. -/
theorem nonobtuse_quadratic (hq : 4 ≤ q) (hqn : q ≤ n) (hk : 4000*q^2 ≤ n+1)
    (hd : ∀ i j, i ≠ j → T.dihedral i j ≤ π/2) {r : ℝ} (hr : IsLeast (T.faceAngles q) r) :
    r ≤ benchmark hqn ∧ (r = benchmark hqn ↔ T.Regular) := by
  have he := (T.minimum_isLeast hqn).unique hr
  by_cases h : T.Regular
  · have h' := he.symm.trans (T.minimum_regular hqn h)
    exact ⟨h'.le,⟨fun _ => h,fun _ => h'⟩⟩
  suffices hs : r < benchmark hqn from ⟨hs.le,⟨fun e => (hs.ne e).elim,fun e => (h e).elim⟩⟩
  by_cases hp : T.weights.PositiveRows q
  · have hw := T.weights.positive_rows_area hq hqn hp
    have hq' : (0:ℝ) < q := by exact_mod_cast (by omega : 0 < q)
    let m := 0.001/(q:ℝ)
    have hm (i) : T.weights.w i ≤ m := (le_div_iff₀ hq').mpr (by rw [mul_comm]; exact hw i)
    have hε : (q:ℝ)*m ≤ 0.001 := le_of_eq (mul_div_cancel₀ _ hq'.ne')
    obtain ⟨I,Z,hi,hz,hS,hy,hv⟩ := T.weights.small_weight_selector hm hq hε (T.nonflat h)
    have h₀ (i j) (hij : i ≠ j) : 0 ≤ T.weights.x i j :=
      neg_nonneg.mpr ((T.dihedral_nonobtuse i j).mp (hd i j hij))
    have ht := T.weights.local_small_trial hm hq hqn hε hi hz hS hy hv (fun i hi' =>
      (T.weights.nonnegative_row_bound hp h₀ hi i hi').trans (by norm_num))
    rw [← he,benchmark_eq hqn hi]
    exact (T.minimum_le hqn hi).trans_lt (T.angle_of_trial (by omega) (by omega)
      (fun _ => zero_lt_one) ht)
  exact (T.nonobtuse_row_failure hqn hk hd hp hr).1

end PachSelection.FacetSimplex
