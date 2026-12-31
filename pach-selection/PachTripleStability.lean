module

public import PachTripleMass
public import PachLocalTheorem

@[expose] public section
noncomputable section
namespace PachSelection.FacetWeights
open Finset Orthant Real
variable {n : ℕ} (F : FacetWeights n)
local notation "ι" => Fin (n+2)

lemma deficient_pair (i j : ι) : 1 ≤ ((n:ℝ)+2)*(F.w i+F.w j) + ((n:ℝ)+2)^2*F.d i*F.d j := by
  let N := (n:ℝ)+2
  have hN : 0 < N := by unfold N; positivity
  have he (p : ι) : 1-N*F.w p ≤ N*F.d p := by
    rcases le_total (1/N) (F.w p) with h|h
    · rw [div_le_iff₀ hN] at h
      linarith only [h,mul_nonneg hN.le (F.d_nonneg p)]
    have h₁ : -F.y p ≤ F.d p := le_max_right _ _
    unfold y at h₁
    have h₂ : 1/N-F.w p ≤ F.d p := by
      change -((1+s n)*(F.w p-1/N)) ≤ _ at h₁
      linarith only [h₁,mul_nonneg (show 0 ≤ s n by unfold s; positivity) (sub_nonneg.mpr h)]
    have h₃ := mul_le_mul_of_nonneg_left h₂ hN.le
    rwa [mul_sub,mul_div_cancel₀ _ hN.ne'] at h₃
  change 1 ≤ N*(F.w i+F.w j)+N^2*F.d i*F.d j
  have h₁ := mul_nonneg hN.le (F.pos i).le
  have h₂ := mul_nonneg hN.le (F.pos j).le
  have h₃ := mul_nonneg (mul_nonneg (sq_nonneg N) (F.d_nonneg i)) (F.d_nonneg j)
  rcases le_total 1 (N*F.w j) with h|h
  · linarith
  linarith only [mul_le_mul (he i) (he j) (sub_nonneg.mpr h) (mul_nonneg hN.le (F.d_nonneg i)),
    mul_nonneg h₁ h₂]

/-- A rank-one error accounts for pairs of very light weights. Its Frobenius
norm is controlled by the sum of squares of the vertex deficits. -/
lemma distance_from_mass (hh : ∀ i j, |F.H i j| ≤ 2) :
    F.distance ≤ 4*((n:ℝ)+2)*F.defectMass + 8*((n:ℝ)+2)^2*F.U := by
  let N := (n:ℝ)+2
  let a (i j : ι) := N*(F.w i+F.w j)*|F.H i j|
  let b (i j : ι) := 2*N^2*F.d i*F.d j
  have hn : 0 < N := by unfold N; positivity
  have ha (i j : ι) : 0 ≤ a i j := mul_nonneg (mul_nonneg hn.le
    (add_nonneg (F.pos i).le (F.pos j).le)) (abs_nonneg _)
  have hpt (i j : ι) : (F.H i j)^2 ≤ 2*(a i j)^2+2*(b i j)^2 := by
    have h : |F.H i j| ≤ a i j + b i j := by
      unfold a b N
      linarith only [mul_le_mul_of_nonneg_right (F.deficient_pair i j) (abs_nonneg (F.H i j)),
        mul_le_mul_of_nonneg_left (hh i j) (mul_nonneg (mul_nonneg (sq_nonneg ((n:ℝ)+2))
          (F.d_nonneg i)) (F.d_nonneg j))]
    linarith only [pow_le_pow_left₀ (abs_nonneg _) h 2,sq_abs (F.H i j),sq_nonneg (a i j-b i j)]
  let D := ∑ i, ∑ j, a i j
  have hD : 0 ≤ D := sum_nonneg fun _ _ => sum_nonneg fun _ _ => ha _ _
  have ha₂ : ∑ i, ∑ j, (a i j)^2 ≤ D^2 := by
    have hm (i j : ι) : a i j ≤ D :=
      (single_le_sum (f := a i) (fun _ _ => ha _ _) (mem_univ j)).trans
        (single_le_sum (f := fun i => ∑ j, a i j) (fun _ _ => sum_nonneg fun _ _ => ha _ _) (mem_univ i))
    have h := sum_le_sum (s := univ) fun i _ => sum_le_sum (s := univ) fun j _ =>
      mul_le_mul_of_nonneg_left (hm i j) (ha i j)
    simp only [← sum_mul] at h
    simpa only [sq,D] using h
  have hb₂ : ∑ i, ∑ j, (b i j)^2 ≤ (4*N^2*F.U)^2 := by
    have he (i j : ι) : (b i j)^2 = (2*N^2)^2*(F.d i)^2*(F.d j)^2 := by unfold b; ring
    simp only [he,← mul_sum,← sum_mul]
    have h := pow_le_pow_left₀ (sum_nonneg (fun i _ => sq_nonneg (F.d i))) F.deficit_square 2
    linarith only [mul_le_mul_of_nonneg_left h (show 0 ≤ (2*N^2)^2 by positivity)]
  have hsum := sum_le_sum (s := univ) fun i _ => sum_le_sum (s := univ) fun j _ => hpt i j
  simp only [sum_add_distrib,← mul_sum] at hsum
  have hU := F.U_nonneg
  have H : F.distance ≤ 2*D+2*(4*N^2*F.U) := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [distance,frobenius_sq]
    linarith only [hsum,ha₂,hb₂,sq_nonneg D,sq_nonneg (4*N^2*F.U),
      mul_nonneg hD (show 0 ≤ 4*N^2*F.U by positivity)]
  have hD' : D = 2*N*F.defectMass := by
    have he : (∑ i, ∑ j, F.w i*|F.H i j|) = F.defectMass := by
      rw [sum_comm]
      exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [F.H_symm j i]
    unfold D a
    simp only [mul_assoc,← mul_sum]
    simp only [add_mul,sum_add_distrib,he]
    unfold defectMass
    ring
  rw [hD'] at H
  change F.distance ≤ 4*N*F.defectMass + 8*N^2*F.U
  linarith only [H]

end PachSelection.FacetWeights

namespace PachSelection.FacetSimplex
open Real FacetWeights Orthant
variable {n : ℕ} (T : FacetSimplex n)

/-- Theorem 11, global stability with the stated `744π N²` denominator. -/
theorem triple_stability (hP : Plackett (Fin (n+2))) (hn : 3 ≤ n) :
    tripleSlack n ^ 2 / (744*π*((n:ℝ)+2)^2) * T.weights.distance ≤
      benchmark hn - T.minimumAngle hn := by
  have hh (i j : Fin (n+2)) : |T.weights.H i j| ≤ 2 := by
    by_cases hij : i = j
    · rw [H,ite_eq_left hij,abs_zero]; norm_num
    have hs : s n ≤ 1 := by unfold s; rw [div_le_one (by positivity)]; simp
    obtain ⟨h₁,h₂⟩ := T.normal_range (by omega) hij
    rw [H,ite_eq_right hij,abs_le]
    constructor <;> linarith [show 0 ≤ s n by unfold s; positivity]
  obtain ⟨he,hu⟩ := T.triple_excess hP hn
  have hmass := T.weights.defectMass_bound hn he hu (T.all_edges hP hn)
  have hU : tripleSlack n^2*T.weights.U ≤ 4*T.tripleDeficit hn := by
    have hL : tripleSlack n ≤ 1 := by unfold tripleSlack; exact sub_le_self _ (by positivity)
    linarith only [hu,mul_le_mul_of_nonneg_right hL
      (mul_nonneg (tripleSlack_pos hn).le T.weights.U_nonneg)]
  have h : tripleSlack n^2*T.weights.distance ≤ 186*((n:ℝ)+2)^2*T.tripleDeficit hn := by
    linarith only [mul_le_mul_of_nonneg_left (T.weights.distance_from_mass hh) (sq_nonneg (tripleSlack n)),
      mul_le_mul_of_nonneg_left hmass (show 0 ≤ (n:ℝ)+2 by positivity),
      mul_le_mul_of_nonneg_left hU (sq_nonneg ((n:ℝ)+2)),mul_nonneg (sq_nonneg ((n:ℝ)+2)) he]
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  unfold tripleDeficit at h
  linarith only [h]

end PachSelection.FacetSimplex
