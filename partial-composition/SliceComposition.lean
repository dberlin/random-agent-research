module
public import SliceEdges
public import SliceLaws
public import SliceVariance
public import SliceAmplify
@[expose] public section
namespace PartialComposition.Unbounded
open Finset SliceEdge
open scoped Classical
noncomputable section

variable {κ : Type} [Fintype κ] {m : ℕ}

/-- A linear majorant for the endpoint norm on the entire range of either mass. -/
private theorem endpoint_bound {M L a : ℝ} (hm : 0 < M) (hl : 0 ≤ L)
    (hr : L ≤ 2 * Real.sqrt (6*M)) (hv : a^2 ≤ M^2 + M * (L^2-1)) :
    a ≤ M + Real.sqrt (6*M) * L / 3 := by
  have hs := Real.sq_sqrt (show 0 ≤ 6*M by positivity)
  have h : a^2 ≤ (M + Real.sqrt (6*M) * L / 3)^2 := by
    nlinarith only [hv, hm, congrArg (· * L^2) hs,
      mul_nonneg (mul_nonneg hm.le hl) (sub_nonneg.mpr hr)]
  exact le_of_sq_le_sq h (by positivity)

private theorem slice_lower (hm : 1 ≤ m) (g : Promise (Cube κ)) :
    udeg (ordinary κ) g (1 / Real.sqrt (6*m)) ≤
      udeg (blocks fun _ : Fin (2*m-1) => κ) (composition (slice (2*m-1)) fun _ => g) (1/3) := by
  by_contra! h
  have mp : (0:ℝ) < m := by exact_mod_cast hm
  let r := Real.sqrt (6*(m:ℝ))
  have rp : 0 < r := by unfold r; positivity
  obtain ⟨μ,v,L,nn,mass,supp,ln,mean,mom,small,orth⟩ := slice_laws g (by positivity) h
  rw [one_div, inv_mul_lt_iff₀ rp, mul_comm r] at small
  obtain ⟨P,hP,good⟩ := udeg_spec (blocks fun _ : Fin (2*m-1) => κ)
    (composition (slice (2*m-1)) fun _ => g) (show (0:ℝ) ≤ 1/3 by norm_num)
  let err (b : Bool) := ((m:ℝ) + r * L b / 3) / 3
  have point (b : Bool) (z : Cube (Fin (2*m-1))) (hz : z ∈ layer (2*m-1) b) :
      |(∑ i ∈ majority z b, score μ v P z i) - (m:ℝ) * sgn b| ≤ err b := by
    let S := majority z b
    let V (x : Fin (2*m-1) → Cube κ) := ∑ i ∈ S, v (z i) (x i)
    have hs : S.card = m := count hm hz
    have hv := slice_variance S (fun i => μ (z i)) (fun i => v (z i)) (L := L b)
      (fun i => nn _) (fun i => mass _) (fun i => mean _) (fun i hi => by
        rw [show z i = b from (mem_filter.mp hi).2]; exact mom b)
    rw [hs] at hv
    have hl : L b ≤ 2 * r := by cases b <;> linarith [ln true, ln false]
    have norm : (∑ x, density μ z x * |V x|) ≤ (m:ℝ) + r * L b / 3 :=
      endpoint_bound mp (ln b) hl hv
    have linear (Q : (Fin (2*m-1) → Cube κ) → ℝ) :
        (∑ i ∈ S, score μ v Q z i) = ∑ x, density μ z x * V x * Q x := by
      simp only [score, V, mul_sum, sum_mul]; rw [sum_comm]
    have one : (∑ x, density μ z x * V x) = (m:ℝ) := by
      simpa only [score_one μ v mass mean, sum_const, nsmul_eq_mul, hs, mul_one] using
        (linear (fun _ => 1)).symm
    rw [linear P, ← one, sum_mul, ← sum_sub_distrib]
    refine (abs_sum_le_sum_abs ..).trans ?_
    refine le_trans (b := ∑ x, density μ z x * |V x| * (1/3)) (sum_le_sum ?_) ?_
    · intro x _
      rw [← mul_sub]
      by_cases hd : density μ z x = 0
      · simp [hd]
      have c : complete (fun _ : Fin (2*m-1) => g) x z := fun i =>
        supp _ _ (fun hi => hd (prod_eq_zero (mem_univ i) hi))
      have e : composition (slice (2*m-1)) (fun _ => g) x = some b := by
        have t : ∃ y, complete (fun _ : Fin (2*m-1) => g) x y := ⟨z,c⟩
        have eq : t.choose = z := funext fun i => Option.some.inj ((t.choose_spec i).symm.trans (c i))
        rw [composition, dite_eq_left t, eq]; exact legal hz
      have dn : 0 ≤ density μ z x := prod_nonneg fun i _ => nn _ _
      rw [abs_mul, abs_mul, abs_of_nonneg dn]
      exact mul_le_mul_of_nonneg_left (good x b e) (by positivity)
    · rw [← sum_mul, mul_one_div]; exact div_le_div_of_nonneg_right norm (by norm_num)
  let total (b : Bool) := ∑ z ∈ layer (2*m-1) b, ∑ i ∈ majority z b, score μ v P z i
  have bound (b : Bool) : |total b - (layer (2*m-1) b).card * ((m:ℝ) * sgn b)| ≤
      (layer (2*m-1) b).card * err b := by
    unfold total
    have c (y : ℝ) : ((layer (2*m-1) b).card : ℝ) * y = ∑ _z ∈ layer (2*m-1) b, y := by
      rw [sum_const, nsmul_eq_mul]
    rw [c, c (err b), ← sum_sub_distrib]
    exact (abs_sum_le_sum_abs ..).trans (sum_le_sum (point b))
  have eq : total true = total false := balance (score μ v P) (score_flip μ v orth hP)
  obtain ⟨pos,same⟩ := layer_size hm
  have a := (abs_le.mp (bound true)).1
  have b := (abs_le.mp (bound false)).2
  rw [← same, ← eq] at b
  norm_num [sgn] at a b
  have strict : err true + err false < 2 * (m:ℝ) := by
    unfold err
    nlinarith only [mul_lt_mul_of_pos_left small rp, Real.sq_sqrt (show 0 ≤ 6*(m:ℝ) by positivity)]
  linarith only [a, b, mul_lt_mul_of_pos_left strict pos]

/-- No bound outside the promise, no assumptions on the inner promise. -/
theorem slice_composition (hm : 1 ≤ m) (g : Promise (Cube κ)) :
    let D := udeg (blocks fun _ : Fin (2*m-1) => κ) (composition (slice (2*m-1)) fun _ => g) (1/3)
    udeg (ordinary κ) g (1 / Real.sqrt (6*m)) ≤ D ∧
    D ≤ udeg (ordinary κ) g (1/(6*m)) ∧ udeg (ordinary κ) g (1/(6*m)) ≤ 3 * D := by
  exact ⟨slice_lower hm g, slice_sum_upper hm g,
    (slice_amplify hm g).trans (Nat.mul_le_mul_left _ (slice_lower hm g))⟩

#check slice_composition
#print axioms slice_composition
end
end PartialComposition.Unbounded
