module

public import LayerWitness

@[expose] public section
noncomputable section
namespace Layer
open Finset JumpCharge TransportPin
open scoped BigOperators

variable {I E G : Type*} [DecidableEq I] [Fintype I] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup G] [InnerProductSpace ℝ G] {F : Cube I → E} {V : Cube I → G}
  {h : ℝ} {d k m : ℕ} {B : Finset I}

theorem copies (g : Cube I → ℝ) (U : Finset I) (x : Cube I) :
    (𝔼 y, 𝔼 z, (g (overwrite x U y) - g (overwrite x U z))^2) = 2 * variance g U x := by
  let f (y : Cube I) := g (overwrite x U y)
  have he : conditional g U x ∅ = 𝔼 y, f y := by
    simp [conditional,coeff,walsh,f,Fintype.expect_eq_sum_div_card,div_eq_inv_mul]
  have hv : variance g U x + (𝔼 y, f y)^2 = 𝔼 y, f y ^ 2 := by
    have hp : (∑ S, ‖conditional g U x S‖^2) = 𝔼 y, f y ^ 2 := by
      change (∑ S, ‖RationalWalsh.coeff f S‖^2) = _
      rw [RationalWalsh.parseval]
      simp
    rw [← hp, ← sum_filter_add_sum_filter_not univ (fun S : Finset I => S ≠ ∅)]
    simp [variance,he,sum_filter]
  change (𝔼 y, 𝔼 z, (f y - f z)^2) = _
  simp only [sub_sq,expect_add_distrib,expect_sub_distrib,expect_const univ_nonempty,← mul_expect,
    ← expect_mul]
  linarith

omit [Fintype I] [DecidableEq I] [InnerProductSpace ℝ E] in
private theorem separated (hh : 0 < h) (F : Cube I → E) (x y : Cube I) :
    9/100 * (ball F h x * (if 2*h ≤ ‖F y‖ then 1 else 0) +
      ball F h y * (if 2*h ≤ ‖F x‖ then 1 else 0)) ≤ (testBall F h x - testBall F h y)^2 := by
  have lo (z) (ha : ‖F z‖ ≤ h) : 0 ≤ testBall F h z := by
    rw [testBall,sub_nonneg,le_div_iff₀ (by positivity)]
    nlinarith [norm_nonneg (F z)]
  have hi (z) (ha : 2*h ≤ ‖F z‖) : testBall F h z ≤ -3/10 := by
    rw [testBall,sub_le_iff_le_add,div_le_iff₀ (by positivity)]
    nlinarith
  by_cases ha : ‖F x‖ ≤ h ∧ 2*h ≤ ‖F y‖
  · simp only [ball,ite_eq_left ha.1,ite_eq_left ha.2,ite_eq_right (show ¬ ‖F y‖ ≤ h by linarith [ha.2]),
      zero_mul,add_zero,one_mul]
    nlinarith [lo _ ha.1,hi _ ha.2]
  by_cases hb : ‖F y‖ ≤ h ∧ 2*h ≤ ‖F x‖
  · simp only [ball,ite_eq_left hb.1,ite_eq_left hb.2,ite_eq_right (show ¬ ‖F x‖ ≤ h by linarith [hb.2]),
      zero_mul,zero_add,one_mul]
    nlinarith [lo _ hb.1,hi _ hb.2]
  unfold ball
  split_ifs <;> first | simp; positivity | grind

private theorem paley (hf : Poly univ d F) (hh : 0 < h) (hs : 16*h^2 ≤ rmsSq F) :
    9/16 ≤ 9^d * (𝔼 x, if 2*h ≤ ‖F x‖ then (1:ℝ) else 0) := by
  let g (x) : ℝ := if 2*h ≤ ‖F x‖ then 1 else 0
  have hp : 0 < rmsSq F := lt_of_lt_of_le (by positivity) hs
  have he := expect_le_expect (s := univ) fun x _ => show ‖F x‖^2 ≤ 4*h^2 + ‖F x‖^2*g x by
    unfold g; split <;> nlinarith [norm_nonneg (F x)]
  rw [expect_add_distrib,expect_const univ_nonempty] at he
  have hl : 3/4 * rmsSq F ≤ 𝔼 x, ‖F x‖^2 * g x := by unfold rmsSq at *; linarith
  have hcs : (𝔼 x, ‖F x‖^2*g x)^2 ≤ (𝔼 x, (‖F x‖^2)^2) * (𝔼 x, g x ^ 2) := by
    simp only [expect_eq_sum_div_card,div_mul_div_comm,sq]
    exact div_le_div_of_nonneg_right
      (by simpa only [sq] using sum_mul_sq_le_sq_mul_sq univ (fun x => ‖F x‖ * ‖F x‖) g) (by positivity)
  have hg (x) : g x^2 = g x := by unfold g; split <;> norm_num
  simp only [hg,← pow_mul,show 2*2=4 by rfl] at hcs
  have hx := hcs.trans (mul_le_mul_of_nonneg_right (fourth hf)
    (expect_nonneg fun x _ => show 0 ≤ g x by unfold g; split <;> norm_num))
  apply le_of_mul_le_mul_right _ (sq_pos_of_pos hp)
  change (9:ℝ)/16*rmsSq F^2 ≤ 9^d*(𝔼 x, g x)*rmsSq F^2
  linarith only [hx,(sq_le_sq₀ (by positivity) ((by positivity : 0 ≤ 3/4*rmsSq F).trans hl)).mpr hl]

theorem escape (hf : Poly univ d F) (hh : 0 < h) (U : Finset I) (x : Cube I)
    (hs : 16*h^2 ≤ rmsSq (fun y => F (overwrite x U y))) :
    (𝔼 y, ball F h (overwrite x U y)) ≤ 20 * 9^d * variance (testBall F h) U x := by
  let f (y : Cube I) := F (overwrite x U y)
  have he := expect_le_expect (s := univ) fun y _ => expect_le_expect (s := univ)
    fun z _ => separated hh F (overwrite x U y) (overwrite x U z)
  rw [copies] at he
  simp only [← mul_expect,expect_add_distrib,← expect_mul] at he
  have ha := mul_le_mul_of_nonneg_left (paley (hf.overwrite x U) hh hs)
    (expect_nonneg (s := univ) fun y _ => ball_nn F h (overwrite x U y))
  have hp : 0 ≤ 𝔼 y, ball F h (overwrite x U y) := expect_nonneg fun _ _ => ball_nn ..
  linarith only [ha,hp,mul_le_mul_of_nonneg_left he (show 0 ≤ (9:ℝ)^d by positivity)]

theorem weightedNoise (hf : Poly univ d F) (hh : 0 < h) (hv : Poly Bᶜ k V)
    (U : Fin m → Finset I) (hm : 0 < m) (hd : Pairwise fun i j => Disjoint (U i) (U j))
    (hu : ∀ i, U i ⊆ B) :
    (𝔼 i, 𝔼 x, ‖V x‖^2 * variance (testBall F h) (U i) x) ≤ 2 * d / Real.sqrt m * rmsSq V := by
  rw [expect_comm,← resample B, rmsSq,mul_expect]
  apply expect_le_expect
  intro x _
  have he (i) (z y : Cube I) : overwrite (overwrite x B z) (U i) y = overwrite x B (overwrite z (U i) y) := by
    funext a
    by_cases ha : a ∈ U i
    · simp [overwrite,ha,hu i ha]
    simp [overwrite,ha]
  let f (z) := F (overwrite x B z)
  have hg (i z) : variance (testBall F h) (U i) (overwrite x B z) = variance (testBall f h) (U i) z := by
    simp only [variance,conditional,testBall,he,f]
  simp only [outside hv disjoint_compl_left,hg,← mul_expect]
  rw [expect_comm,mul_comm]
  exact mul_le_mul_of_nonneg_right (groupNoise (hf.overwrite x B) hh U hm hd) (sq_nonneg _)

end Layer
#print axioms Layer.escape
#print axioms Layer.weightedNoise
