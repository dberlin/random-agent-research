module

public import MoveLaw
public import MoveCost

@[expose] public section
noncomputable section
namespace Move
open Finset JumpCharge SpectralThinning
open scoped BigOperators

variable {I E F : Type*} [Fintype I] [DecidableEq I] [NormedAddCommGroup E]
  [NormedAddCommGroup F] {p ε A : ℝ}

theorem noise_swap (f : Cube I → Cube I → ℝ) : noise p (fun x y => f y x) = noise p f := by
  have he (H : Finset I) (g : Cube I → Cube I → ℝ) :
      (𝔼 x, 𝔼 y, g x (overwrite x H y)) = 𝔼 x, 𝔼 z, 𝔼 y, g (overwrite x H z) (overwrite x H y) := by
    rw [← fresh H (fun x => 𝔼 y, g x (overwrite x H y))]
    simp only [overwrite_overwrite]
  unfold noise
  apply sum_congr rfl
  intro H _
  congr 1
  refine (he H (fun x y => f y x)).trans (Eq.trans ?_ (he H f).symm)
  exact expect_congr rfl fun x _ => expect_comm univ univ (fun z y => f (overwrite x H y) (overwrite x H z))

theorem noise_mono (h : 0 ≤ p) (h' : p ≤ 1) {f g : Cube I → Cube I → ℝ}
    (hf : ∀ x y, f x y ≤ g x y) : noise p f ≤ noise p g := by
  exact split_mono h h' fun _ _ => expect_le_expect fun _ _ => expect_le_expect fun _ _ => hf _ _

theorem noise_add (f g : Cube I → Cube I → ℝ) :
    noise p (fun x y => f x y + g x y) = noise p f + noise p g := by
  simp only [noise,expect_add_distrib,split_add]

theorem noise_weight [InnerProductSpace ℝ F] {W : Cube I → F} {k : ℕ} (hw : Poly univ k W)
    (h : 0 ≤ p) (h' : p ≤ 1) : noise p (gap (fun x => ‖W x‖)) ≤ 4 * (k*p * size W) := by
  have hh (H : Finset I) : (𝔼 x, 𝔼 y, gap (fun x => ‖W x‖) x (overwrite x H y)) ≤
      𝔼 x, edges W H x := by
    rw [← fresh H (fun x => 𝔼 y, gap (fun x => ‖W x‖) x (overwrite x H y)),
      ← fresh H (edges W H)]
    simp only [overwrite_overwrite]
    apply expect_le_expect
    intro x _
    have hs := expect_le_expect (s := univ) fun z _ => expect_le_expect (s := univ) fun y _ =>
      sq_le_sq.mpr ((abs_norm_sub_norm_le (W (overwrite x H z)) (W (overwrite x H y))).trans
        (le_abs_self _))
    refine hs.trans ?_
    rw [double_jump]
    linarith [poincare W x H, sq_nonneg (liveSigma W x H)]
  refine (split_mono h h' (H := univ) fun H _ => hh H).trans ?_
  have hp (i : I) (c : ℝ) : splitAvg univ p (fun H => if i ∈ H then c else 0) = p*c := by
    have he (H : Finset I) : (if i ∈ H then c else 0) + (if Disjoint {i} H then c else 0) = c := by
      by_cases hi : i ∈ H <;> simp [hi]
    have hs := congrArg (splitAvg univ p) (funext he)
    rw [split_add,miss,card_singleton,pow_one,split_const] at hs
    linarith
  have he (H : Finset I) (x : Cube I) : edges W H x =
      ∑ i, if i ∈ H then ‖W x - W (toggle i x)‖^2 else 0 := by simp [edges]
  simp only [he,split_ex,split_sum,hp,← mul_sum, ← mul_expect,expect_sum_comm]
  unfold size
  linarith only [mul_le_mul_of_nonneg_left hw.estimates.1 h]

def kernel (W : Cube I → F) (P : Cube I → E) (ε : ℝ) (x y : Cube I) :=
  ‖W x‖ * ‖W y‖ * (1-D (P x) (P y)/2)^⌈1/ε^2⌉₊

def weightedCost (W : Cube I → F) (P : Cube I → E) (ε : ℝ) (x y : Cube I) :=
  ‖W x‖^2 * cost ε (P x) (P y)

omit [DecidableEq I] [Fintype I] in
theorem sandwich (W : Cube I → F) (P : Cube I → E) (hε : 0 < ε) (hε' : ε ≤ 1) (x y : Cube I) :
    weightedCost W P ε x y ≤ 4 * distSq (kernel W P ε) x y ∧
    distSq (kernel W P ε) x y ≤ gap (fun z => ‖W z‖) x y +
      (weightedCost W P ε x y + weightedCost W P ε y x) := by
  let r := (1-D (P x) (P y)/2)^⌈1/ε^2⌉₊
  have he : distSq (kernel W P ε) x y = r*(‖W x‖-‖W y‖)^2 +
      (1-r)*(‖W x‖^2+‖W y‖^2) := by
    have hs (a : E) : D a a = 0 := by simp [D]
    simp only [distSq,kernel,hs,zero_div,sub_zero,one_pow,r]; ring
  have hs : cost ε (P y) (P x) = cost ε (P x) (P y) := by rw [cost,cost,D_symm]
  obtain ⟨h0,h1,h2,h3⟩ := tensor_cost (P x) (P y) hε hε'
  rw [he,weightedCost,weightedCost,hs,gap]
  constructor
  · linarith only [mul_le_mul_of_nonneg_left h2 (sq_nonneg ‖W x‖),
      mul_nonneg h0 (sq_nonneg (‖W x‖-‖W y‖)),mul_nonneg (sub_nonneg.mpr h1) (sq_nonneg ‖W y‖)]
  · linarith only [mul_le_mul_of_nonneg_right h1 (sq_nonneg (‖W x‖-‖W y‖)),
      mul_le_mul_of_nonneg_right h3 (add_nonneg (sq_nonneg ‖W x‖) (sq_nonneg ‖W y‖))]

variable [InnerProductSpace ℝ E] [InnerProductSpace ℝ F] {d k : ℕ}
  {P : Cube I → E} {W : Cube I → F}

theorem noise_kernel (hp : Poly univ d P) (hd : 1 ≤ d) (hw : Poly univ k W)
    (h : 0 ≤ p) (h' : p ≤ 1) (hε : 0 < ε) (hε' : ε ≤ 1) :
    noise p (distSq (kernel W P ε)) ≤ 4*(k*p*size W) +
      2*(C*(d : ℝ)^2*Real.sqrt (((k : ℝ)+1)*p)/ε * size W) := by
  refine (noise_mono h h' fun x y => (sandwich W P hε hε' x y).2).trans ?_
  rw [noise_add,noise_add,noise_swap (weightedCost W P ε),two_mul]
  have he : noise p (weightedCost W P ε) ≤ C*(d : ℝ)^2*Real.sqrt (((k : ℝ)+1)*p)/ε * size W := by
    simpa only [noise,weightedCost,← mul_expect,iid,liveCost] using iid_cost hp hd hw h h' hε hε'
  exact add_le_add (noise_weight hw h h') (add_le_add he he)

theorem Pair.relative_cost (L : Pair I p A) (hA : 1 ≤ A)
    (hp : Poly univ d P) (hd : 1 ≤ d) (hw : Poly univ k W)
    (h : 0 ≤ p) (hε : 0 < ε) (hε' : ε ≤ 1) :
    L.avg (weightedCost W P ε) / size W ≤
      192*A*C*(d : ℝ)^2*Real.sqrt (((k : ℝ)+1)*p)/ε := by
  let r := Real.sqrt (((k : ℝ)+1)*p)
  have hr : 0 ≤ r := Real.sqrt_nonneg _
  have hr2 : r^2 = ((k : ℝ)+1)*p := Real.sq_sqrt (by positivity)
  have hc := C_pos
  have ha : 0 ≤ A := by linarith
  have hs := size_nonneg W
  have ht : C * (d : ℝ)^2 * r ≤ C * (d : ℝ)^2 * r / ε :=
    le_div_iff₀ hε |>.mpr (mul_le_of_le_one_right (by positivity) hε')
  have hu : r ≤ C * (d : ℝ)^2 * r / ε := (le_mul_of_one_le_left hr (degree_one hd)).trans ht
  apply normalize (by positivity)
  by_cases hr' : 1 ≤ r
  · have hb : (1 : ℝ) ≤ 192*A*C*(d : ℝ)^2*r/ε := by
      have hh := one_le_mul_of_one_le_of_one_le (show 1 ≤ 192*A by linarith) (hr'.trans hu)
      exact hh.trans_eq (by ring)
    refine le_trans ?_ (le_mul_of_one_le_left hs hb)
    rw [size, ← L.left (fun x => ‖W x‖^2)]
    exact L.mono fun x _ => mul_le_of_le_one_right (sq_nonneg _) (min_le_left ..)
  have hp' : p ≤ 1 := by nlinarith [show 0 ≤ (k : ℝ)*p by positivity]
  have hR : Gram (kernel W P ε) := (Gram.rank (fun x => ‖W x‖)).mul (Gram.power P _)
  refine (L.mono fun x y => (sandwich W P hε hε' x y).1).trans ?_
  rw [L.scale]
  refine (mul_le_mul_of_nonneg_left ((L.gram hA h hp' hR).trans
    (mul_le_mul_of_nonneg_left (noise_kernel hp hd hw h hp' hε hε') (by positivity)))
    (by norm_num : (0 : ℝ) ≤ 4)).trans ?_
  have hk : (k : ℝ)*p ≤ r := by nlinarith
  have hk' := mul_le_mul_of_nonneg_right (hk.trans hu) (mul_nonneg ha hs)
  simp only [div_eq_mul_inv] at hk' ⊢
  linarith only [hk']

theorem Pair.relative_move (L : Pair I p A) (hA : 1 ≤ A)
    (hp : Poly univ d P) (hd : 1 ≤ d) (hw : Poly univ k W)
    (h : 0 ≤ p) (hε : 0 < ε) (hε' : ε ≤ 1) :
    L.avg (fun x y => ‖W x‖^2 * relativeMove ε (P x) (P y)) / size W ≤
      384*A*C*(d : ℝ)^2*Real.sqrt (((k : ℝ)+1)*p)/ε := by
  have he (x y : Cube I) : ‖W x‖^2 * relativeMove ε (P x) (P y) ≤ 2 * weightedCost W P ε x y := by
    rw [weightedCost,mul_left_comm]
    exact mul_le_mul_of_nonneg_left (move_le_cost _ _ hε) (sq_nonneg _)
  refine (div_le_div_of_nonneg_right (L.mono he) (size_nonneg W)).trans ?_
  rw [L.scale,mul_div_assoc]
  exact (mul_le_mul_of_nonneg_left (L.relative_cost hA hp hd hw h hε hε')
    (by norm_num : (0 : ℝ) ≤ 2)).trans_eq (by ring)

end Move
#print axioms Move.Pair.relative_cost
#print axioms Move.Pair.relative_move
