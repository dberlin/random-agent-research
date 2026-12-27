module

public import AllJumpTail
public import AllJumpBlocks

@[expose] public section
noncomputable section
namespace AllJump
open Finset JumpCharge SpectralThinning Move
open scoped BigOperators

variable {I E F : Type*} [Fintype I] [DecidableEq I] [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  {P : Cube I → E} {Q : Cube I → ℝ} {W : Cube I → F} {d k : ℕ}
  {ν : Finset I → ℝ} {π : I → ℝ} {p : ℝ}

/-- Paper, all-jumps. The same atom law is used at every start. `p` may be
any nonnegative upper bound on the site parameters, in particular their maximum. -/
theorem all_jumps (hp : Poly univ d P) (hd : 1 ≤ d) (hw : Poly univ k W) (h : Law ν π p) :
    maskProb (fun x => ‖W x‖^2) (fun _ => ν) (event P) ≤
      9216 * C * (d : ℝ)^2 * Real.sqrt (((k : ℝ)+1)*(∑ i, π i)*p) := by
  have hc := C_pos
  have hs := size_nonneg W
  have hπ : 0 ≤ ∑ i, π i := sum_nonneg fun i _ => (h.site i).1
  have hb := h.bound
  apply normalize (W := W) (by positivity)
  change (𝔼 x, ‖W x‖^2 * chance ν P x) ≤ _
  rcases hπ.eq_or_lt with h0|h0
  · refine le_trans (b := 0) ?_ (by positivity)
    rw [← expect_const (univ_nonempty (α := Cube I)) (0 : ℝ)]
    exact expect_le_expect fun x _ => mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _)
      ((h.chance_le P x).trans ((min_le_left ..).trans h0.ge))
  have hpos : 0 < p := by
    by_contra! hz
    exact h0.not_ge (sum_nonpos fun i _ => (h.site i).2.trans hz)
  let M := min (∑ i, π i) 1
  let D := max (∑ i, π i) 1
  have hm : 0 < M := lt_min h0 zero_lt_one
  have he : M*D = ∑ i, π i := by
    unfold M D; rcases le_total (∑ i, π i) 1 with ht|ht
    · rw [min_eq_left ht,max_eq_right ht,mul_one]
    · rw [min_eq_right ht,max_eq_left ht,one_mul]
  have ht (r : ℝ) := h.scale_tail (r := r) hp hd hw he hm (min_le_right ..) (le_max_right ..) hpos
  exact (integrate hm.le (by positivity) (h.chance_le P) ht).trans_eq (by ring)

open Classical in
/-- Nonconstancy is tested on *two arbitrary completions*, not on a sampled edge. -/
def nonconstant (Q : Cube I → ℝ) (zero : Bool) (x : Cube I) (U : Finset I) : ℝ :=
  if ∃ y z, threshold zero (Q (overwrite x U y)) ≠ threshold zero (Q (overwrite x U z))
    then 1 else 0

omit [Fintype I] in
theorem threshold_jump (zero : Bool) {a b : ℝ} (h : threshold zero a ≠ threshold zero b) :
    ‖a‖ ≤ ‖b-a‖ ∧ 0 < ‖b-a‖ := by
  have hab : a*b ≤ 0 := by
    by_contra! hh
    rcases mul_pos_iff.mp hh with ⟨ha,hb⟩|⟨ha,hb⟩
    · simp [threshold, ha.ne', hb.ne', ha, hb] at h
    · simp [threshold, ha.ne, hb.ne, ha.not_gt, hb.not_gt] at h
  refine ⟨le_of_sq_le_sq ?_ (norm_nonneg _), norm_pos_iff.mpr (sub_ne_zero.mpr (fun he => h (congrArg _ he.symm)))⟩
  simp only [Real.norm_eq_abs,sq_abs]; nlinarith [sq_nonneg b]

theorem nonconstant_le (Q : Cube I → ℝ) (zero : Bool) (x : Cube I) (U : Finset I) :
    nonconstant Q zero x U ≤ event Q x U := by
  unfold nonconstant; split
  · rename_i hn
    obtain ⟨y,z,hyz⟩ := hn
    obtain ⟨w,hw⟩ : ∃ w, threshold zero (Q x) ≠ threshold zero (Q (overwrite x U w)) := by
      by_contra! he; exact hyz ((he y).symm.trans (he z))
    let B := U.filter (fun i => w i ≠ x i)
    have hb : Move.flip x B = overwrite x U w := by
      funext i
      by_cases hi : i ∈ U <;> cases hx : x i <;> cases hy : w i <;> simp [B,Move.flip,overwrite,hi,hx,hy]
    have ht : Hit Q x U := ⟨B,filter_subset _ _,by rw [hb]; exact threshold_jump zero hw⟩
    simp [event,ht]
  · unfold event; split <;> norm_num

/-- Either tie convention, including restrictions on which the start is a zero. -/
theorem threshold_nonconstant (hq : Poly univ d Q) (hd : 1 ≤ d) (hw : Poly univ k W)
    (h : Law ν π p) (zero : Bool) :
    maskProb (fun x => ‖W x‖^2) (fun _ => ν) (nonconstant Q zero) ≤
      9216 * C * (d : ℝ)^2 * Real.sqrt (((k : ℝ)+1)*(∑ i, π i)*p) := by
  refine le_trans ?_ (all_jumps hq hd hw h)
  apply div_le_div_of_nonneg_right _ (size_nonneg W)
  exact expect_le_expect fun x _ => mul_le_mul_of_nonneg_left (sum_le_sum fun U _ =>
    mul_le_mul_of_nonneg_left (nonconstant_le Q zero x U) (h.nonneg U)) (sq_nonneg _)

/-- One independent uniform choice per disjoint block, with arbitrary block sizes. -/
theorem block_jumps {J : Type*} [Fintype J] [DecidableEq J] {A : J → Finset I} {l : ℕ}
    (hp : Poly univ d P) (hd : 1 ≤ d) (hw : Poly univ k W)
    (hdis : ∀ j k, j ≠ k → Disjoint (A j) (A k)) (hl : 0 < l) (hm : ∀ j, l ≤ (A j).card) :
    maskProb (fun x => ‖W x‖^2) (fun _ => Blocks.atom A) (event P) ≤
      9216 * C * (d : ℝ)^2 * Real.sqrt (((k : ℝ)+1)*Fintype.card J/l) := by
  have h := all_jumps hp hd hw (Blocks.law hdis hl hm)
  rw [Blocks.total (fun j => card_pos.mp (hl.trans_le (hm j))), ← mul_div_assoc, mul_one] at h
  exact h

end AllJump
#check AllJump.all_jumps
#check AllJump.threshold_nonconstant
#check AllJump.block_jumps
#print axioms AllJump.block_jumps
#print axioms AllJump.all_jumps
#print axioms AllJump.threshold_nonconstant
