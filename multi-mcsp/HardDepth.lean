module

public import HardCommon

@[expose] public section
noncomputable section
namespace Multi.Hard
open Filter Finset Classical Multi.ParityEdges Multi.DepthLadder

/-- A common budget at most the cutoff would make the complete even
    half-cube exceptional. No odd witness is selected by a counting argument. -/
theorem depth_budget {u B w : ℕ → ℕ} {C d R : ℕ} (out : Tables u)
    (hC : 2 ≤ C) (small : Narrow C u) (good : ExactOnLadders out B)
    (external : DepthDecay d R) (width : ∀ᶠ j in atTop, w j ≤ (dyadic j).n^C)
    (rows : DepthRows out w d) :
    ∀ᶠ j in atTop, ⌊((dyadic j).n:ℝ)^((1:ℝ)/2)⌋₊ ≤ B j := by
  have band : ∀ᶠ j in atTop, (u j:ℝ) ≤ C * Real.logb 2 (dyadic j).n ∧
      ((0:ℕ):ℝ) ≤ C * Real.logb 2 (dyadic j).n ∧ w j ≤ (dyadic j).n^C := by
    filter_upwards [narrow_log small,width] with j e h
    exact ⟨e.1,by simpa using e.2,h⟩
  have tail := eventual_depth_tails external dyadic unbounded (by norm_num : (0:ℝ) < 1/2) hC
    (.of_forall fun j => (half_size j).le) band (answer out) (fun j _ => B j)
    (reindex_depth out small rows) (parity_correct out good)
  have pos := rate_pos C d external.2.1
  have growth := gain pos (by norm_num : (0:ℝ) < 1) (d+1) (p := fun _ => 1)
    (.of_forall fun _ => by simp)
  filter_upwards [tail,growth] with j bound high
  let b := (dyadic j).b
  let L := Real.logb 2 (dyadic j).n
  let k := ⌊rate C R d * (b:ℝ) / L^(d+1)⌋₊
  have hb : 0 < b := (dyadic j).b_pos
  have hl : 0 < L := by unfold L; rw [log_size]; positivity
  have smallB : k < B j := by
    by_contra! h
    have emp : (univ.filter fun x => Fits {(answer out j x).1} k ∨ B j ≤ k) = univ := by
      simp [h]
    have ht : prob false (univ.filter fun x => Fits {(answer out j x).1} k ∨ B j ≤ k) ≤
        1/(2:ℝ)^(rate C R d * (b:ℝ) / L^d) := bound false
    have lt : 1/(2:ℝ)^(rate C R d * (b:ℝ) / L^d) < 1 := by
      rw [div_lt_iff₀ (by positivity),one_mul]
      exact Real.one_lt_rpow (by norm_num) (by positivity)
    have one : prob false (univ : Finset (Cube b)) = 1 := by
      rw [prob,inter_univ,side_card hb,div_self (by positivity)]
    rw [emp,one] at ht
    exact (not_lt_of_ge ht) lt
  rw [Nat.cast_one,one_mul] at high
  exact (Nat.floor_mono high).trans smallB.le

end Multi.Hard
