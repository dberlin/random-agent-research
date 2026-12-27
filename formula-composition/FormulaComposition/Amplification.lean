module

public import FormulaComposition.Atoms
public import FormulaComposition.Johnson
public import FormulaComposition.Majority
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

@[expose] public section

namespace FormulaComposition

open Real Finset

variable {α Y : Type} {s : ℕ} [Fintype Y]

theorem overlap_scale (c : ℝ) (f g : Y → ℝ) :
    overlap (fun y => c * f y) g = c * overlap f g := by
  unfold overlap expUnif
  simp_rw [mul_assoc, ← mul_sum, mul_div_assoc]

theorem overlap_add (f g h : Y → ℝ) :
    overlap (fun y => f y + g y) h = overlap f h + overlap g h := by
  unfold overlap expUnif
  simp_rw [add_mul, sum_add_distrib, add_div]

/-- Correlations against a fixed test are controlled after multiplication by
any additional forest up to the indicated degree. -/
def Against (a : Y → α → Bool) (g h : Y → ℝ) (s : ℕ) (d η : ℝ) : Prop :=
  ∀ L : Forest α s, (L.length : ℝ) ≤ d →
    |overlap (fun y => forestSign L (a y) * h y) g| ≤ η

/-- Substitution of a bounded Fourier expansion consumes its degree in the
forest budget, and multiplies the correlation bound by its coefficient norm. -/
theorem Against.substitute {a : Y → α → Bool} {g h : Y → ℝ} {d D η : ℝ}
    (hh : Against a g h s (d + D) η)
    {ι : Type} (I : Finset ι) (c : ι → ℝ) (w : ι → Forest α s)
    (hw : ∀ i ∈ I, ((w i).length : ℝ) ≤ D) :
    Against a g (fun y => (∑ i ∈ I, c i * forestSign (w i) (a y)) * h y) s d
      ((∑ i ∈ I, |c i|) * η) := by
  intro L hL
  have he (y : Y) : forestSign L (a y) * ((∑ i ∈ I, c i * forestSign (w i) (a y)) * h y) =
      ∑ i ∈ I, c i * (forestSign (L ++ w i) (a y) * h y) := by
    rw [sum_mul, mul_sum]
    refine sum_congr rfl fun i _ => ?_
    simp only [forestSign, List.map_append, List.prod_append]
    ring
  simp_rw [he]
  rw [overlap_sum_left I (fun i y => c i * (forestSign (L ++ w i) (a y) * h y)), sum_mul]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i hi => ?_)
  rw [overlap_scale, abs_mul]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  apply hh (L ++ w i)
  rw [List.length_append, Nat.cast_add]
  exact add_le_add hL (hw i hi)

private theorem against_step {a : Y → α → Bool} {g h P : Y → ℝ} {d D η B : ℝ}
    (hh : Against a g h s (d + D) η) (hD : 0 ≤ D)
    (hp : Against a g (fun y => P y * h y) s d (B * η))
    (b : ℝ) (hb : |b| ≤ 1 / 2) :
    Against a g (fun y => (1 / 2 + b * P y) * h y) s d ((1 + B) * η / 2) := by
  intro L hL
  let u (y : Y) := forestSign L (a y) * h y
  let v (y : Y) := forestSign L (a y) * (P y * h y)
  have he (y : Y) : forestSign L (a y) * ((1 / 2 + b * P y) * h y) =
      1 / 2 * u y + b * v y := by unfold u v; ring
  have hu : |overlap u g| ≤ η := hh L (hL.trans (le_add_of_nonneg_right hD))
  have hv : |overlap v g| ≤ B * η := hp L hL
  simp_rw [he]
  rw [overlap_add, overlap_scale, overlap_scale]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  linarith [mul_le_mul hb hv (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 1 / 2)]

/-- The amplified polynomial uses at most `r*D` atom factors and at most
`(1+B)^r` in coefficient norm. The induction keeps an arbitrary residual
forest, so multilinearization is not needed even when a variable repeats. -/
theorem majority_transfer (a : Y → α → Bool) (g : Y → ℝ) {D η : ℝ}
    (hD : 0 ≤ D) {ι : Type} (I : Finset ι) (c : ι → ℝ)
    (w : ι → Forest α s) (hw : ∀ i ∈ I, ((w i).length : ℝ) ≤ D)
    (r : ℕ) (z : ℝ) (d : ℝ)
    (hc : Against a g (fun _ => 1) s (d + r * D) η) :
    Against a g (fun y => majority ((1 + 4 / 5 * ∑ i ∈ I, c i * forestSign (w i) (a y)) / 2) r z)
      s d ((1 + ∑ i ∈ I, |c i|) ^ r * η) := by
  let P (y : Y) := ∑ i ∈ I, c i * forestSign (w i) (a y)
  let p (y : Y) := (1 + 4 / 5 * P y) / 2
  let B := ∑ i ∈ I, |c i|
  change Against a g (fun y => majority (p y) r z) s d ((1 + B) ^ r * η)
  induction r generalizing z d with
  | zero =>
    simp only [Nat.cast_zero, zero_mul, add_zero] at hc
    simp only [majority, pow_zero, one_mul]
    split
    · exact hc
    · intro L hL
      have he : (fun y => forestSign L (a y) * (-1)) =
          (fun y => (-1) * (forestSign L (a y) * 1)) := by funext y; ring
      rw [he, overlap_scale, abs_mul, abs_neg, abs_one, one_mul]
      exact hc L hL
  | succ r ih =>
    have hc' : Against a g (fun _ => 1) s (d + D + r * D) η := by
      rw [show d + D + r * D = d + ((r + 1 : ℕ) : ℝ) * D by push_cast; ring]
      exact hc
    let E := (1 + B) ^ r * η
    have step (z' b : ℝ) (hb : |b| ≤ 1 / 2) :
        Against a g (fun y => (1 / 2 + b * P y) * majority (p y) r z') s d ((1 + B) * E / 2) := by
      have hh := ih z' (d + D) hc'
      exact against_step hh hD (hh.substitute I c w hw) b hb
    have hu := step (2 * z) (2 / 5) (by norm_num)
    have hv := step (z / 2) (-2 / 5) (by norm_num)
    intro L hL
    let u (y : Y) := forestSign L (a y) * ((1 / 2 + 2 / 5 * P y) * majority (p y) r (2 * z))
    let v (y : Y) := forestSign L (a y) * ((1 / 2 + -2 / 5 * P y) * majority (p y) r (z / 2))
    have he (y : Y) : forestSign L (a y) * majority (p y) (r + 1) z = u y + v y := by
      rw [majority]; unfold u v p; ring
    simp_rw [he]
    rw [overlap_add, pow_succ]
    refine (abs_add_le _ _).trans ((add_le_add (hu L hL) (hv L hL)).trans ?_)
    unfold E
    exact le_of_eq (by ring)

/-- Amplified form of the clustered correlation transfer on any finite input
space (in particular the live coordinates of a subcube). -/
theorem amplified_cluster [Nonempty Y] {C D η : ℝ} (ha : ApproxAt (1 / 4) C) (hC : 0 ≤ C)
    (f : Formula α) (a : Y → α → Bool) (g : Y → ℝ) (hg : ∀ y, |g y| = 1)
    (hs : 1 ≤ s) (hc : C ≤ D) (hL : 6 * (f.leaves : ℝ) * C ^ 2 ≤ D ^ 2 * (s + 1 : ℝ))
    (r : ℕ) (hη : 0 ≤ η) (hforest : ∀ L : Forest α s, (L.length : ℝ) ≤ r * D →
      |overlap (fun y => forestSign L (a y)) g| ≤ η) :
    |overlap (fun y => boolSign (f.eval (a y))) g| ≤
      2 * (4 / 5 : ℝ) ^ r + (1 + exp D) ^ r * η := by
  obtain ⟨t, eq, ht⟩ := cluster_decomposition f hs
  have hd : C * sqrt (t.outer id).leaves ≤ D := by
    rw [Skeleton.leaves_outer]
    rcases ht with h | h
    · simpa [h.2] using hc
    have hsize : (t.size : ℝ) * (s + 1 : ℝ) ≤ 6 * (f.leaves : ℝ) := by
      exact_mod_cast (Nat.mul_le_mul_right (s + 1) (Nat.le_succ t.size)).trans h.2
    have hh : (C * Real.sqrt t.size) ^ 2 ≤ D ^ 2 := by
      apply le_of_mul_le_mul_right _ (show (0 : ℝ) < s + 1 by positivity)
      rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _), mul_assoc]
      exact (mul_le_mul_of_nonneg_left hsize (sq_nonneg C)).trans (by rwa [mul_comm (C ^ 2)])
    nlinarith [hC.trans hc]
  obtain ⟨I, c, hdeg, hn, he⟩ := ha t.Port (t.outer id) boolSign (.inl rfl)
  let w (T : Finset t.Port) := T.toList.map t.label
  let P (y : Y) := ∑ T ∈ I, c T * forestSign (w T) (a y)
  let H (y : Y) := boolSign (f.eval (a y))
  let Q (y : Y) := majority ((1 + 4 / 5 * P y) / 2) r 1
  have hw (T) (hT : T ∈ I) : ((w T).length : ℝ) ≤ D := by
    simpa [w] using (hdeg T hT).trans hd
  have hQ : |overlap Q g| ≤ (1 + exp D) ^ r * η := by
    have h0 : Against a g (fun _ => 1) s (0 + r * D) η := by
      simpa only [Against, zero_add, mul_one] using hforest
    have hh := majority_transfer a g (hC.trans hc) I c w hw r 1 0 h0 [] (by simp)
    have hb := hn.trans (exp_le_exp.mpr hd)
    simp only [forestSign_nil, one_mul] at hh
    exact hh.trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by positivity) (add_le_add le_rfl hb) _) hη)
  have he' (y : Y) : |H y - Q y| ≤ 2 * (4 / 5 : ℝ) ^ r := by
    have hp : |H y - P y| ≤ 1 / 4 := by
      let v (j : t.Port) := (t.label j).val.eval (a y)
      have ev := t.eval_outer (a y) id v (fun _ => rfl)
      unfold H P w
      simp_rw [eq, ← ev, forestSign_mapped]
      exact he v
    apply majority_amplifies _ hp
    unfold H boolSign
    split <;> simp
  have hdiff : |overlap (fun y => H y - Q y) g| ≤ 2 * (4 / 5 : ℝ) ^ r := by
    unfold overlap expUnif
    have hcn : |(Fintype.card Y : ℝ)| = Fintype.card Y := abs_of_nonneg (Nat.cast_nonneg _)
    rw [abs_div, hcn]
    refine (div_le_div_of_nonneg_right (abs_sum_le_sum_abs _ _) (Nat.cast_nonneg _)).trans ?_
    apply expUnif_le_const
    intro y
    rw [abs_mul, hg, mul_one]; exact he' y
  have hsplit : overlap H g = overlap (fun y => H y - Q y) g + overlap Q g := by
    rw [← overlap_add]; simp
  change |overlap H g| ≤ _
  rw [hsplit]
  exact (abs_add_le _ _).trans (add_le_add hdiff hQ)

end FormulaComposition
