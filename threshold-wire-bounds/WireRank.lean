import WireCube

/-! A clipped linear witness gives the small-ball estimate without a central
binomial approximation. Sum the resulting bound in decreasing order of bin energy. -/
noncomputable section
namespace Wire
open Finset Real
open scoped Classical BigOperators
variable {I J : Type} [Fintype I] [Fintype J]

def clip (r x : ℝ) := min r (max (-r) x)
lemma clip_le_abs {r : ℝ} (h : 0 ≤ r) (x : ℝ) : |clip r x| ≤ r := by
  exact abs_le.mpr ⟨le_min (by linarith) (le_max_left _ _), min_le_left _ _⟩
lemma clip_eq {r x : ℝ} (h : |x| ≤ r) : clip r x = x := by
  rw [clip, max_eq_right (abs_le.mp h).1, min_eq_right (abs_le.mp h).2]
lemma clip_mono (r : ℝ) : Monotone (clip r) := fun _ _ h => min_le_min le_rfl (max_le_max le_rfl h)

private lemma clip_pos_step {r x y a : ℝ} (hr : 0 ≤ r) (ha : 0 ≤ a) (har : a ≤ r)
    (h : 2*a ≤ x-y) :
    a^2 * (ind (|x| ≤ r) + ind (|y| ≤ r)) ≤ a * (clip (3*r) x - clip (3*r) y) := by
  by_cases he : |x| ≤ r ∨ |y| ≤ r
  · have step : 2*a ≤ clip (3*r) x - clip (3*r) y := by
      rcases he with hx|hy
      · have hp := abs_le.mp hx
        rw [clip_eq (show |x| ≤ 3*r by linarith)]
        have t := clip_mono (3*r) (show y ≤ x-2*a by linarith)
        rw [clip_eq (show |x-2*a| ≤ 3*r from abs_le.mpr ⟨by linarith, by linarith⟩)] at t
        linarith
      · have hp := abs_le.mp hy
        rw [clip_eq (show |y| ≤ 3*r by linarith)]
        have t := clip_mono (3*r) (show y+2*a ≤ x by linarith)
        rw [clip_eq (show |y+2*a| ≤ 3*r from abs_le.mpr ⟨by linarith, by linarith⟩)] at t
        linarith
    nlinarith only [mul_le_mul_of_nonneg_left step ha,
      mul_le_mul_of_nonneg_left (add_le_add (ind_le_one (|x| ≤ r)) (ind_le_one (|y| ≤ r))) (sq_nonneg a)]
  · push Not at he
    have hh := clip_mono (3*r) (show y ≤ x by linarith)
    simp only [ind, ite_eq_right (not_le.mpr he.1), ite_eq_right (not_le.mpr he.2), add_zero, mul_zero]
    exact mul_nonneg ha (sub_nonneg.mpr hh)

private lemma clip_step {r x y w : ℝ} (hr : 0 ≤ r) (h : x-y = 2*w) :
    (clip r w)^2 * (ind (|x| ≤ r) + ind (|y| ≤ r)) ≤
      clip r w * (clip (3*r) x - clip (3*r) y) := by
  rcases le_total 0 w with hp | hp
  · rw [clip, max_eq_right (show -r ≤ w by linarith)]
    exact clip_pos_step hr (le_min hr hp) (min_le_left _ _) (by linarith [min_le_right r w])
  · have hc : clip r w = -(min r (-w)) := by unfold clip; grind
    have u := clip_pos_step (x := y) (y := x) hr (le_min hr (neg_nonneg.mpr hp))
      (min_le_left _ _) (by linarith [min_le_right r (-w)])
    rw [hc, neg_sq, add_comm]; linarith

theorem small_ball (w : I → ℝ) (θ r : ℝ) (hr : 0 ≤ r)
    (hm : 0 < mass (fun i => clip r (w i))) :
    √(mass (fun i => clip r (w i))) * (𝔼 x, ind (|lin w x - θ| ≤ r)) ≤ 6*r := by
  let a := fun i => clip r (w i)
  let F := fun x => clip (3*r) (lin w x - θ)
  let B := fun x => ind (|lin w x - θ| ≤ r)
  have coord (i : I) : (a i)^2 * (𝔼 x, B x) ≤ 2 * (𝔼 x, a i * bit (x i) * F x) := by
    rw [mul_expect, mul_expect, ← avg_coord i, ← avg_coord i (fun x => 2 * _)]
    apply expect_le_expect; intro x _
    rw [bool_avg, bool_avg]
    have z := clip_step (w := w i) (x := lin w (Function.update x i true) - θ)
      (y := lin w (Function.update x i false) - θ) hr (by simp [lin_update, bit]; ring)
    simp only [a, B, F, Function.update_self, bit, Bool.false_eq_true, ↓reduceIte]
    have hz := mul_nonneg (sq_nonneg (clip r (w i))) (add_nonneg
      (ind_nonneg (|lin w (Function.update x i true) - θ| ≤ r))
      (ind_nonneg (|lin w (Function.update x i false) - θ| ≤ r)))
    linarith only [hz, z]
  have h := sum_le_sum (s := univ) (fun i _ => coord i)
  rw [← sum_mul, ← mul_sum, ← expect_sum_comm] at h
  simp_rw [← sum_mul] at h
  change mass a * (𝔼 x, B x) ≤ 2 * (𝔼 x, lin a x * F x) at h
  have hf : (𝔼 x, F x ^ 2) ≤ (3*r)^2 := by
    apply expect_le univ_nonempty; intro x _
    exact sq_le_sq.mpr ((clip_le_abs (by positivity : 0 ≤ 3*r) _).trans (le_abs_self _))
  have cs := expect_mul_sq_le_sq_mul_sq univ (lin a) F
  rw [lin_sq] at cs
  have up : (𝔼 x, lin a x * F x) ≤ √(mass a) * (3*r) := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow, Real.sq_sqrt (mass_nn a)]
    exact cs.trans (mul_le_mul_of_nonneg_left hf (mass_nn a))
  apply le_of_mul_le_mul_left _ (Real.sqrt_pos.mpr hm)
  change √(mass a) * (√(mass a) * (𝔼 x, B x)) ≤ √(mass a) * (6*r)
  rw [← mul_assoc, Real.mul_self_sqrt (mass_nn a)]
  linarith


def part (w : I → ℝ) (S : Finset I) := fun i => if i ∈ S then w i else 0
lemma mass_part (w : I → ℝ) (S : Finset I) : mass (part w S) = ∑ i ∈ S, (w i)^2 := by
  simp [mass, part, ite_pow, ← sum_filter]

def bin (φ : I → J) (j : J) := univ.filter fun i => φ i = j
lemma bins_sum (φ : I → J) (w : I → ℝ) : (∑ j, mass (part w (bin φ j))) = mass w := by
  simp only [mass_part, bin, sum_filter]
  rw [sum_comm]
  simp [mass]

private lemma clip_mass (w : I → ℝ) (S : Finset I) {r e : ℝ} (hr : 0 ≤ r) (h : e ≤ r^2)
    (hm : e ≤ mass (part w S)) : e ≤ mass (part (fun i => clip r (w i)) S) := by
  by_cases small : ∀ i ∈ S, |w i| ≤ r
  · rw [mass_part] at hm ⊢
    exact hm.trans (sum_le_sum fun i hi => by rw [clip_eq (small i hi)])
  push Not at small
  obtain ⟨i,hi,hi'⟩ := small
  have hh : (clip r (w i))^2 = r^2 := by
    rcases lt_abs.mp hi' with p|p
    · rw [clip, min_eq_left (by linarith [le_max_right (-r) (w i)])]
    · rw [clip, max_eq_left (by linarith), min_eq_right (by linarith), neg_sq]
  rw [mass_part]
  exact h.trans (hh.ge.trans (single_le_sum (fun j _ => sq_nonneg (clip r (w j))) hi))

private lemma rank_sum (e B : J → ℝ) (C : ℝ) (hc : 0 ≤ C) (s : Finset J)
    (h : ∀ j, ∀ u : Finset J, j ∈ u → (∀ k ∈ u, e j ≤ e k) → √(u.card:ℝ) * B j ≤ C) :
    ∑ j ∈ s, B j ≤ 2 * C * √(s.card:ℝ) := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with hs|hs
    · simp [hs]
    obtain ⟨j,hj,hmin⟩ := exists_min_image s e hs
    have a := h j s hj hmin
    have t := ih _ (erase_ssubset hj)
    have hp : 0 < (s.card : ℝ) := Nat.cast_pos.mpr (card_pos.mpr hs)
    have eq : ((s.erase j).card:ℝ) + 1 = s.card := by exact_mod_cast card_erase_add_one hj
    have b : 1 ≤ 2 * √(s.card:ℝ) * (√(s.card:ℝ) - √((s.erase j).card:ℝ)) := by
      nlinarith only [eq, Real.sq_sqrt hp.le, Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) (s.erase j).card),
        sq_nonneg (√(s.card:ℝ) - √((s.erase j).card:ℝ))]
    rw [← add_sum_erase _ B hj]
    apply le_of_mul_le_mul_left _ (Real.sqrt_pos.mpr hp)
    linarith only [a, mul_le_mul_of_nonneg_left t (Real.sqrt_nonneg (s.card : ℝ)), mul_le_mul_of_nonneg_left b hc]

def near (w : I → ℝ) (θ t : ℝ) (S : Finset I) (x : Cube I) : Prop :=
  0 < mass (part w S) ∧ |lin w x - θ| ≤ t * √(mass (part w S))

theorem rank_bound (w : I → ℝ) (θ t : ℝ) (ht : 1 ≤ t) (φ : I → J) :
    (∑ j, 𝔼 x, ind (near w θ t (bin φ j) x)) ≤ 12 * t * √(Fintype.card J:ℝ) := by
  let e := fun j => mass (part w (bin φ j))
  have tp : 0 < t := by linarith
  rw [show 12*t = 2*(6*t) by ring, ← Finset.card_univ]
  apply rank_sum e _ _ (by positivity)
  intro j u hj hmin
  by_cases he : 0 < e j
  · let r := t * √(e j)
    let a := fun i => clip r (w i)
    have hr : 0 < r := by unfold r; positivity
    have hr2 : e j ≤ r^2 := by
      unfold r; rw [mul_pow, Real.sq_sqrt he.le]; nlinarith [mul_le_mul_of_nonneg_right
        (show 1 ≤ t^2 by nlinarith) he.le]
    have hm : u.card * e j ≤ mass a := by
      rw [← bins_sum φ a]
      calc
        _ = ∑ _ ∈ u, e j := by simp
        _ ≤ ∑ k ∈ u, mass (part a (bin φ k)) := sum_le_sum fun k hk =>
          clip_mass w _ hr.le hr2 (hmin k hk)
        _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => mass_nn _)
    have hu : 0 < (u.card:ℝ) := Nat.cast_pos.mpr (card_pos.mpr ⟨j,hj⟩)
    have b := small_ball w θ r hr.le (lt_of_lt_of_le (mul_pos hu he) hm)
    have c := Real.sqrt_le_sqrt hm
    rw [Real.sqrt_mul hu.le] at c
    apply le_of_mul_le_mul_right _ (Real.sqrt_pos.mpr he)
    calc
      _ = (√(u.card:ℝ) * √(e j)) * (𝔼 x, ind (near w θ t (bin φ j) x)) := by ring
      _ ≤ √(mass a) * (𝔼 x, ind (|lin w x - θ| ≤ r)) :=
        mul_le_mul c (expect_le_expect fun _ _ => ind_mono And.right)
          (expect_nonneg fun _ _ => ind_nonneg _) (Real.sqrt_nonneg _)
      _ ≤ 6*r := b
      _ = _ := by unfold r; ring
  · change ¬0 < mass (part w (bin φ j)) at he
    simp [near, he, ind]; positivity

#print axioms rank_bound
#print axioms small_ball
end Wire
