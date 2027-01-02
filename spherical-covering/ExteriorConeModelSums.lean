module

public import ExteriorConeModel
public import ExteriorConeStability

@[expose] public section
noncomputable section
namespace SphericalCovering.AngularLoss.Exterior.C16.Cone.Model
open Finset Real

private lemma plus {p q r t A B : ℝ} (hp : |p-q| ≤ A) (hr : |r-t| ≤ B) :
    |(p+r)-(q+t)| ≤ A+B := by
  rw [add_sub_add_comm]
  exact (abs_add_le _ _).trans (add_le_add hp hr)

private lemma minus {p q r t A B : ℝ} (hp : |p-q| ≤ A) (hr : |r-t| ≤ B) :
    |(p-r)-(q-t)| ≤ A+B := by
  rw [sub_sub_sub_comm]
  exact (abs_sub _ _).trans (add_le_add hp hr)

private lemma scale {p q c A B : ℝ} (hc : |c| ≤ A) (hp : |p-q| ≤ B) :
    |c*p-c*q| ≤ A*B := by
  rw [← mul_sub, abs_mul]
  exact mul_le_mul hc hp (abs_nonneg _) ((abs_nonneg _).trans hc)

private lemma contract {d : ℕ} {w : ℕ → ℝ} (p q : ℕ → ℝ) {E : ℝ}
    (hw : ∑ i ∈ range (d+1), |w i| ≤ 30) (hE : 0 ≤ E)
    (h : ∀ i ≤ d, |p i-q i| ≤ E) :
    |(∑ i ∈ range (d+1), w i*p i) - (∑ i ∈ range (d+1), w i*q i)| ≤ 30*E := by
  rw [← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (le_trans ?_ (mul_le_mul_of_nonneg_right hw hE))
  rw [sum_mul]
  exact sum_le_sum fun i hi => scale le_rfl (h i (Nat.le_of_lt_succ (mem_range.mp hi)))

variable {s : Strip} {n : ℕ} {K T a x : ℝ} {u v : Model}

theorem Close.sums (h : Close s u v) (hs : s.Covers n K) (hT : T ∈ Set.Icc (0:ℝ) 1)
    (ha : |a| ≤ 3.25) (hx : |x| ≤ 3.25) :
    |u.price s n K T a x - v.price s n K T a x| ≤ 0.002 ∧
    |u.aux s n K a x - v.aux s n K a x| ≤ 0.002 := by
  have hd : |x-a| ≤ 6.5 := (abs_sub x a).trans ((add_le_add hx ha).trans (by norm_num))
  have second {p q : Hermite} {E : ℝ} (hp : (p-q).norm ≤ E) : |p.d-q.d| ≤ 16*E :=
    (Hermite.norm_le_iff.mp hp).2.2
  have first {p q : Hermite} {E : ℝ} (hp : (p-q).norm ≤ E) :
      |Hermite.first a x p-Hermite.first a x q| ≤ 108*E := by
    have hb : |p.b-q.b| ≤ 4*E := (Hermite.norm_le_iff.mp hp).2.1
    exact (plus hb (scale hd (second hp))).trans_eq (by ring)
  have value {p q : Hermite} {E : ℝ} (hp : (p-q).norm ≤ E) :
      |Hermite.value a x p-Hermite.value a x q| ≤ 703*E := by
    have hv : |p.v-q.v| ≤ E := (Hermite.norm_le_iff.mp hp).1
    exact (plus hv (scale hd (first hp))).trans_eq (by ring)
  have budget := field_budget hs
  rw [sum_add_distrib, sum_add_distrib] at budget
  have wH : ∑ i ∈ range (degree s+1), |C16.H s n K i| ≤ 30 := by
    exact le_trans (le_add_of_le_of_nonneg (le_add_of_nonneg_right (by positivity)) (by positivity)) budget
  have wC : ∑ i ∈ range (degree s+1), |C16.C s n K i| ≤ 30 := by
    exact le_trans (le_add_of_le_of_nonneg (le_add_of_nonneg_left (by positivity)) (by positivity)) budget
  have wB : ∑ i ∈ range (degree s+1), |C16.B s n K i| ≤ 30 := by
    exact le_trans (le_add_of_nonneg_left (by positivity)) budget
  have hr : |√K| ≤ 2.45 := by
    rw [abs_of_nonneg (sqrt_nonneg _)]
    have hr' := covers_rectangle hs
    cases s <;> simp only [rectangle] at hr' <;> linarith
  have ht : |T| ≤ 1 := by rw [abs_of_nonneg hT.1]; exact hT.2
  have hn : |1-1/(n:ℝ)| ≤ 1 := by
    have hn' : (1:ℝ) ≤ n := by linarith [hs.1]
    rw [abs_le]
    constructor <;> linarith [one_div_le_one_div_of_le one_pos hn', show (0:ℝ) ≤ 1/n by positivity]
  have hθ : |s.b.theta| ≤ 1 := by cases s <;> norm_num [Strip.b]
  have prod {z : ℝ} (hz : |z| ≤ 1) : |z*√K| ≤ 2.45 := by
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) hz).trans hr
  constructor
  · unfold price
    refine (minus (minus (plus (minus (scale (L_le_two hs) (second h.g))
      (scale ht (contract _ _ wH (E := 16*(1/10^8)) (by positivity) ?_)))
      (scale (prod hn) (contract _ _ wH (E := 16*(1/10^7)) (by positivity) ?_))) (second h.m))
      (scale hr (contract _ _ wC (E := 108*(1/10^8)) (by positivity) ?_))).trans (by norm_num)
    · exact fun i hi => second (h.q i hi)
    · exact fun i hi => second (h.y i hi)
    · exact fun i hi => first (h.q i hi)
  · unfold aux
    refine (plus (minus (scale hr (contract _ _ wC (E := 108*(1/10^7)) (by positivity) ?_))
      (contract _ _ wB (E := 108*(1/10^8)) (by positivity) ?_))
      (scale (prod hθ) (contract _ _ wC (E := 703*(1/10^8)) (by positivity) ?_))).trans (by norm_num)
    · exact fun i hi => first (h.y i hi)
    · exact fun i hi => first (h.p i hi)
    · exact fun i hi => value (h.q i hi)

end SphericalCovering.AngularLoss.Exterior.C16.Cone.Model
