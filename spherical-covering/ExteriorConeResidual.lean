module

public import ExteriorConeDefects

@[expose] public section
noncomputable section
namespace SphericalCovering.AngularLoss.Exterior.C16.Cone.Hermite
open Real SignedTangent ConeTransfer

variable {s : Strip} {D n : ℕ} {K T a x : ℝ} {p q y : ℕ → Hermite}

lemma domain_of_covers (hs : s.Covers n K) (hT : T ∈ Set.Icc (0:ℝ) 1)
    (hx : x ∈ Set.Icc (-2.25:ℝ) 3.25) :
    Domain (1/n) (√K/n) T (axis n K T) x := by
  have hn : 0 < (n:ℝ) := by linarith [hs.1]
  have hr : √K ≤ 2.45 := sqrt_le_iff.mpr ⟨by norm_num,
    hs.2.2.2.trans (by cases s <;> norm_num [Strip.b])⟩
  refine ⟨by positivity, one_div_le_one_div_of_le (by norm_num) hs.1, by positivity,
    (div_le_iff₀ hn).mpr (by linarith [hs.1]), ?_, hT.1, hT.2, ?_,
    abs_le.mpr ⟨by linarith [hx.1], hx.2⟩⟩
  · rw [← mul_div_assoc, mul_one]
    exact div_le_div_of_nonneg_right hr hn.le
  · obtain ⟨_,hk,_,_,_,ha,_,he,_⟩ := hs.bounds
    have hk' : 0 < K := by linarith [hs.2.1]
    rw [abs_of_nonneg (axis_band hs hT).1]
    apply (mul_le_of_le_one_right (by positivity : 0 ≤ n*regularA n K/√K) hT.2).trans
    apply le_trans _ (show √K ≤ 3.25 by linarith)
    rw [div_le_iff₀ (sqrt_pos.mpr hk'), mul_self_sqrt hk'.le]
    linarith

/-- Inhomogeneous tests for the approximating Hermite rows. -/
structure Residual (D n : ℕ) (K T a x : ℝ) (p q y : ℕ → Hermite) : Prop where
  degree_le : D ≤ 24
  seedP : (hermite a x (angularM n) - p 0).norm ≤ 1/10^14
  seedQ : (hermite a x (angularN n) - q 1).norm ≤ 1/10^14
  exactP : ∀ k ≤ D, p (k+1) = T • q (k+1) + (√K/n) • y (k+1)
  rowY : ∀ k ≤ D, (yRow (1/n) (√K/n) a x p q y k - const (T^k)).norm ≤ 1/10^14
  rowQ : ∀ m < D, (qRow (1/n) (√K/n) T a x p q m -
    T^m • (const (√K/n) - (1/n*T) • timesX a x (const 1))).norm ≤ 1/10^14

private lemma flip (r s : Hermite) : (r - s).norm = (s - r).norm := by
  change max |r.v-s.v| (max (|r.b-s.b|/4) (|r.d-s.d|/16)) =
    max |s.v-r.v| (max (|s.b-r.b|/4) (|s.d-r.d|/16))
  rw [abs_sub_comm r.v, abs_sub_comm r.b, abs_sub_comm r.d]

private lemma scale_sub (c : ℝ) (r s : Hermite) : c • (r-s) = c • r - c • s :=
  Hermite.ext (mul_sub c r.v s.v) (mul_sub c r.b s.b) (mul_sub c r.d s.d)

private lemma times_sub (a x : ℝ) (r s : Hermite) :
    timesX a x (r-s) = timesX a x r - timesX a x s := by
  refine Hermite.ext (mul_sub a r.v s.v) ?_ ?_
  · change a*(r.b-s.b)+(r.v-s.v) = a*r.b+r.v-(a*s.b+s.v)
    ring
  · change x*(r.d-s.d)+(r.b-s.b) = x*r.d+r.b-(x*s.d+s.b)
    ring

private lemma sum_sub (r s u v : Hermite) : (r-s)+(u-v) = (r+u)-(s+v) :=
  Hermite.ext (sub_add_sub_comm r.v s.v u.v v.v) (sub_add_sub_comm r.b s.b u.b v.b)
    (sub_add_sub_comm r.d s.d u.d v.d)

private lemma diff_sub (r s u v : Hermite) : (r-s)-(u-v) = (r-u)-(s-v) :=
  Hermite.ext (sub_sub_sub_comm r.v s.v u.v v.v) (sub_sub_sub_comm r.b s.b u.b v.b)
    (sub_sub_sub_comm r.d s.d u.d v.d)

private lemma radial_sub (t a x : ℝ) (r s : Hermite) :
    radial t a x (r-s) = radial t a x r - radial t a x s := by
  unfold radial
  rw [times_sub, times_sub, scale_sub, diff_sub]

private lemma linear_sub (c d a x : ℝ) (r s : Hermite) :
    c • (r-s) - d • timesX a x (r-s) =
      (c • r - d • timesX a x r) - (c • s - d • timesX a x s) := by
  rw [times_sub, scale_sub, scale_sub, diff_sub]

private lemma q_sub (t u T a x : ℝ) (r s p q : ℕ → Hermite) (m : ℕ) :
    qRow t u T a x (fun i => r i - p i) (fun i => s i - q i) m =
      qRow t u T a x r s m - qRow t u T a x p q m := by
  unfold qRow
  rw [radial_sub, linear_sub, linear_sub, scale_sub, scale_sub (1-t),
    scale_sub (m:ℝ), sum_sub, diff_sub]

private lemma y_sub (t u a x : ℝ) (r s w p q y : ℕ → Hermite) (k : ℕ) :
    yRow t u a x (fun i => r i - p i) (fun i => s i - q i) (fun i => w i - y i) k =
      yRow t u a x r s w k - yRow t u a x p q y k := by
  unfold yRow
  rw [times_sub, sum_sub, scale_sub, scale_sub, diff_sub]

private lemma cancelQ (r s w : Hermite) : r+s+w-(r+w) = s := by
  refine Hermite.ext ?_ ?_ ?_
  · change r.v+s.v+w.v-(r.v+w.v) = s.v; ring
  · change r.b+s.b+w.b-(r.b+w.b) = s.b; ring
  · change r.d+s.d+w.d-(r.d+w.d) = s.d; ring

private lemma cancelY (r s : Hermite) : r+s-s = r :=
  Hermite.ext (add_sub_cancel_right r.v s.v) (add_sub_cancel_right r.b s.b)
    (add_sub_cancel_right r.d s.d)

lemma Residual.defects (h : Residual D n K T a x p q y) (hn : 3 < (n:ℝ))
    (ha : a ∈ band n) (hx : x ∈ band n) (hne : x ≠ a) :
    Defects D (1/n) (√K/n) T a x
      (fun i => hermite a x (fun z => P n K T z i) - p i)
      (fun i => hermite a x (fun z => Q n K T z i) - q i)
      (fun i => hermite a x (fun z => Y n K T z i) - y i) := by
  refine ⟨h.degree_le, ?_, ?_, ?_, ?_, ?_⟩
  · simpa only [P_zero] using h.seedP
  · simpa only [Q_one] using h.seedQ
  · intro k hk
    rw [P_succ K T hn ha hx hne, h.exactP k hk, scale_sub, scale_sub, sum_sub]
  · intro k hk
    rw [y_sub, flip]
    refine le_trans (le_of_eq ?_) (h.rowY k hk)
    congr 2
    unfold yRow
    cases k with
    | zero =>
      simp only [Nat.cast_zero, zero_sub, neg_one_mul, ← sub_eq_add_neg, zero_mul, pow_zero,
        Y_one K T hn ha hx hne]
      exact Hermite.ext (by change (1:ℝ)-0*_ = 1; ring) (by change (0:ℝ)-0*_ = 0; ring)
        (by change (0:ℝ)-0*_ = 0; ring)
    | succ m =>
      simp only [Nat.cast_succ, add_sub_cancel_right, Nat.succ_sub_one]
      rw [Y_step K T hn ha hx hne, cancelY]
  · intro m hm
    rw [q_sub, flip]
    refine le_trans (le_of_eq ?_) (h.rowQ m hm)
    congr 2
    unfold qRow
    rw [Q_step K T hn ha hx hne, cancelQ]

end SphericalCovering.AngularLoss.Exterior.C16.Cone.Hermite
