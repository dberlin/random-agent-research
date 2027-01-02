module

public import ChartMass
public import Mathlib.Analysis.Calculus.SmoothSeries

@[expose] public section

namespace SphericalCovering.ChartGaussian.Moments.Mass.Taylor

open Finset Real TestData
open scoped Classical
noncomputable section

/-- The scaled `B`, `A` slopes and coupling in one row of the triangular system. -/
structure Row where
  b : ℝ
  g : ℝ
  w : ℝ

def Row.Safe (p : Row) := |p.b| < 1 ∧ |p.g| < 1

def Row.Solves (p : Row) (f l : ℝ → ℝ) := ∀ t, |t| < 1 →
  ∃ z, HasDerivAt f z t ∧ (1+p.b*t)*z = -(p.b/2)*f t - p.w * (l t / (1+p.g*t))

/-- `L` bounds the preceding row. This slightly weaker majorant test follows
from the square-root majorant in the paper, and uses no square roots. -/
def Row.Major (p : Row) (L M : ℝ) :=
  0 ≤ L ∧ 0 ≤ M ∧ |p.w| * L ≤ (1-|p.b|)*(1-|p.g|)*M

def Row.next (p : Row) (k : ℕ) (x h : ℝ) :=
  -(p.b/2 * (2*k+1) * x + p.w * h) / (k+1)

/-- The second component holds the coefficients of the preceding row
after geometric division. -/
def jet (p : Row) (y : ℝ) (v : ℕ → ℝ) : ℕ → ℝ × ℝ
  | 0 => (y, v 0)
  | k+1 => (p.next k (jet p y v k).1 (jet p y v k).2,
      v (k+1) - p.g * (jet p y v k).2)

def poly (u : ℕ → ℝ) (J : ℕ) (t : ℝ) := ∑ k ∈ range (J+1), u k * t^k

def tail (M : ℝ) (J : ℕ) (t : ℝ) := M * |t|^(J+1) / (1-|t|)

private def series (u : ℕ → ℝ) (t : ℝ) := ∑' k, u k * t^k

variable {p : Row} {M L t y : ℝ} {u v : ℕ → ℝ}

private theorem bounded (hs : p.Safe) (hm : p.Major L M) (hy : |y| ≤ M)
    (hv : ∀ k, |v k| ≤ L) (k : ℕ) :
    |(jet p y v k).1| ≤ M ∧ |(jet p y v k).2| ≤ L / (1-|p.g|) := by
  have hg := sub_pos.mpr hs.2
  have H : L + |p.g| * (L / (1-|p.g|)) = L / (1-|p.g|) := by field_simp; ring
  have hL := hm.1
  have hM := hm.2.1
  induction k with
  | zero =>
    refine ⟨hy, (hv 0).trans ?_⟩
    exact le_div_iff₀ hg |>.mpr (by nlinarith [abs_nonneg p.g])
  | succ k ih =>
    rw [jet]
    constructor
    · change |p.next k _ _| ≤ M
      rw [Row.next, abs_div, abs_neg, abs_of_pos (show 0 < (k:ℝ)+1 by positivity), div_le_iff₀ (by positivity)]
      apply (abs_add_le _ _).trans
      rw [abs_mul, abs_mul p.w]
      apply (add_le_add (mul_le_mul_of_nonneg_left ih.1 (abs_nonneg _))
        (mul_le_mul_of_nonneg_left ih.2 (abs_nonneg _))).trans
      have hw : |p.w| * (L / (1-|p.g|)) ≤ (1-|p.b|)*M := by
        rw [← mul_div_assoc, div_le_iff₀ hg]
        exact hm.2.2.trans_eq (by ring)
      rw [abs_mul, abs_div, abs_of_pos (by norm_num : (0:ℝ)<2),
        abs_of_pos (by positivity : (0:ℝ)<2*k+1)]
      linarith only [hw, mul_nonneg (abs_nonneg p.b) hM,
        mul_nonneg (Nat.cast_nonneg k) (mul_nonneg (sub_pos.mpr hs.1).le hM)]
    · apply (abs_sub _ _).trans
      rw [abs_mul, ← H]
      apply add_le_add (hv _)
      exact mul_le_mul_of_nonneg_left ih.2 (abs_nonneg _)

private theorem sums (hu : ∀ k, |u k| ≤ M) (ht : |t| < 1) : Summable fun k => u k * t^k := by
  apply Summable.of_norm_bounded ((summable_geometric_of_lt_one (abs_nonneg _) ht).mul_left M)
  intro k; rw [Real.norm_eq_abs, abs_mul, abs_pow]
  exact mul_le_mul_of_nonneg_right (hu _) (by positivity)

private theorem remainder (hu : ∀ k, |u k| ≤ M) (ht : |t| < 1) (J : ℕ) :
    |series u t - poly u J t| ≤ tail M J t := by
  unfold series poly tail
  rw [← (sums hu ht).sum_add_tsum_nat_add (J+1), add_sub_cancel_left]
  have H := (summable_geometric_of_lt_one (abs_nonneg _) ht).mul_left (M * |t|^(J+1))
  calc
    _ ≤ ∑' k, M * |t|^(J+1) * |t|^k := by
      rw [← Real.norm_eq_abs]
      have h := ((summable_nat_add_iff (J+1)).mpr (sums hu ht)).norm
      refine (norm_tsum_le_tsum_norm h).trans (h.tsum_le_tsum ?_ H)
      intro k; rw [Real.norm_eq_abs, abs_mul, abs_pow, pow_add, mul_comm (|t|^k), mul_assoc]
      exact mul_le_mul_of_nonneg_right (hu _) (by positivity)
    _ = _ := by rw [tsum_mul_left, tsum_geometric_of_lt_one (abs_nonneg _) ht, div_eq_mul_inv]

private theorem series_zero (u : ℕ → ℝ) : series u 0 = u 0 := by
  rw [series, tsum_eq_single 0 (fun k hk => by simp [zero_pow hk])]; simp

private theorem geom_pos {b : ℝ} (hb : |b| < 1) (ht : |t| < 1) : 0 < 1 + b*t := by
  have h : |b*t| < 1 := by
    rw [abs_mul]; exact (mul_le_of_le_one_right (abs_nonneg _) ht.le).trans_lt hb
  linarith [(abs_lt.mp h).1]

private def dx (u : ℕ → ℝ) (k : ℕ) (t : ℝ) := u k * k * t^(k-1)

private theorem geom_deriv {r : ℝ} (hr : 0 ≤ r) (hr' : r < 1) :
    Summable fun k : ℕ => M * k * r^(k-1) := by
  rw [← summable_nat_add_iff 1]
  have h := summable_pow_mul_geometric_of_norm_lt_one 1
    (show ‖r‖ < 1 by rw [Real.norm_of_nonneg hr]; exact hr')
  simpa only [Nat.cast_add, Nat.cast_one, Nat.add_sub_cancel, pow_one, add_mul, one_mul,
    mul_add, mul_assoc] using (h.add (summable_geometric_of_lt_one hr hr')).mul_left M

private theorem dx_le (hu : ∀ k, |u k| ≤ M) {r : ℝ} (ht : |t| ≤ r) (k : ℕ) :
    ‖dx u k t‖ ≤ M * k * r^(k-1) := by
  rw [dx, Real.norm_eq_abs, abs_mul, abs_mul, abs_pow, Nat.abs_cast]
  exact mul_le_mul (mul_le_mul_of_nonneg_right (hu _) (Nat.cast_nonneg _))
    (pow_le_pow_left₀ (abs_nonneg _) ht _) (by positivity)
    (mul_nonneg ((abs_nonneg _).trans (hu k)) (Nat.cast_nonneg _))

private theorem dx_sums (hu : ∀ k, |u k| ≤ M) (ht : |t| < 1) : Summable fun k => dx u k t :=
  Summable.of_norm_bounded (geom_deriv (abs_nonneg _) ht) (dx_le hu le_rfl)

private theorem series_deriv (hu : ∀ k, |u k| ≤ M) (ht : |t| < 1) :
    HasDerivAt (series u) (∑' k, dx u k t) t := by
  obtain ⟨r,hr,hr'⟩ := exists_between ht
  have hg (k : ℕ) (z : ℝ) (_ : z ∈ Set.Ioo (-r) r) :
      HasDerivAt (fun x => u k * x^k) (dx u k z) z := by
    simpa only [dx, mul_assoc, mul_one, Pi.pow_apply] using ((hasDerivAt_id' z).pow k).const_mul (u k)
  exact hasDerivAt_tsum_of_isPreconnected (geom_deriv ((abs_nonneg t).trans hr.le) hr')
    isOpen_Ioo isPreconnected_Ioo hg (fun k _ hz => dx_le hu (abs_lt.mpr hz).le k)
    (abs_lt.mp hr) (sums hu ht) (abs_lt.mp hr)

private theorem geom_div (hu : ∀ k, |u k| ≤ M) (hv : ∀ k, |v k| ≤ L) (ht : |t| < 1)
    (e : u 0 = v 0) (h : ∀ k, u (k+1) = v (k+1) - p.g * u k) (hs : p.Safe) :
    series u t = series v t / (1+p.g*t) := by
  have hv' := (summable_nat_add_iff 1).mpr (sums hv ht)
  have E : ∀ k, u (k+1) * t^(k+1) = v (k+1) * t^(k+1) - p.g*t * (u k*t^k) := by
    intro k; rw [h,pow_succ]; ring
  have he : series u t = series v t - p.g*t * series u t := by
    unfold series
    conv_lhs => rw [(sums hu ht).tsum_eq_zero_add]
    rw [(sums hv ht).tsum_eq_zero_add]
    simp only [E, hv'.tsum_sub ((sums hu ht).mul_left (p.g*t)), tsum_mul_left, e, pow_zero]
    ring
  rw [eq_div_iff (geom_pos hs.2 ht).ne']
  linarith only [he]

private theorem series_solves (hu : ∀ k, |u k| ≤ M)
    (hv : ∀ k, |v k| ≤ L) (e : ∀ k, u (k+1) = p.next k (u k) (v k))
    (ht : |t| < 1) :
    (1+p.b*t) * (∑' k, dx u k t) = -(p.b/2)*series u t - p.w*series v t := by
  have d := dx_sums hu ht
  have E : ∀ k, dx u (k+1) t =
      -(p.b/2)*(u k*t^k) - p.w*(v k*t^k) - p.b*t*dx u k t := by
    intro k
    rw [dx, e, Row.next, Nat.cast_succ, Nat.add_sub_cancel, div_mul_cancel₀ _ (by positivity)]
    cases k
    · simp [dx]; ring
    · rw [dx, Nat.add_sub_cancel, Nat.cast_succ, pow_succ]; ring
  have he : (∑' k, dx u k t) = -(p.b/2)*series u t - p.w*series v t - p.b*t*(∑' k, dx u k t) := by
    conv_lhs => rw [d.tsum_eq_zero_add]
    have h₁ := (sums hu ht).mul_left (-(p.b/2))
    have h₂ := (sums hv ht).mul_left p.w
    simp only [show dx u 0 t = 0 by simp [dx], zero_add, E, (h₁.sub h₂).tsum_sub (d.mul_left _),
      h₁.tsum_sub h₂, tsum_mul_left, series]
  linarith only [he]

private theorem unique {f g l : ℝ → ℝ} (hs : p.Safe) (hf : p.Solves f l)
    (hg : p.Solves g l) (h₀ : f 0 = g 0) (ht : |t| < 1) : f t = g t := by
  let H := fun z => √(1+p.b*z) * (f z - g z)
  have hd (z : ℝ) (hz : z ∈ Set.Ioo (-1) 1) : HasDerivAt H 0 z := by
    have h := abs_lt.mpr hz
    obtain ⟨x, hx, ex⟩ := hf z h
    obtain ⟨y, hy, ey⟩ := hg z h
    have hp := geom_pos hs.1 h
    have he := ((((hasDerivAt_id' z).const_mul p.b).const_add 1).sqrt hp.ne').mul (hx.sub hy)
    convert he using 1
    simp only [mul_one, Pi.sub_apply]
    field_simp
    rw [sq_sqrt hp.le]
    linarith only [ex,ey]
  have h := isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
    (fun z hz => (hd z hz).differentiableAt.differentiableWithinAt)
    (fun z hz => (hd z hz).deriv) (abs_lt.mp ht) (show (0:ℝ) ∈ Set.Ioo (-1) 1 by norm_num)
  simp only [H, h₀, sub_self, mul_zero] at h
  exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left (sqrt_pos.mpr (geom_pos hs.1 ht)).ne')

/-- Real-variable proof of convergence: the recurrence bounds every
coefficient, so the series solves the ODE and uniqueness identifies it. -/
private theorem jet_sound (hs : p.Safe) (hm : p.Major L M) (hy : |y| ≤ M)
    (hv : ∀ k, |v k| ≤ L) {f l : ℝ → ℝ} (hf : p.Solves f l) (h₀ : f 0 = y)
    (hl : ∀ z, |z| < 1 → l z = series v z) (ht : |t| < 1) :
    f t = series (fun k => (jet p y v k).1) t := by
  let x := fun k => (jet p y v k).1
  let h := fun k => (jet p y v k).2
  have hx : ∀ k, |x k| ≤ M := fun k => (bounded hs hm hy hv k).1
  have hh : ∀ k, |h k| ≤ L/(1-|p.g|) := fun k => (bounded hs hm hy hv k).2
  refine unique hs hf ?_ (by rw [series_zero, h₀]; rfl) ht
  intro z hz
  refine ⟨_,series_deriv hx hz,?_⟩
  rw [hl z hz, ← geom_div (p := p) hh hv hz rfl (fun k => by simp only [h,jet]) hs]
  exact series_solves (p := p) hx hh (fun k => by simp only [h, jet]) hz

variable {n J : ℕ} {c r : ℝ}

/-- The three ratios in the scaled Schläfli ODE. The coupling is omitted
in dimensions zero and one. -/
def row (n : ℕ) (c r : ℝ) : Row where
  b := ((n:ℝ)-1)*r/B n c
  g := if n < 2 then 0 else ((n:ℝ)-2)*r/B (n-1) c
  w := if n < 2 then 0 else (n:ℝ)*(n-1)*r/(4*π*B n c*B (n-1) c)

def scaled (n : ℕ) (j : Bool) (c r t : ℝ) := X n j (c+r*t)

private theorem B_scaled (hc : Valid n c) (r t : ℝ) :
    B n (c+r*t) = B n c * (1+(row n c r).b*t) := by
  rw [row, mul_add, mul_one, ← mul_assoc, mul_div_cancel₀ _ hc.2.ne']
  unfold B; ring

private theorem shift_valid (hc : Valid n c) (hr : |r| < 1-c) (hs : (row n c r).Safe)
    (ht : |t| < 1) : Valid n (c+r*t) := by
  refine ⟨?_, ?_⟩
  · have h : |r*t| ≤ |r| := by rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) ht.le
    linarith only [hr, h, le_abs_self (r*t)]
  · rw [B_scaled hc]; exact mul_pos hc.2 (geom_pos hs.1 ht)

private theorem scaled_solves (hc : Valid (n+2) c) (hr : |r| < 1-c)
    (hs : (row (n+2) c r).Safe) (j : Bool) :
    (row (n+2) c r).Solves (scaled (n+2) j c r) (scaled n j c r) := by
  intro z hz
  have hv := shift_valid hc hr hs hz
  have h := (X_deriv hv j).comp z (((hasDerivAt_id' z).const_mul r).const_add c)
  refine ⟨_,h,?_⟩
  have h1 := hc.2
  have h2 := hc.prev.2
  have h3 := hv.2
  have h4 := hv.prev.2
  have e : (row (n+2) c r).g = (row (n+1) c r).b := by
    simp only [row, show ¬ n+2 < 2 by omega, ite_false, show n+2-1 = n+1 by omega]
    push_cast; ring
  rw [e, show 1+(row (n+1) c r).b*z = B (n+1) (c+r*z) / B (n+1) c by
    rw [B_scaled hc.prev]; field_simp,
    show 1+(row (n+2) c r).b*z = B (n+2) (c+r*z) / B (n+2) c by
    rw [B_scaled hc]; field_simp]
  simp only [scaled, row, show ¬ n+2 < 2 by omega, ite_false, show n+2-1 = n+1 by omega,
    Nat.cast_add, Nat.cast_ofNat]
  field_simp
  ring

private theorem small_solves (hn : n ≤ 1) (hc : Valid n c) (hr : |r| < 1-c)
    (hs : (row n c r).Safe) (j : Bool) :
    (row n c r).Solves (scaled n j c r) (fun _ => 0) := by
  intro z hz
  let K := (if j then 2*(n:ℝ) else 1) / 2^n
  have e (u : ℝ) (hu : |u| < 1) : scaled n j c r u = K / √(B n (c+r*u)) := by
    have hv := shift_valid hc hr hs hu
    rw [eq_div_iff (sqrt_pos.mpr hv.2).ne',mul_comm]
    exact Y_small hn hv.1 j
  have hd : HasDerivAt (fun x => B n (c+r*x)) (((n:ℝ)-1)*r) z := by
    simpa only [B, mul_one] using
      ((((hasDerivAt_id' z).const_mul r).const_add c).const_mul ((n:ℝ)-1)).const_add 1
  have hb := (shift_valid hc hr hs hz).2
  have hd' := (hasDerivAt_const z K).div (hd.sqrt hb.ne') (sqrt_pos.mpr hb).ne'
  refine ⟨_,hd'.congr_of_eventuallyEq ?_,?_⟩
  · filter_upwards [((isOpen_lt continuous_abs continuous_const).mem_nhds hz)] with u hu
    exact e u hu
  rw [e z hz, show 1+(row n c r).b*z = B n (c+r*z) / B n c by
    rw [B_scaled hc]; have := hc.2; field_simp]
  have := hc.2
  simp only [row, zero_div, mul_zero, sub_zero, zero_mul]
  rw [sq_sqrt hb.le]
  field_simp
  ring

/-- Finite replay: each row supplies only two arrays of scalar intervals
and a coefficient majorant. Only entries through degree `J` are inspected. -/
structure Data where
  x : ℕ → Enclosure
  h : ℕ → Enclosure
  M : ℝ

def empty : Data := ⟨fun _ => ⟨0,0⟩, fun _ => ⟨0,0⟩, 0⟩

def Fits (I : Enclosure) (a : ℝ) (K : Enclosure) (b : ℝ) (O : Enclosure) :=
  O.lo ≤ I.lower a + K.lower b ∧ -(I.lower (-a) + K.lower (-b)) ≤ O.hi

private theorem fits {I K O : Enclosure} {x z a b : ℝ} (hf : Fits I a K b O)
    (hi : I.Contains x) (hk : K.Contains z) : O.Contains (x*a + z*b) := by
  refine ⟨hf.1.trans (add_le_add (Enclosure.lower_le hi _) (Enclosure.lower_le hk _)), ?_⟩
  exact le_trans (by linarith only [Enclosure.lower_le hi (-a), Enclosure.lower_le hk (-b)]) hf.2

def Covers (I K : Enclosure) := K.lo ≤ I.lo ∧ I.hi ≤ K.hi

theorem covers {I K : Enclosure} {x : ℝ} (hc : Covers I K) (hi : I.Contains x) :
    K.Contains x := ⟨hc.1.trans hi.1,hi.2.trans hc.2⟩

structure Check (J : ℕ) (p : Row) (prev d : Data) : Prop where
  safe : p.Safe
  major : p.Major prev.M d.M
  init : -d.M ≤ (d.x 0).lo ∧ (d.x 0).hi ≤ d.M
  start : Covers (prev.x 0) (d.h 0)
  quotient : ∀ k < J, Fits (prev.x (k+1)) 1 (d.h k) (-p.g) (d.h (k+1))
  coeff : ∀ k < J, Fits (d.x k) (-(p.b/2*(2*k+1))/(k+1)) (d.h k) (-p.w/(k+1)) (d.x (k+1))

private def Represents (J : ℕ) (d : Data) (f : ℝ → ℝ) := ∃ u : ℕ → ℝ,
  (∀ k, |u k| ≤ d.M) ∧ (∀ k ≤ J, (d.x k).Contains (u k)) ∧
  ∀ z, |z| < 1 → f z = series u z

private theorem empty_rep (J : ℕ) : Represents J empty (fun _ => 0) :=
  ⟨fun _ => 0, fun _ => by simp [empty], fun _ _ => ⟨le_rfl,le_rfl⟩, fun _ _ => by simp [series]⟩

private theorem check_sound {d prev : Data} {f l : ℝ → ℝ} (hc : Check J p prev d)
    (hf : p.Solves f l) (hi : (d.x 0).Contains (f 0)) (hp : Represents J prev l) :
    Represents J d f := by
  obtain ⟨v,hv,hm,hl⟩ := hp
  have hy := abs_le.mpr (And.intro (hc.init.1.trans hi.1) (hi.2.trans hc.init.2))
  refine ⟨fun k => (jet p (f 0) v k).1, fun k => (bounded hc.safe hc.major hy hv k).1,
    ?_, fun z hz => jet_sound hc.safe hc.major hy hv hf rfl hl hz⟩
  have h k (hk : k ≤ J) : (d.x k).Contains (jet p (f 0) v k).1 ∧
      (d.h k).Contains (jet p (f 0) v k).2 := by
    induction k with
    | zero => exact ⟨hi, covers hc.start (hm 0 hk)⟩
    | succ k ih =>
      obtain ⟨hx,hh⟩ := ih (by omega)
      rw [jet]
      constructor
      · convert fits (hc.coeff k hk) hx hh using 1
        unfold Row.next; ring
      · convert fits (hc.quotient k hk) (hm _ hk) hh using 1
        ring
  exact fun k hk => (h k hk).1

/-- Evaluation at a step or target includes the tail of that step. -/
def Data.eval (d : Data) (J : ℕ) (z : ℝ) : Enclosure :=
  ⟨(∑ k ∈ range (J+1), (d.x k).lower (z^k)) - tail d.M J z,
    -(∑ k ∈ range (J+1), (d.x k).lower (-(z^k))) + tail d.M J z⟩

private theorem eval_mem {f : ℝ → ℝ} {d : Data} (h : Represents J d f) (ht : |t| < 1) :
    (d.eval J t).Contains (f t) := by
  obtain ⟨u,hu,hx,hf⟩ := h
  have h₁ : (∑ k ∈ range (J+1), (d.x k).lower (t^k)) ≤ poly u J t :=
    sum_le_sum fun k hk => Enclosure.lower_le (hx k (Nat.le_of_lt_succ (mem_range.mp hk))) _
  have h₂ : (∑ k ∈ range (J+1), (d.x k).lower (-(t^k))) ≤ -poly u J t := by
    unfold poly
    rw [← sum_neg_distrib]
    refine sum_le_sum fun k hk => ?_
    rw [← mul_neg]
    exact Enclosure.lower_le (hx k (Nat.le_of_lt_succ (mem_range.mp hk))) _
  obtain ⟨hl,hr⟩ := abs_le.mp (remainder hu ht J)
  rw [hf t ht]
  unfold Enclosure.Contains Data.eval
  constructor <;> linarith only [h₁,h₂,hl,hr]

/-- A panel may be shared across every requested dimension of one parity.
Its arrays outside `m ≤ N`, `k ≤ J` never enter the tests. -/
structure Panel where
  c : ℝ
  r : ℝ
  J : ℕ
  d : Bool → ℕ → Data

def Active (N m : ℕ) := m ≤ N ∧ m % 2 = N % 2

structure Panel.Ready (P : Panel) (N : ℕ) : Prop where
  radius : |P.r| < 1-P.c
  valid : ∀ m, Active N m → Valid m P.c
  rows : ∀ j m, Active N m → Check P.J (row m P.c P.r)
    (if m < 2 then empty else P.d j (m-2)) (P.d j m)

def Panel.eval (P : Panel) (j : Bool) (m : ℕ) (z : ℝ) :=
  (P.d j m).eval P.J z

/-- All fields inspect finite scalar data: start at zero, certify the rows,
then pass the evaluated intervals including the geometric errors to the
next panel. There is no hypothesis on the unknown mass functions. -/
inductive Chain (N : ℕ) : Panel → Prop
  | start (P : Panel) (ready : P.Ready N) (center : P.c = 0)
      (init : ∀ j m, Active N m →
        ((P.d j m).x 0).Contains ((if j then 2*(m:ℝ) else 1) / 2^m)) : Chain N P
  | step {P : Panel} (prior : Chain N P) (Q : Panel) (ready : Q.Ready N)
      (z : ℝ) (small : |z| < 1) (center : Q.c = P.c + P.r*z)
      (propagate : ∀ j m, Active N m → Covers (P.eval j m z) ((Q.d j m).x 0)) : Chain N Q

variable {N : ℕ} {P : Panel} {j : Bool}

private def Accurate (N : ℕ) (P : Panel) :=
  ∀ j m, Active N m → Represents P.J (P.d j m) (scaled m j P.c P.r)

private theorem accurate_of_init (ready : P.Ready N)
    (hi : ∀ j m, Active N m → ((P.d j m).x 0).Contains (X m j P.c)) :
    Accurate N P := by
  intro j m hm
  have hx (k : ℕ) (hk : Active N k) :
      ((P.d j k).x 0).Contains (scaled k j P.c P.r 0) := by
    simpa only [scaled, mul_zero, add_zero] using hi j k hk
  have base (k : ℕ) (hk : Active N k) (hk' : k ≤ 1) :
      Represents P.J (P.d j k) (scaled k j P.c P.r) := by
    have h := ready.rows j k hk
    rw [ite_eq_left (show k < 2 by omega)] at h
    exact check_sound h (small_solves hk' (ready.valid k hk) ready.radius h.safe j)
      (hx k hk) (empty_rep _)
  induction m using Nat.twoStepInduction with
  | zero => exact base _ hm (by decide)
  | one => exact base _ hm (by decide)
  | more k ih _ =>
    have h := ready.rows j (k+2) hm
    rw [ite_eq_right (show ¬ k+2 < 2 by omega), Nat.add_sub_cancel] at h
    have hk : Active N k := by unfold Active at *; omega
    exact check_sound h (scaled_solves (ready.valid _ hm) ready.radius h.safe j)
      (hx _ hm) (ih hk)

private theorem Chain.accurate (h : Chain N P) : Accurate N P := by
  induction h with
  | start P ready center init =>
    apply accurate_of_init ready
    intro j m hm
    rw [center, X_zero]
    exact init j m hm
  | @step P prior Q ready z small center propagate ih =>
    apply accurate_of_init ready
    intro j m hm
    rw [center]
    exact covers (propagate j m hm) (eval_mem (ih j m hm) small)

/-- Soundness for the propagated normalized Gaussian solution, at every
target in the panel. -/
theorem Chain.sound (h : Chain N P) (hn : Active N n) (ht : |t| < 1) (j : Bool) :
    (P.eval j n t).Contains (X n j (P.c+P.r*t)) :=
  eval_mem (h.accurate j n hn) ht

theorem Chain.valid (h : Chain N P) (hn : Active N n) (ht : |t| < 1) :
    Valid n (P.c+P.r*t) := by
  have ready : P.Ready N := by cases h <;> assumption
  exact shift_valid (ready.valid n hn) ready.radius (ready.rows false n hn).safe ht

/-- Conversion of both normalized rows into a base input for the moment
recurrence. `s` is the original common diagonal and `z` the off-diagonal
entry divided by it. -/
def Panel.MassCheck (P : Panel) (n : ℕ) (j : Bool) (t s : ℝ) (I : Enclosure) :=
  let w := (√s ^ n)⁻¹ / factor n (P.c+P.r*t)
  Fits (P.eval j n t) w (P.eval false n t) (if j then -n * w else 0) I

theorem Chain.mass_mem (h : Chain N P) (hn : Active N n) (ht : |t| < 1)
    {m a : ℝ} (hd : 0 < m+a) (hz : a/(m+a) = P.c+P.r*t)
    {I : Enclosure} (hi : P.MassCheck n j t (m+a) I) :
    I.Contains (mass m a n j) := by
  have hp := (h.valid hn ht).1
  have hf : 0 < factor n (P.c+P.r*t) := by unfold factor; positivity
  rw [mass_scale _ _ hd, hz]
  change I.Contains ((√(m+a)^n)⁻¹ * rawMass n j (P.c+P.r*t))
  convert fits hi (h.sound hn ht j) (h.sound hn ht false) using 1
  cases j <;> simp only [X, link, ite_true, Bool.false_eq_true, ite_false, add_zero,
    mul_zero] <;> field_simp
  ring

theorem Chain.tower_mem (h : Chain N P) (hn : Active N n) (ht : |t| < 1)
    {I : Enclosure}
    (hi : Fits (P.eval j n t) (√(B n (P.c+P.r*t))) (P.eval false n t) 0 I) :
    I.Contains (tower j n (P.c+P.r*t)) := by
  rw [← Y_eq_tower (h.valid hn ht), Y]
  rw [mul_comm]
  simpa only [mul_zero, add_zero] using fits hi (h.sound hn ht j) (h.sound hn ht false)

/-- The `D`-denominator majorant used in the chart certificates implies
both scalar tests used by the coefficient proof. Here `b,a` are the values
of `B,A` at the center, `s,q` their scaled increments and `f` the coupling
before division by `A B`. -/
theorem major_of_sqrt {b a s q f Y : ℝ}
    (hb : |s| < b) (ha : |q| < a) (hy : 0 ≤ Y) (hl : 0 ≤ L)
    (h : (Y * √b + |f| * L / ((a-|q|) * √(b-|s|))) / √(b-|s|) ≤ M) :
    Y ≤ M ∧ Row.Safe ⟨s/b, q/a, f/(a*b)⟩ ∧ Row.Major ⟨s/b, q/a, f/(a*b)⟩ L M := by
  have hb' := (abs_nonneg _).trans_lt hb
  have ha' := (abs_nonneg _).trans_lt ha
  have hx := sub_pos.mpr hb
  have hz := sub_pos.mpr ha
  have hd := sqrt_pos.mpr hx
  rw [div_le_iff₀ hd] at h
  have hy' : Y ≤ M := by
    apply le_of_mul_le_mul_right _ hd
    have h₁ := mul_le_mul_of_nonneg_left (sqrt_le_sqrt (sub_le_self b (abs_nonneg s))) hy
    exact h₁.trans ((le_add_of_nonneg_right (by positivity)).trans h)
  have hm := hy.trans hy'
  refine ⟨hy', ?_, hl, hm, ?_⟩
  · simp only [Row.Safe, abs_div, abs_of_pos hb', abs_of_pos ha', div_lt_one hb', div_lt_one ha']
    exact ⟨hb,ha⟩
  have h₂ := (le_add_of_nonneg_left (mul_nonneg hy (sqrt_nonneg b))).trans h
  rw [div_le_iff₀ (by positivity : 0 < (a-|q|) * √(b-|s|))] at h₂
  rw [show M * √(b-|s|) * ((a-|q|) * √(b-|s|)) = M * (a-|q|) * (b-|s|) by
    linear_combination M * (a-|q|) * sq_sqrt hx.le] at h₂
  simp only [abs_div, abs_mul, abs_of_pos hb', abs_of_pos ha']
  field_simp
  linarith only [h₂]

end
end SphericalCovering.ChartGaussian.Moments.Mass.Taylor
