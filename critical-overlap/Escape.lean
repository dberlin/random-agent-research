module
public import CriticalRates

@[expose] public section
namespace CriticalOverlap
noncomputable section
open Finset Real Filter
open scoped Classical Topology

namespace Walk
variable {α : Type} [Fintype α] (p : Walk α)

/-- Headroom stays in the closed strip `[0,A]`, including both endpoints in time. -/
def inStrip (n : ℕ) (A h : ℝ) (x : Fin n → α) : Prop :=
  ∀ t : Fin (n+1), h + (∑ i : Fin n with i.val < t.val, p.z (x i)) ∈ Set.Icc 0 A

def stripProb (n : ℕ) (A h : ℝ) := p.avg n fun x => if p.inStrip n A h x then 1 else 0

private lemma avg_split (m n : ℕ) (f : (Fin (m+n) → α) → ℝ) :
    p.avg (m+n) f = p.avg m (fun x => p.avg n (fun y => f (Fin.append x y))) := by
  rw [avg, ← Equiv.sum_comp (Fin.appendEquiv m n), Fintype.sum_prod_type, avg]
  refine sum_congr rfl fun x _ => ?_
  rw [avg, mul_sum]
  refine sum_congr rfl fun y _ => ?_
  change (∏ i, p.w (Fin.append x y i)) * f (Fin.append x y) = _
  rw [Fin.prod_univ_add]
  simp [mul_assoc]

private lemma prefix_sum {m n : ℕ} (x : Fin m → α) (y : Fin n → α) (t : Fin (m+1)) :
    (∑ i : Fin (m+n) with i.val < t.val, p.z (Fin.append x y i)) =
      ∑ i : Fin m with i.val < t.val, p.z (x i) := by
  have h (i : Fin n) : ¬ m + i.val < t.val := by omega
  rw [sum_filter, Fin.sum_univ_add, sum_filter]
  simp [h]

private lemma strip_split {m n : ℕ} {A h : ℝ} {x : Fin m → α} {y : Fin n → α}
    (hs : p.inStrip (m+n) A h (Fin.append x y)) :
    p.inStrip m A h x ∧ p.inStrip n A (h + p.pos m x) y := by
  constructor
  · intro t
    rw [← p.prefix_sum x y t]
    exact hs ⟨t.val, by omega⟩
  · intro t
    have he : (∑ i : Fin (m+n) with i.val < m + t.val, p.z (Fin.append x y i)) =
        p.pos m x + ∑ i : Fin n with i.val < t.val, p.z (y i) := by
      have hlt (i : Fin m) : i.val < m + t.val := by omega
      rw [sum_filter, Fin.sum_univ_add, sum_filter]
      simp [hlt, pos]
    rw [add_assoc, ← he]
    exact hs ⟨m + t.val, by omega⟩

/-- Uniform bounds for a fresh suffix apply after any surviving prefix,
with the actual headroom at the split as starting point. -/
lemma stripProb_add_le (m n : ℕ) (A h q : ℝ) (hq : ∀ u, p.stripProb n A u ≤ q) :
    p.stripProb (m+n) A h ≤ q * p.stripProb m A h := by
  rw [stripProb, avg_split, stripProb, ← avg_mul]
  apply avg_mono
  intro x
  by_cases hx : p.inStrip m A h x
  · rw [ite_eq_left hx, mul_one]
    refine le_trans ?_ (hq (h + p.pos m x))
    apply avg_mono
    intro y
    split_ifs with hs ht <;> first | exact le_rfl | exact zero_le_one | exact (ht (p.strip_split hs).2).elim
  · have hf (y : Fin n → α) : ¬p.inStrip (m+n) A h (Fin.append x y) :=
      fun hs => hx (p.strip_split hs).1
    simp [hx, hf]

/-- No central limit theorem is needed: at any starting point in the strip,
the half-line survival bound gives a factor of two per diffusive block. -/
theorem stripProb_blocks : ∃ D : ℝ, 0 < D ∧ ∀ A : ℝ, 0 ≤ A →
    ∃ b : ℕ, 0 < b ∧ (b:ℝ) ≤ D * (1 + A^2) ∧ ∀ j k : ℕ, j*b ≤ k → ∀ h : ℝ,
      p.stripProb k A h ≤ (1/2 : ℝ)^j := by
  obtain ⟨C, hC, hu⟩ := p.half_line
  refine ⟨8*C^2+1, by positivity, fun A hA => ?_⟩
  let b := ⌈(2*C*(1+A))^2⌉₊
  have hb : 0 < b := Nat.ceil_pos.mpr (by positivity)
  refine ⟨b, hb, ?_, ?_⟩
  · refine (Nat.ceil_lt_add_one (sq_nonneg (2*C*(1+A)))).le.trans ?_
    linarith only [mul_nonneg (sq_nonneg C) (sq_nonneg (1-A)), sq_nonneg A]
  have step (h : ℝ) : p.stripProb b A h ≤ 1/2 := by
    by_cases hh : h ∈ Set.Icc 0 A
    · have hl : p.stripProb b A h ≤ p.survive b h := by
        apply avg_mono
        intro x
        unfold alive
        split_ifs with hs ha <;> first | exact le_rfl | exact zero_le_one | exact (ha (fun t => (hs t).1)).elim
      refine hl.trans ?_
      apply le_of_mul_le_mul_right _ (show 0 < √(b:ℝ) by positivity)
      have hr : 2*C*(1+A) ≤ √(b:ℝ) := le_sqrt_of_sq_le (Nat.le_ceil _)
      linarith only [hu b h hh.1, hr, mul_le_mul_of_nonneg_left hh.2 hC.le]
    · have hf (x : Fin b → α) : ¬p.inStrip b A h x := fun hs => hh (by simpa using hs 0)
      norm_num [stripProb, hf]
  intro j
  induction j with
  | zero =>
    intro k _ h
    rw [pow_zero, ← p.avg_const k 1]
    apply avg_mono
    intro x
    split <;> norm_num
  | succ j ih =>
    intro k hk h
    rw [Nat.succ_mul] at hk
    obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le (show b ≤ k by omega)
    rw [pow_succ, mul_comm, add_comm b r]
    exact (p.stripProb_add_le r b A h _ step).trans
      (mul_le_mul_of_nonneg_left (ih r (by omega) h) (by norm_num))

/-- Uniform also at width zero and for a final incomplete block. -/
theorem stripProb_le_exp : ∃ c : ℝ, 0 < c ∧ ∀ (k : ℕ) (A h : ℝ), 0 ≤ A →
    p.stripProb k A h ≤ 2 * exp (-(c * k / (1 + A^2))) := by
  obtain ⟨D, hD, blocks⟩ := p.stripProb_blocks
  have hlog : 0 < log 2 := log_pos (by norm_num)
  refine ⟨log 2 / D, by positivity, fun k A h hA => ?_⟩
  obtain ⟨b, hb, hsize, hprob⟩ := blocks A hA
  let j := k / b
  refine (hprob j k (Nat.div_mul_le_self k b) h).trans ?_
  have ht : (k:ℝ) ≤ (b:ℝ) * (j+1:ℝ) := by exact_mod_cast (Nat.lt_mul_div_succ k hb).le
  have hbound : log 2 / D * k / (1 + A^2) ≤ log 2 * (j+1:ℝ) := by
    rw [div_le_iff₀ (by positivity), div_mul_eq_mul_div, div_le_iff₀ hD]
    exact (mul_le_mul_of_nonneg_left (ht.trans (mul_le_mul_of_nonneg_right hsize
      (by positivity))) hlog.le).trans_eq (by ring)
  calc
    _ = exp (j * (-log 2)) := by rw [exp_nat_mul, exp_neg, exp_log (by norm_num), one_div]
    _ ≤ exp (log 2 + -(log 2 / D * k / (1 + A^2))) := exp_le_exp.mpr (by linarith)
    _ = _ := by rw [exp_add, exp_log (by norm_num)]

/-- Joint probability of zero-barrier survival through `n` and no exit from
`[0,A]` through `k`. On survival only the upper headroom constraint remains. -/
def noExitMass (n k : ℕ) (A : ℝ) := p.avg n fun x =>
  if p.above n 0 x ∧ ∀ t : Fin (n+1), t.val ≤ k →
    (∑ i : Fin n with i.val < t.val, p.z (x i)) ≤ A then 1 else 0

lemma noExitMass_le {n k : ℕ} (hk : k ≤ n) (A : ℝ) :
    p.noExitMass n k A ≤ p.stripProb k A 0 := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [noExitMass, avg_split, stripProb]
  apply avg_mono
  intro x
  rw [← p.avg_const r (if p.inStrip k A 0 x then 1 else 0)]
  apply avg_mono
  intro y
  split_ifs with he hx <;> try first | exact le_rfl | exact zero_le_one
  exfalso
  apply hx
  intro t
  rw [← p.prefix_sum x y t]
  let u : Fin (k+r+1) := ⟨t.val, by omega⟩
  exact ⟨he.1 u, by rw [zero_add]; exact he.2 u (show t.val ≤ k by omega)⟩

private lemma noExitMass_nonneg (n k : ℕ) (A : ℝ) : 0 ≤ p.noExitMass n k A := by
  rw [← p.avg_const n 0]
  apply avg_mono
  intro x
  split <;> norm_num

/-- The time and width used for the zero-barrier reduction. Eventually the
cutoff lies inside the observation window, and the decay beats any power. -/
private lemma cutoff_bound {c : ℝ} (hc : 0 < c) (d : ℕ) :
    ∀ᶠ n : ℕ in atTop, ⌈(log (n:ℝ))^8⌉₊ ≤ n ∧
      (d:ℝ) * log (n:ℝ) ≤ c * ⌈(log (n:ℝ))^8⌉₊ / (1 + ((log (n:ℝ))^2)^2) := by
  have hlim := (tendsto_pow_log_div_mul_add_atTop 1 0 8 one_ne_zero).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  have hl := tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [eventually_gt_atTop 0, hlim.eventually (gt_mem_nhds zero_lt_one),
    hl.eventually (eventually_ge_atTop 1), hl.eventually (eventually_ge_atTop (2*d/c))]
    with n hn hcut h1 hd
  let l := log (n:ℝ)
  change 1 ≤ l at h1
  change 2*d/c ≤ l at hd
  have hl0 : 0 ≤ l := zero_le_one.trans h1
  constructor
  · rw [Nat.ceil_le]
    simp only [Function.comp_apply, one_mul, add_zero] at hcut
    simpa using ((div_lt_iff₀ (show 0 < (n:ℝ) by positivity)).mp hcut).le
  rw [le_div_iff₀ (by positivity)]
  calc
    _ ≤ (d:ℝ) * l * (2*l^4) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      linarith only [one_le_pow₀ (n := 4) h1]
    _ = 2*d * l^5 := by ring
    _ ≤ l*c * l^5 := mul_le_mul_of_nonneg_right ((div_le_iff₀ hc).mp hd) (by positivity)
    _ = c * l^6 := by ring
    _ ≤ c * ⌈l^8⌉₊ := mul_le_mul_of_nonneg_left
      ((pow_le_pow_right₀ h1 (by decide : 6 ≤ 8)).trans (Nat.le_ceil _)) hc.le

/-- Even after conditioning on survival through `n`, the exceptional class
is smaller than every inverse power of `n`. -/
theorem noExit_conditional_decay (d : ℕ) :
    Tendsto (fun n : ℕ => (n:ℝ)^d *
      (p.noExitMass n ⌈(log (n:ℝ))^8⌉₊ ((log (n:ℝ))^2) / p.survive n 0)) atTop (𝓝 0) := by
  obtain ⟨c, hc, hstrip⟩ := p.stripProb_le_exp
  obtain ⟨a, _, ha, _, hsurv⟩ := p.survival_order
  have hpos (n : ℕ) (hn : 0 < n) : 0 < p.survive n 0 :=
    pos_of_mul_pos_left (ha.trans_le (hsurv n hn).1) (sqrt_nonneg _)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    ((tendsto_natCast_atTop_atTop (R := ℝ)).const_div_atTop (2/a))
  · filter_upwards [eventually_gt_atTop 0] with n hn
    exact mul_nonneg (by positivity) (div_nonneg (p.noExitMass_nonneg _ _ _) (hpos n hn).le)
  filter_upwards [eventually_gt_atTop 0, cutoff_bound hc (d+2)] with n hn hcut
  have hn0 : 0 < (n:ℝ) := by positivity
  have hn1 : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have hs := hpos n hn
  have ha' : a ≤ p.survive n 0 * n := by
    refine (hsurv n hn).1.trans (mul_le_mul_of_nonneg_left ?_ hs.le)
    nlinarith [sq_sqrt hn0.le]
  have hmass := (p.noExitMass_le hcut.1 _).trans
    (hstrip _ _ 0 (sq_nonneg _)) |>.trans
      (mul_le_mul_of_nonneg_left (exp_le_exp.mpr (neg_le_neg hcut.2)) (by norm_num))
  rw [exp_neg, exp_nat_mul, exp_log hn0, pow_add] at hmass
  refine (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hmass hs.le)
    (pow_nonneg hn0.le d)).trans ?_
  change _ ≤ 2/a/(n:ℝ)
  field_simp
  linarith only [ha']

end Walk

namespace CriticalSource
variable (s : CriticalSource)

/-- Conditional mass of paths that never leave `[-A,0]` in the first `k`
steps, under the original input and mask conditioned on a nonpositive peak. -/
def noExitFraction (n k : ℕ) (A : ℝ) :=
  (average (s.mask n) fun m => prob (s.law n) fun x =>
    peak (s.law n) m x ≤ 0 ∧ ∀ t : Time n, t.val ≤ k → -A ≤ score (s.law n) m x t) /
  (average (s.mask n) fun m => prob (s.law n) fun x => peak (s.law n) m x ≤ 0)

lemma noExitFraction_eq (n k : ℕ) (A : ℝ) :
    s.noExitFraction n k A = s.walk.noExitMass n k A / s.walk.survive n 0 := by
  rw [noExitFraction, peak_survival, Walk.noExitMass, ← average_letters]
  congr 1
  refine congrArg (average (s.mask n)) (funext fun m => ?_)
  rw [prob, expect]
  refine sum_congr rfl fun x _ => ?_
  simp only [above_iff, prefix_steps, neg_le, mul_ite, mul_one, mul_zero]
  split <;> rfl

theorem noExitFraction_decay (d : ℕ) :
    Tendsto (fun n : ℕ => (n:ℝ)^d *
      s.noExitFraction n ⌈(log (n:ℝ))^8⌉₊ ((log (n:ℝ))^2)) atTop (𝓝 0) := by
  simp only [noExitFraction_eq]
  exact s.walk.noExit_conditional_decay d

/-- The exceptional class's weighted log-density bound vanishes, with
zero contribution when the class is empty. -/
theorem noExit_entropy_bound :
    Tendsto (fun n : ℕ =>
      let q := s.noExitFraction n ⌈(log (n:ℝ))^8⌉₊ ((log (n:ℝ))^2)
      q * (-log (s.walk.survive n 0) + log (1/q))) atTop (𝓝 0) := by
  let q (n : ℕ) := s.noExitFraction n ⌈(log (n:ℝ))^8⌉₊ ((log (n:ℝ))^2)
  change Tendsto (fun n => q n * (-log (s.walk.survive n 0) + log (1/q n))) atTop (𝓝 0)
  have hq : Tendsto q atTop (𝓝 0) := by simpa [q] using s.noExitFraction_decay 0
  have hnq : Tendsto (fun n : ℕ => (n:ℝ) * q n) atTop (𝓝 0) := by
    simpa [q] using s.noExitFraction_decay 1
  obtain ⟨a, _, ha, _, hsurv⟩ := s.walk.survival_order
  have bounds (n : ℕ) (hn : 0 < n) :
      0 < s.walk.survive n 0 ∧ 0 ≤ q n := by
    have hs := pos_of_mul_pos_left (ha.trans_le (hsurv n hn).1) (sqrt_nonneg _)
    refine ⟨hs, ?_⟩
    unfold q
    rw [noExitFraction_eq]
    exact div_nonneg (s.walk.noExitMass_nonneg _ _ _) hs.le
  have upper := (hnq.div_const a).add (hq.sqrt.const_mul 2)
  simp only [zero_div, sqrt_zero, mul_zero, add_zero] at upper
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds upper
  · filter_upwards [eventually_gt_atTop 0, hq.eventually_le_const zero_lt_one] with n hn hq1
    obtain ⟨hs, hq0⟩ := bounds n hn
    have hs1 : s.walk.survive n 0 ≤ 1 := by
      rw [← s.walk.avg_const n 1]
      apply Walk.avg_mono
      intro x
      unfold Walk.alive
      split <;> norm_num
    rw [one_div, log_inv]
    exact mul_nonneg hq0 (add_nonneg (neg_nonneg.mpr (log_nonpos hs.le hs1))
      (neg_nonneg.mpr (log_nonpos hq0 hq1)))
  filter_upwards [eventually_gt_atTop 0] with n hn
  obtain ⟨hs, hq0⟩ := bounds n hn
  have hlog : -log (s.walk.survive n 0) ≤ n/a := by
    rw [← log_inv]
    refine (log_le_self (by positivity)).trans ?_
    rw [← one_div, div_le_div_iff₀ hs ha, one_mul, mul_comm (n:ℝ)]
    have hn1 : 1 ≤ (n:ℝ) := by exact_mod_cast hn
    exact (hsurv n hn).1.trans (mul_le_mul_of_nonneg_left
      (by nlinarith [sq_sqrt (Nat.cast_nonneg (α := ℝ) n)]) hs.le)
  rw [mul_add]
  apply add_le_add ((mul_le_mul_of_nonneg_left hlog hq0).trans_eq (by ring))
  rcases hq0.eq_or_lt with hz | hp
  · simp [← hz]
  have ht := mul_le_mul_of_nonneg_left (log_le_self (inv_nonneg.mpr (sqrt_nonneg (q n)))) hp.le
  rw [log_inv, log_sqrt hp.le] at ht
  have he : q n * (√(q n))⁻¹ = √(q n) := by
    rw [← div_eq_mul_inv, div_eq_iff (sqrt_pos.mpr hp).ne', ← sq, sq_sqrt hp.le]
  rw [he] at ht
  rw [one_div, log_inv]
  linarith only [ht]

end CriticalSource
end
end CriticalOverlap
