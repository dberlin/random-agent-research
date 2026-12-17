module

public import Achievability
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Nat.Sqrt

/-! Maximum message count, uniform finite rate bound and matching asymptotic rate. -/
@[expose] public section
namespace Feedback
open Real Finset Filter Topology
open scoped Classical
noncomputable section

variable {n t L b m : ℕ}

def Feasible (n t L m : ℕ) := ∃ F : Fin m → Strategy, Decodes univ F n t L

def capacity (n t L : ℕ) := Nat.findGreatest (Feasible n t L) (2^n*L)

theorem Feasible.le (ok : Feasible n t L m) : m ≤ capacity n t L := by
  apply Nat.le_findGreatest _ ok
  obtain ⟨F,code⟩ := ok
  have size := noiseless_bound _ _ code
  rw [card_univ,Fintype.card_fin] at size
  exact_mod_cast size

theorem realized (n t L : ℕ) : Feasible n t L (capacity n t L) := by
  apply Nat.findGreatest_spec (Nat.zero_le _)
  exact ⟨fun _ _ => false,fun _ _ => by simp⟩

theorem capacity_pos (n t : ℕ) (hl : 1 ≤ L) : 0 < capacity n t L := by
  apply Feasible.le
  exact ⟨fun _ _ => false,fun _ _ => (card_filter_le _ _).trans (by simpa using hl)⟩

theorem finite_converse (n t L : ℕ) (hb : 0 < b) :
    (capacity n t L:ℚ) ≤ ((b:ℚ)+1)^(n/b)*potential b n t*L := by
  obtain ⟨_,code⟩ := realized n t L
  simpa only [card_univ,Fintype.card_fin] using converse b hb code

def entropyRate (r : ℝ) := (1+r)*log (2/(1+r)) + r*log r
def rate (r : ℝ) := entropyRate r / log 2

private theorem optimum {r : ℝ} (hr : 0 < r) :
    log (2-2*r/(1+r)) + r*log (2*r/(1+r)) = entropyRate r := by
  have eq : 2-2*r/(1+r) = 2/(1+r) := by field_simp; ring
  rw [eq, show 2*r/(1+r) = 2/(1+r)*r by ring,
    log_mul (by positivity) hr.ne']
  unfold entropyRate; ring

private theorem log_price (hn : 0 < n) (t : ℕ) :
    let a := 2*(t:ℝ)/(n+t)
    log ((2-a)^n * a^t) = n * entropyRate ((t:ℝ)/n) := by
  by_cases z : t = 0
  · subst t; simp [entropyRate,log_pow]
  have tp : (0:ℝ) < t := by positivity
  have np : (0:ℝ) < n := by positivity
  have pos : 0 < 2-2*(t:ℝ)/(n+t) := by
    rw [sub_pos,div_lt_iff₀ (by positivity)]; linarith
  dsimp only
  rw [log_mul (by positivity) (by positivity),log_pow,log_pow,
    ← optimum (by positivity : 0 < (t:ℝ)/n),
    show 2*((t:ℝ)/n)/(1+(t:ℝ)/n) = 2*(t:ℝ)/(n+t) by field_simp,
    mul_add,← mul_assoc (n:ℝ),mul_div_cancel₀ _ np.ne']

private theorem correction (hn : 0 < n) (ht : t ≤ n) (hl : 1 ≤ L) (hb : 0 < b) :
    log (capacity n t L) ≤ (n:ℝ)*entropyRate ((t:ℝ)/n) + log L +
      (↑(n/b) : ℝ)*log ((b:ℝ)+1) + (1+2*(b:ℝ))*log (2*((n:ℝ)+1)) := by
  obtain ⟨_,code⟩ := realized n t L
  let a : ℚ := 2*t/((n:ℚ)+t)
  have lt : (t:ℚ) ≤ n := by exact_mod_cast ht
  have np : (0:ℚ) < n := by positivity
  have h := rate_converse b hb code (a := a) (by unfold a; positivity)
    ((div_le_iff₀ (by positivity)).mpr (by linarith)) (div_mul_cancel₀ _ (by positivity))
  rw [card_univ,Fintype.card_fin] at h
  let u := 2*(t:ℝ)/(n+t)
  have he : (capacity n t L:ℝ) ≤ ((b:ℝ)+1)^(n/b) *
      (((n:ℝ)+t+1) * (2-u)^n * u^t * ((n:ℝ)+1)^b * ((t:ℝ)+1)^b) * L := by
    unfold a at h
    have cast := (Rat.cast_le (K := ℝ)).mpr h
    push_cast at cast
    exact cast
  have up : 0 < 2-u := by
    unfold u; rw [sub_pos,div_lt_iff₀ (by positivity)]; linarith [show (0:ℝ)<n by positivity]
  have ut : 0 < u^t := by
    by_cases z : t = 0
    · rw [z,pow_zero]; norm_num
    · unfold u; positivity
  have U : 0 < (2-u)^n*u^t := mul_pos (pow_pos up _) ut
  have cp := capacity_pos n t hl
  rw [mul_assoc ((n:ℝ)+t+1)] at he
  have g := log_le_log (by positivity) he
  rw [log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity),
    log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity),
    log_mul (by positivity) U.ne',log_price hn,log_pow,log_pow,log_pow] at g
  have le : (t:ℝ) ≤ n := by exact_mod_cast ht
  have r := log_le_log (by positivity : 0 < (n:ℝ)+t+1)
    (by linarith : (n:ℝ)+t+1 ≤ 2*(n+1))
  have s := log_le_log (by positivity : 0 < (n:ℝ)+1)
    (by linarith : (n:ℝ)+1 ≤ 2*(n+1))
  have v := log_le_log (by positivity : 0 < (t:ℝ)+1)
    (by linarith : (t:ℝ)+1 ≤ 2*(n+1))
  linarith [mul_le_mul_of_nonneg_left s (Nat.cast_nonneg (α := ℝ) b),
    mul_le_mul_of_nonneg_left v (Nat.cast_nonneg (α := ℝ) b)]

/-- Explicit uniform `O(√n log(n+1))` overhead, in natural logs. -/
theorem uniform_converse (hn : 0 < n) (ht : t ≤ n) (hl : 1 ≤ L) :
    log (capacity n t L) ≤ (n:ℝ)*entropyRate ((t:ℝ)/n) + log L +
      (3*√(n:ℝ)+4)*log (2*((n:ℝ)+1)) := by
  let b := n.sqrt+1
  have bp : 0 < b := Nat.succ_pos _
  have div : n/b ≤ b := ((Nat.div_lt_iff_lt_mul bp).mpr (Nat.lt_succ_sqrt n)).le
  have size : (b:ℝ) ≤ √(n:ℝ)+1 := by
    have l : (n.sqrt:ℝ) ≤ √(n:ℝ) := (le_sqrt (by positivity) (by positivity)).mpr
      (by rw [sq]; exact_mod_cast Nat.sqrt_le n)
    unfold b; push_cast; linarith
  have top : (b:ℝ) ≤ n+1 := by unfold b; exact_mod_cast Nat.add_le_add_right (Nat.sqrt_le_self n) 1
  have a := log_le_log (by positivity : 0 < (b:ℝ)+1)
    (by linarith : (b:ℝ)+1 ≤ 2*((n:ℝ)+1))
  have l : 0 ≤ log (2*((n:ℝ)+1)) := log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) n])
  have d : (↑(n/b) : ℝ) ≤ b := by exact_mod_cast div
  linarith [correction hn ht hl bp,mul_le_mul_of_nonneg_left a (Nat.cast_nonneg (α := ℝ) (n/b)),
    mul_le_mul_of_nonneg_right d l,mul_le_mul_of_nonneg_right size l]

/-- A finite lower bound for arbitrary positive tilt, including when the
unrounded message count would be less than one. -/
theorem lower (n t : ℕ) (hl : 1 ≤ L) (hb : 0 < b) {a : ℝ} (ha : 0 < a) (hi : a ≤ 1) :
    (n:ℝ)*log (2-a) + t*log a - ((2^b+b : ℕ):ℝ)*log (2-a) -
      ((n:ℝ)/b)*log (2*((b:ℝ)+1)) - log 2 ≤ log (capacity n t L) := by
  let d := 2-a
  let K := 2*((b:ℝ)+1)
  have dp : 0 < d := by unfold d; linarith
  have kp : 0 < K := by unfold K; positivity
  let z := d^n*a^t / (d^(2^b+b)*K^(n/b))
  have ok : Feasible n t L ⌊z⌋₊ := by
    obtain ⟨F,h⟩ := achieve (S := (univ : Finset (Fin ⌊z⌋₊))) (h := n) (e := t) hb ha hi (by
      rw [card_univ,Fintype.card_fin,mul_assoc]
      exact (le_div_iff₀ (by positivity : 0 < d^(2^b+b)*K^(n/b))).mp
        (Nat.floor_le (show 0 ≤ z by unfold z; positivity)))
    exact ⟨F,fun w hw => (h w hw).trans hl⟩
  have cap := capacity_pos n t hl
  have bound : z ≤ 2*capacity n t L := by
    have a1 : (1:ℝ) ≤ capacity n t L := by exact_mod_cast cap
    have a2 : (⌊z⌋₊:ℝ) ≤ capacity n t L := by exact_mod_cast ok.le
    linarith [Nat.lt_floor_add_one z]
  have g := log_le_log (by unfold z; positivity) bound
  unfold z at g
  rw [log_div (by positivity) (by positivity), log_mul (by positivity) (by positivity),
    log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity),
    log_pow,log_pow,log_pow,log_pow] at g
  have kl : 0 ≤ log K := log_nonneg (by unfold K; linarith [Nat.cast_nonneg (α := ℝ) b])
  have dh := mul_le_mul_of_nonneg_right (Nat.cast_div_le (m := n) (n := b)) kl
  unfold K d at *
  linarith

private theorem negligible :
    Tendsto (fun n : ℕ => log (2*((n:ℝ)+1)) / n) atTop (𝓝 0) := by
  have top : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have van := top.inv_tendsto_atTop
  have h := ((continuous_mul_log.tendsto 0).comp van).neg
  have h' : Tendsto (fun n : ℕ => log (n:ℝ) / n) atTop (𝓝 0) := by
    simpa [Function.comp_def,log_inv,div_eq_mul_inv,mul_comm] using h
  have upper : Tendsto (fun n : ℕ => log 4 / (n:ℝ) + log (n:ℝ) / n) atTop (𝓝 0) :=
    by simpa using ((tendsto_const_nhds (x := log 4)).div_atTop top).add h'
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds upper
  · exact Eventually.of_forall fun n => div_nonneg
      (log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) n])) (by positivity)
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  have one : (1:ℝ) ≤ n := by exact_mod_cast hn
  rw [← add_div, ← log_mul (by norm_num) (by positivity)]
  exact div_le_div_of_nonneg_right (log_le_log (by positivity) (by linarith)) (by positivity)

private theorem tilt {τ z : ℝ} (lo : 0 ≤ τ) (hi : τ ≤ 1) (lt : z < entropyRate τ) :
    ∃ a : ℝ, 0 < a ∧ a ≤ 1 ∧ z < log (2-a) + τ*log a := by
  rcases lo.eq_or_lt with eq|pos
  · subst τ
    simp [entropyRate] at lt
    have l : exp z < 2 := (lt_log_iff_exp_lt (by norm_num)).mp lt
    refine ⟨(2-exp z)/2,by linarith,by linarith [exp_pos z],?_⟩
    rw [zero_mul,add_zero,lt_log_iff_exp_lt (by linarith [exp_pos z])]
    linarith
  exact ⟨2*τ/(1+τ),by positivity, (div_le_iff₀ (by positivity)).mpr (by linarith),
    lt.trans_eq (optimum pos).symm⟩

private theorem limiting_nats (t L : ℕ → ℕ) {τ : ℝ} (lo : 0 ≤ τ) (hi : τ ≤ 1)
    (ht : ∀ n, t n ≤ n) (hl : ∀ n, 1 ≤ L n)
    (frac : Tendsto (fun n => (t n:ℝ)/n) atTop (𝓝 τ))
    (lists : Tendsto (fun n => log (L n)/n) atTop (𝓝 0)) :
    Tendsto (fun n => log (capacity n (t n) (L n))/n) atTop (𝓝 (entropyRate τ)) := by
  have top : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  apply tendsto_order.mpr
  constructor
  · intro z hz
    obtain ⟨a,ha,hi',strict⟩ := tilt lo hi hz
    obtain ⟨b,hb,small⟩ := ((eventually_gt_atTop (0:ℕ)).and
      (negligible.eventually_lt_const (sub_pos.mpr strict))).exists
    let fee := log (2*((b:ℝ)+1))/b
    let A := ((2^b+b : ℕ):ℝ)*log (2-a) + log 2
    have limit : Tendsto (fun n => log (2-a) + (t n:ℝ)/n * log a - fee - A/n)
        atTop (𝓝 (log (2-a) + τ*log a - fee)) := by
      simpa only [sub_zero] using (((tendsto_const_nhds (x := log (2-a))).add
        (frac.mul_const (log a))).sub_const fee).sub ((tendsto_const_nhds (x := A)).div_atTop top)
    have bound : z < log (2-a) + τ*log a - fee := by unfold fee; linarith
    filter_upwards [limit.eventually_const_lt bound,eventually_gt_atTop (0:ℕ)] with n h hn
    apply h.trans_le
    rw [le_div_iff₀ (by positivity)]
    apply le_trans _ (lower n (t n) (hl n) hb ha hi')
    unfold fee A
    field_simp
    exact le_of_eq (by ring)
  · intro z hz
    obtain ⟨b,hb,small⟩ := ((eventually_gt_atTop (0:ℕ)).and
      (negligible.eventually_lt_const (sub_pos.mpr hz))).exists
    let fee := log (2*((b:ℝ)+1))/b
    have cont : ContinuousAt entropyRate τ := by
      unfold entropyRate
      exact ((continuousAt_const.add continuousAt_id).mul
        (((continuousAt_const.div (continuousAt_const.add continuousAt_id)
          (by dsimp; linarith))).log (by dsimp; positivity))).add continuous_mul_log.continuousAt
    have limit : Tendsto (fun n => entropyRate ((t n:ℝ)/n) + log (L n)/n + fee +
        (1+2*(b:ℝ))*(log (2*((n:ℝ)+1))/n)) atTop (𝓝 (entropyRate τ + fee)) := by
      simpa only [Function.comp_def,add_zero,mul_zero] using
        ((((cont.tendsto.comp frac).add lists).add_const fee).add
          (negligible.const_mul (1+2*(b:ℝ))))
    have bound : entropyRate τ + fee < z := by unfold fee; linarith
    filter_upwards [limit.eventually_lt_const bound,eventually_gt_atTop (0:ℕ)] with n h hn
    apply lt_of_le_of_lt _ h
    rw [div_le_iff₀ (by positivity)]
    apply (correction hn (ht n) (hl n) hb).trans
    have f : (↑(n/b):ℝ)*log ((b:ℝ)+1) ≤ (n:ℝ)*fee := by
      unfold fee
      rw [← mul_div_assoc,mul_comm (n:ℝ),mul_div_assoc,mul_comm _ ((n:ℝ)/b)]
      exact mul_le_mul Nat.cast_div_le
        (log_le_log (by positivity) (by linarith [Nat.cast_nonneg (α := ℝ) b]))
        (log_nonneg (by simp)) (by positivity)
    have np : (n:ℝ) ≠ 0 := by positivity
    rw [add_mul _ _ (n:ℝ),add_mul _ _ (n:ℝ),add_mul _ _ (n:ℝ),
      div_mul_cancel₀ _ np,mul_assoc (1+_) _ (n:ℝ),div_mul_cancel₀ _ np]
    linarith

/-- Theorem 2, in bits. List growth is subexponential, with no restriction
on its rate of convergence or on the error schedule. -/
theorem capacity_rate (t L : ℕ → ℕ) {τ : ℝ} (lo : 0 ≤ τ) (hi : τ ≤ 1)
    (ht : ∀ n, t n ≤ n) (hl : ∀ n, 1 ≤ L n)
    (frac : Tendsto (fun n => (t n:ℝ)/n) atTop (𝓝 τ))
    (lists : Tendsto (fun n => log (L n)/log 2/n) atTop (𝓝 0)) :
    Tendsto (fun n => log (capacity n (t n) (L n))/log 2/n) atTop (𝓝 (rate τ)) := by
  have natLists : Tendsto (fun n => log (L n)/n) atTop (𝓝 0) := by
    have h := lists.mul_const (log 2)
    rw [zero_mul] at h
    convert h using 1
    funext n
    rw [div_right_comm,div_mul_cancel₀ _ (log_pos (by norm_num : (1:ℝ)<2)).ne']
  have h := (limiting_nats t L lo hi ht hl frac natLists).div_const (log 2)
  exact h.congr (fun n => div_right_comm (log (capacity n (t n) (L n))) (n:ℝ) (log 2))

theorem unique_rate {τ : ℝ} (lo : 0 ≤ τ) (hi : τ ≤ 1) :
    Tendsto (fun n : ℕ => log (capacity n ⌈τ*n⌉₊ 1)/log 2/n) atTop (𝓝 (rate τ)) := by
  have ht (n : ℕ) : ⌈τ*n⌉₊ ≤ n :=
    Nat.ceil_le.mpr (mul_le_of_le_one_left (by positivity) hi)
  have frac : Tendsto (fun n : ℕ => (⌈τ*n⌉₊:ℝ)/n) atTop (𝓝 τ) := by
    have top : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
    have upper : Tendsto (fun n : ℕ => τ + 1/(n:ℝ)) atTop (𝓝 τ) := by
      simpa using (tendsto_const_nhds (x := τ)).add ((tendsto_const_nhds (x := (1:ℝ))).div_atTop top)
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds upper
    · filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
      exact (le_div_iff₀ (by positivity)).mpr (Nat.le_ceil _)
    filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    rw [div_le_iff₀ (by positivity),add_mul,div_mul_cancel₀ _ (by positivity)]
    exact (Nat.ceil_lt_add_one (by positivity)).le
  exact capacity_rate _ (fun _ => 1) lo hi ht (fun _ => le_rfl) frac (by simp)

#print axioms unique_rate

#print axioms capacity_rate
#print axioms finite_converse
#print axioms uniform_converse
#print axioms lower
end
end Feedback
