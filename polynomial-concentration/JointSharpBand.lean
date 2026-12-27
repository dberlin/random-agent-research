module

public import JointSharpWeight
public import JointSharpSlice
public import Move

@[expose] public section
noncomputable section
namespace JointSharp
open Finset Layer JumpCharge
open scoped BigOperators

variable {I : Type*} [Fintype I] [DecidableEq I] {N k : ℕ} {h : ℝ}

def rate (N k : ℕ) := Real.sqrt (((k:ℝ)+1)/(2*N))

theorem rate_pos (hN : 0 < N) (k : ℕ) : 0 < rate N k := by unfold rate; positivity

private theorem rate_sq (hN : 0 < N) (k : ℕ) : rate N k ^ 2 * (2*N) = (k:ℝ)+1 := by
  rw [rate,Real.sq_sqrt (by positivity),div_mul_cancel₀ _ (by positivity)]

private theorem scale (hN : 0 < N) (hk : k ≤ 2*N) : rate N k ≤ 6*mass N k*central N := by
  have ha : 4*(N:ℝ)+1 ≤ 4*(2*N) := by linarith [show (1:ℝ) ≤ N by exact_mod_cast hN]
  have hb : rate N k^2 ≤ 4*((k:ℝ)+1)*central N^2 := by
    linarith only [mul_le_mul_of_nonneg_left (wallis N).1 (sq_nonneg (rate N k)),
      mul_le_mul_of_nonneg_right ha (show 0 ≤ rate N k^2*central N^2 by positivity),
      congrArg (fun a : ℝ => a*central N^2) (rate_sq hN k)]
  have hp := mass_pos hk
  have hc := central_pos N
  have hl := pow_le_pow_left₀ (Real.sqrt_nonneg _) (mass_bounds hk).1 2
  rw [Real.sq_sqrt (by positivity)] at hl
  apply le_of_sq_le_sq _ (by positivity)
  linarith only [hb,mul_le_mul_of_nonneg_right hl (sq_nonneg (central N))]

private theorem count (hN : 0 < N) (k : ℕ) (hh : 0 ≤ h) :
    ∃ M : ℕ, min 1 ((1+h)*rate N k) ≤ 4*M*rate N k ∧
      ∀ m ∈ range M, 2*(m:ℝ) ≤ h ∧ 4*(m:ℝ)^2*((k:ℝ)+1) ≤ N := by
  let t := rate N k
  have ht : 0 < t := rate_pos hN k
  let a := min (h/2) (1/(4*t))
  have ha : 0 ≤ a := by unfold a; positivity
  let M := ⌊a⌋₊+1
  have hm : a < (M:ℝ) := by unfold M; rw [Nat.cast_add,Nat.cast_one]; exact Nat.lt_floor_add_one _
  refine ⟨M,?_,?_⟩
  · change min 1 ((1+h)*t) ≤ 4*M*t
    rcases le_total (h/2) (1/(4*t)) with hl|hl
    · rw [show a = h/2 from min_eq_left hl] at hm
      have hM : (1:ℝ) ≤ M := by exact_mod_cast (show 1 ≤ M by unfold M; omega)
      exact (min_le_right ..).trans (mul_le_mul_of_nonneg_right (by linarith) ht.le)
    · rw [show a = 1/(4*t) from min_eq_right hl] at hm
      exact (min_le_left ..).trans (by linarith only [(div_lt_iff₀ (by positivity)).mp hm])
  intro m hm'
  have hma : (m:ℝ) ≤ a := (Nat.le_floor_iff ha).mp (Nat.le_of_lt_succ (mem_range.mp hm'))
  obtain ⟨hh',hb⟩ := le_min_iff.mp hma
  have h₁ := (le_div_iff₀ (by positivity)).mp hb
  have h₂ := pow_le_pow_left₀ (by positivity) h₁ 2
  refine ⟨by linarith,?_⟩
  change ((m:ℝ)*(4*rate N k))^2 ≤ (1:ℝ)^2 at h₂
  linarith only [mul_le_mul_of_nonneg_right h₂ (Nat.cast_nonneg (α := ℝ) N),
    congrArg (fun a : ℝ => (m:ℝ)^2*a) (rate_sq hN k),Nat.cast_nonneg (α := ℝ) N]

omit [DecidableEq I] in
private theorem slice_sum (x : Cube I) (N M : ℕ) : (∑ m ∈ range M, slice N m x) ≤ 1 := by
  by_cases he : ∃ m ∈ range M, (plus x).card = N+m
  · obtain ⟨m,hm,hx⟩ := he
    rw [sum_eq_single_of_mem m hm]
    · simp [slice,hx]
    intro j _ hj
    exact ite_eq_right (by omega : (plus x).card ≠ N+j)
  push Not at he
  rw [sum_eq_zero (fun m hm => show slice N m x = 0 from ite_eq_right (he m hm))]
  exact zero_le_one

/-- Count only the nonnegative half of the band, retaining the zero slice
    even when the width is smaller than the lattice spacing. -/
theorem half_band (hn : Fintype.card I = 2*N) (hN : 0 < N) (hk : k ≤ 2*N) (hh : 0 ≤ h)
    {f : Cube I → ℝ} (hf : ∀ x, 0 ≤ f x) (hb : ∀ x, 0 ≤ signs x → signs x ≤ h → 1 ≤ f x) :
    min 1 ((1+h)*rate N k) ≤ 192 * Move.weighted (weight N k) f := by
  obtain ⟨M,hM,hm⟩ := count hN k hh
  have hp := mass_pos hk
  have hs (m) (hm' : m ∈ range M) : mass N k^2 * central N ≤
      2 * mass N k^2 * (𝔼 x : Cube I, slice N m x) := by
    have h := (hm m hm').2
    have he := slice_lower hn hN (m := m) (by nlinarith [show 0 ≤ (m:ℝ)^2*k by positivity])
    linarith only [mul_le_mul_of_nonneg_left he (sq_nonneg (mass N k))]
  have hs' := sum_le_sum hs
  rw [sum_const,card_range,nsmul_eq_mul,← mul_sum,← expect_sum_comm,mul_expect] at hs'
  have hl : (M:ℝ)*(mass N k^2 * central N) ≤ 8 * (𝔼 x : Cube I, ‖weight N k x‖^2 * f x) := by
    refine hs'.trans ?_
    rw [mul_expect]
    apply expect_le_expect
    intro x _
    simp only [Real.norm_eq_abs,sq_abs]
    by_cases he : ∃ m ∈ range M, (plus x).card = N+m
    · obtain ⟨m,hm',hx⟩ := he
      have hx' : signs x = 2*(m:ℝ) := by rw [signs_eq,hx,hn]; push_cast; ring
      obtain ⟨hh',ha⟩ := hm m hm'
      have hy := on_band hn hN hk (x := x) (by rw [hx']; linarith only [ha])
      have hz := hb x (by rw [hx']; positivity) (hx'.trans_le hh')
      linarith only [pow_le_pow_left₀ hp.le hy 2,
        mul_le_mul_of_nonneg_left (slice_sum x N M) (sq_nonneg (mass N k)),
        mul_le_mul_of_nonneg_left hz (sq_nonneg (weight N k x))]
    push Not at he
    rw [sum_eq_zero (fun m hm' => show slice N m x = 0 from ite_eq_right (he m hm')),mul_zero]
    exact mul_nonneg (by norm_num) (mul_nonneg (sq_nonneg _) (hf x))
  rw [Move.weighted,show Move.size (weight (I := I) N k) = mass N k from parseval hn hk,
    ← mul_div_assoc,le_div_iff₀ hp]
  linarith only [hl,mul_le_mul_of_nonneg_right hM hp.le,
    mul_le_mul_of_nonneg_left (scale hN hk) (show 0 ≤ (M:ℝ)*mass N k by positivity)]

theorem band (hn : Fintype.card I = 2*N) (hN : 0 < N) (hk : k ≤ 2*N) (hh : 0 ≤ h) :
    min 1 ((1+h)*rate N k) ≤ 192 * prob (signs (I := I)) h (weight N k) := by
  apply half_band hn hN hk hh (f := ball signs h) (ball_nn signs h)
  intro x hx hh'
  simp [ball,Real.norm_eq_abs,abs_of_nonneg hx,hh']

end JointSharp
#check JointSharp.band
#print axioms JointSharp.half_band
#print axioms JointSharp.band
