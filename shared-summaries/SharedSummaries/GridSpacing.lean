module

public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
namespace SharedSummaries.Grid
open Finset

/-- Index of the half-open arc of width `1/N`, after reduction modulo one. -/
def bin (N : ℕ) (x : ℝ) : ℕ := ⌊(N:ℝ) * Int.fract x⌋₊

theorem bin_lt {N : ℕ} (hN : 0 < N) (x : ℝ) : bin N x < N := by
  rw [bin, Nat.floor_lt' hN.ne']
  simpa using mul_lt_mul_of_pos_left (Int.fract_lt_one x) (Nat.cast_pos.mpr hN)

private theorem same_bin {N : ℕ} {x y : ℝ} (e : bin N x = bin N y) :
    |(N:ℝ) * (Int.fract x - Int.fract y)| < 1 := by
  have bounds (z : ℝ) : (bin N z : ℝ) ≤ N * Int.fract z ∧
      (N:ℝ) * Int.fract z < bin N z + 1 :=
    ⟨Nat.floor_le (mul_nonneg (Nat.cast_nonneg N) (Int.fract_nonneg z)), Nat.lt_floor_add_one _⟩
  have hx := bounds x
  rw [e] at hx
  rw [abs_lt]; constructor <;> linarith [bounds y]

private theorem unique_in_bin {x y : ℝ} {N d : ℕ} (e : bin N x = bin N y)
    (hd : 0 < d) (hn : d ≤ N) (hxy : |x-y| < 1) (m : ℤ)
    (hm : (m:ℝ) = d * (x-y)) : x = y := by
  let z := ⌊x⌋ - ⌊y⌋
  have hc : ((m - d*z : ℤ) : ℝ) = d * (Int.fract x - Int.fract y) := by
    unfold z
    push_cast
    rw [hm, Int.fract, Int.fract]
    ring
  have hsmall : |((m - d*z : ℤ) : ℝ)| < 1 := by
    rw [hc, abs_mul, abs_of_nonneg (Nat.cast_nonneg d)]
    have h := same_bin e
    rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg N)] at h
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right (by exact_mod_cast hn) (abs_nonneg _)) h
  have hi : |m - d*z| < 1 := by exact_mod_cast hsmall
  rw [abs_lt] at hi
  rw [show m - d*z = 0 by omega, Int.cast_zero] at hc
  have hf := sub_eq_zero.mp ((mul_eq_zero.mp hc.symm).resolve_left (Nat.cast_pos.mpr hd).ne')
  have he : x-y = (z:ℝ) := by
    unfold z; push_cast
    linarith only [Int.fract_add_floor x, Int.fract_add_floor y, hf]
  rw [he] at hxy
  have hz : |z| < 1 := by exact_mod_cast hxy
  rw [abs_lt] at hz
  rw [show z = 0 by omega, Int.cast_zero] at he
  exact sub_eq_zero.mp he

private theorem ratio {j p : ℕ} (hj : j < p) : (j:ℝ)/p < 1 :=
  (div_lt_one (by exact_mod_cast Nat.zero_lt_of_lt hj : (0:ℝ) < p)).mpr (by exact_mod_cast hj)

/-- Distinct reduced fractions have different bins even after rotating the grid. -/
theorem separated {N p q j k : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hj : j ∈ Ico 1 p) (hk : k ∈ Ico 1 q) (hn : p*q ≤ N) (t : ℝ)
    (e : bin N ((j:ℝ)/p - t) = bin N ((k:ℝ)/q - t)) : p = q ∧ j = k := by
  have hp' : (0:ℝ) < p := Nat.cast_pos.mpr hp.pos
  have hq' : (0:ℝ) < q := Nat.cast_pos.mpr hq.pos
  obtain ⟨hj₀,hj₁⟩ := mem_Ico.mp hj
  obtain ⟨_,hk₁⟩ := mem_Ico.mp hk
  have he := unique_in_bin e (Nat.mul_pos hp.pos hq.pos) hn (by
    rw [abs_lt]
    constructor <;> linarith [ratio hj₁, ratio hk₁, div_nonneg (Nat.cast_nonneg j) hp'.le,
      div_nonneg (Nat.cast_nonneg k) hq'.le]) (j*(q:ℤ)-k*(p:ℤ)) (by
      push_cast; field_simp; ring)
  have heq : j*q = k*p := by
    exact_mod_cast (div_eq_div_iff hp'.ne' hq'.ne').mp (sub_left_inj.mp he)
  have hdvd : p ∣ j*q := heq ▸ dvd_mul_left p k
  have hpn : ¬p ∣ j := fun h => (Nat.le_of_dvd hj₀ h).not_gt hj₁
  have ep : p = q := (Nat.prime_dvd_prime_iff_eq hp hq).mp ((hp.dvd_mul.mp hdvd).resolve_left hpn)
  subst q
  exact ⟨rfl, Nat.eq_of_mul_eq_mul_right hp.pos heq⟩

private theorem dyadic (m : ℕ) :
    (∑ i ∈ range (2^m), 2 / ((i:ℝ)+1)) ≤ 2*((m:ℝ)+1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, mul_two, sum_range_add]
    have h : (∑ i ∈ range (2^m), 2 / (((2^m+i:ℕ):ℝ)+1)) ≤ 2 := by
      calc
        _ ≤ ∑ _i ∈ range (2^m), 2 / (2:ℝ)^m := by
          apply sum_le_sum
          intro i _
          apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
          push_cast; linarith [Nat.cast_nonneg (α := ℝ) i]
        _ = 2 := by
          rw [sum_const, card_range, nsmul_eq_mul]
          push_cast
          field_simp
    push_cast at h ⊢
    linarith

def weight (N i : ℕ) : ℝ := 2 / ((i:ℝ)+1) + 2 / (((N-1-i:ℕ):ℝ)+1)

private theorem sum_bins {b : ℕ} (hb : 1 ≤ b) {ι : Type} {A : Finset ι} (x : ι → ℝ)
    (inj : Set.InjOn (fun a => bin (2^(2*b)) (x a)) A) :
    (∑ a ∈ A, weight (2^(2*b)) (bin (2^(2*b)) (x a))) ≤ 16*(b:ℝ) := by
  let N := 2^(2*b)
  let F := fun a => bin N (x a)
  have sub : A.image F ⊆ range N := by
    intro i hi
    obtain ⟨a,_,rfl⟩ := mem_image.mp hi
    exact mem_range.mpr (bin_lt (by unfold N; positivity) _)
  calc
    _ = ∑ i ∈ A.image F, weight N i := (sum_image inj).symm
    _ ≤ ∑ i ∈ range N, weight N i := by
      apply sum_le_sum_of_subset_of_nonneg sub
      intro i _ _; unfold weight; positivity
    _ ≤ 16*(b:ℝ) := by
      unfold weight
      rw [sum_add_distrib, sum_range_reflect (fun i => 2 / ((i:ℝ)+1)) N]
      have hd := dyadic (2*b)
      push_cast at hd
      unfold N
      linarith [show (1:ℝ) ≤ b by exact_mod_cast hb]

theorem grid_sum_weight {b : ℕ} (hb : 1 ≤ b) (t : ℝ) :
    (∑ k ∈ range (2^(2*b)),
      weight (2^(2*b)) (bin (2^(2*b)) (t - (k:ℝ)/((2^(2*b):ℕ):ℝ)))) ≤ 16*(b:ℝ) := by
  apply sum_bins hb (fun k : ℕ => t - (k:ℝ)/((2^(2*b):ℕ):ℝ))
  intro j hj k hk e
  have hj' := mem_range.mp hj
  have hk' := mem_range.mp hk
  let N := 2^(2*b)
  have hN : 0 < N := by unfold N; positivity
  have he := unique_in_bin e hN le_rfl (by
    rw [abs_lt]
    constructor <;> linarith [ratio hj', ratio hk',
      show 0 ≤ (j:ℝ)/N by positivity, show 0 ≤ (k:ℝ)/N by positivity])
    ((k:ℤ)-j) (by unfold N; push_cast; field_simp; ring)
  exact_mod_cast (div_left_inj' (show (N:ℝ) ≠ 0 by positivity)).mp (sub_right_inj.mp he)

/-- Summing the two endpoint harmonic tails over separated rational frequencies. -/
theorem sum_weight {b : ℕ} (hb : 1 ≤ b) {s : Finset ℕ}
    (hs : ∀ p ∈ s, p.Prime ∧ p < 2^b) (t : ℝ) :
    (∑ p ∈ s, ∑ j ∈ Ico 1 p, weight (2^(2*b)) (bin (2^(2*b)) ((j:ℝ)/p - t))) ≤
      16*(b:ℝ) := by
  let N := 2^(2*b)
  let A := s.sigma (fun p => Ico 1 p)
  let F := fun a : Σ _ : ℕ, ℕ => bin N ((a.2:ℝ)/a.1 - t)
  have inj : Set.InjOn F A := by
    rintro ⟨p,j⟩ ha ⟨q,k⟩ hc he
    obtain ⟨hp,hj⟩ := mem_sigma.mp ha
    obtain ⟨hq,hk⟩ := mem_sigma.mp hc
    have hn : p*q ≤ N := by
      unfold N
      rw [two_mul, pow_add]
      exact Nat.mul_le_mul (hs p hp).2.le (hs q hq).2.le
    obtain ⟨rfl,rfl⟩ := separated (hs p hp).1 (hs q hq).1 hj hk hn t he
    rfl
  rw [sum_sigma']
  exact sum_bins hb (fun a : Σ _ : ℕ, ℕ => (a.2:ℝ)/a.1 - t) inj

end SharedSummaries.Grid
