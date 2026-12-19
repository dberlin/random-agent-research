module

public import Model
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section
namespace Noise
open Real

/-- The Walsh block has width 2^a, each column is repeated 2^d times,
    and W additional errors move the decision threshold. -/
structure Sizes (n K g a d t W : ℕ) : Prop where
  dimension : t + (3*(n/10) + 5 + a + d) = n
  gates : 4*a + 4 ≤ n
  slices : K+g < 2^t
  space : scale K g ≤ 8192 * 2^a
  pad : W ≤ 2^a * 2^d
  yes : ∀ j : ℕ, √((2:ℝ)^a)/16 ≤ (2:ℝ)^a - 2*j → W + j*2^d ≤ K
  no : ∀ j : ℕ, (2:ℝ)^a - 2*j ≤ -(√((2:ℝ)^a)/16) → K+g ≤ W + j*2^d

private theorem gaps {K g a d : ℕ} (hg : 0 < g) (ha : 0 < a)
    (hs : 4096 * 2^a ≤ (K / g)^2) (ht : K+g < 2^a * 2^d)
    (hu : 2^a * 2^d ≤ 2*(K+g)) :
    ∃ W ≤ 2^a * 2^d, (∀ j : ℕ, √((2:ℝ)^a)/16 ≤ (2:ℝ)^a - 2*j → W + j*2^d ≤ K) ∧
    (∀ j : ℕ, (2:ℝ)^a - 2*j ≤ -(√((2:ℝ)^a)/16) → K+g ≤ W + j*2^d) := by
  have he : ∃ w, 2^a * 2^d = 2*w := by
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero ha.ne'
    exact ⟨2^k * 2^d, by rw [pow_succ',mul_assoc]⟩
  obtain ⟨w,hw⟩ := he
  let W := K+g-w
  have hW : 2*(K+g) = 2*W + 2^a * 2^d := by unfold W; omega
  have hWe : 2*((K:ℝ)+g) = 2*W + (2:ℝ)^a * 2^d := by exact_mod_cast hW
  have hm : 4096 * (2:ℝ)^a * (g:ℝ)^2 ≤ (K:ℝ)^2 := by
    exact_mod_cast (show 4096 * 2^a * g^2 ≤ K^2 from
      (Nat.mul_le_mul_right _ hs).trans (by rw [← mul_pow]; exact Nat.pow_le_pow_left (Nat.div_mul_le_self _ _) _))
  have ht' : (K:ℝ) + g < (2:ℝ)^a * 2^d := by exact_mod_cast ht
  have hp : 0 < (2:ℝ)^a := by positivity
  have hsqrt := Real.sq_sqrt hp.le
  have hs1 : 64 * (g:ℝ) * √((2:ℝ)^a) ≤ (K:ℝ) := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,hsqrt]; nlinarith
  have hs2 : 64*(g:ℝ) ≤ √((2:ℝ)^a) * 2^d := by
    apply le_of_mul_le_mul_right _ (Real.sqrt_pos.mpr hp)
    calc
      _ ≤ (K:ℝ) := hs1
      _ ≤ (2:ℝ)^a * 2^d := by linarith
      _ = _ := by rw [mul_right_comm (√((2:ℝ)^a)) _ (√((2:ℝ)^a)), ← sq, hsqrt]
  refine ⟨W, by omega, ?_, ?_⟩
  · intro j hj
    have h := mul_le_mul_of_nonneg_right hj (by positivity : (0:ℝ) ≤ 2^d)
    have : (W:ℝ) + j * (2:ℝ)^d ≤ K := by linarith
    exact_mod_cast this
  · intro j hj
    have h := mul_le_mul_of_nonneg_right hj (by positivity : (0:ℝ) ≤ 2^d)
    have : (K:ℝ) + g ≤ W + j * (2:ℝ)^d := by
      have : 0 ≤ √((2:ℝ)^a) * 2^d := by positivity
      linarith
    exact_mod_cast this

theorem sizes_exist {n K g : ℕ} (hn : 100 ≤ n) (hg : 1 ≤ g) (hk : g ≤ K)
    (hK : K ≤ 2^(n/4)) : ∃ a d t W, Sizes n K g a d t W := by
  let a := Nat.log 2 (max 1 (scale K g / 4096))
  have h₁ : 2^a ≤ max 1 (scale K g / 4096) := Nat.pow_log_le_self _ (by omega)
  have h₂ := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (max 1 (scale K g / 4096))
  change _ < 2^(a+1) at h₂
  rw [pow_succ] at h₂
  have hsk : scale K g ≤ K := min_le_left _ _
  have hsg : scale K g ≤ (K/g)^2 := min_le_right _ _
  have hak : 2^a ≤ K := by omega
  have hgate : 4*a+4 ≤ n := by
    by_cases h : a=0
    · omega
    have hh : 1 < 2^a := Nat.one_lt_pow h (by decide)
    have hp : 2^(a+1) ≤ (2:ℕ)^(n/4) := by rw [pow_succ]; omega
    have := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hp
    omega
  let b := Nat.log 2 (K+g)
  let d := b+1-a
  have hab : a ≤ b := Nat.le_log_of_pow_le (by decide) (by omega)
  have hbd : 2^a * 2^d = 2^(b+1) := by rw [← pow_add, show a+d=b+1 by unfold d; omega]
  have ht : K+g < 2^a * 2^d := hbd.symm ▸ Nat.lt_pow_succ_log_self (by decide : 1 < 2) (K+g)
  have hu : 2^a * 2^d ≤ 2*(K+g) := by
    rw [hbd,pow_succ']
    exact Nat.mul_le_mul_left _ (Nat.pow_log_le_self _ (by omega))
  have hlen : a+d ≤ n/4+2 := by
    apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    rw [pow_add,pow_add]; omega
  let t := n - (3*(n/10)+5+a+d)
  have hslice : K+g < 2^t := ht.trans_le (by rw [← pow_add]; exact Nat.pow_le_pow_right (by decide) (by unfold t; omega))
  have hpad : ∃ W ≤ 2^a * 2^d, (∀ j : ℕ, √((2:ℝ)^a)/16 ≤ (2:ℝ)^a - 2*j → W + j*2^d ≤ K) ∧
      (∀ j : ℕ, (2:ℝ)^a - 2*j ≤ -(√((2:ℝ)^a)/16) → K+g ≤ W + j*2^d) := by
    by_cases ha : a=0
    · rw [ha, pow_zero, one_mul] at ht
      rw [ha, pow_zero, one_mul, pow_zero, Real.sqrt_one]
      refine ⟨0, Nat.zero_le _, ?_, ?_⟩
      · intro j hj
        have h : (j:ℝ) < 1 := by linarith
        have : j < 1 := by exact_mod_cast h
        simp [show j=0 by omega]
      · intro j hj
        have h : (0:ℝ) < j := by linarith
        have hj' : 0 < j := by exact_mod_cast h
        exact ht.le.trans (by simpa using Nat.mul_le_mul_right (2^d) (show 1 ≤ j from hj'))
    · have hh : 1 < 2^a := Nat.one_lt_pow ha (by decide)
      exact gaps hg (Nat.pos_of_ne_zero ha) (by omega) ht hu
  obtain ⟨W,hW,hy,hno⟩ := hpad
  exact ⟨a,d,t,W,by unfold t; omega,hgate,hslice,by omega,hW,hy,hno⟩

end Noise
