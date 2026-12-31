module

public import LadderFraction

@[expose] public section
noncomputable section
namespace Multi.LadderRounding
open Classical Finset Multi.ParityEdges Multi.QueryTail Multi.DepthLadder
open Multi.LadderConsequences

variable {u v b p t s : ℕ}

/-- The arity contributes to gate pointers only through log(u+s).
    The v budget bits are paid once, not at every gate. -/
theorem pointer_count (ht : 2 ≤ t) (cap : u+s ≤ 2^t) (hs : s < 2^t)
    (budget : v ≤ t*(s+1)) : smallCount u v s ≤ 2^(4*t*(s+1)) := by
  have gate : 3*(u+s)^2 ≤ 2^(2+t*2) := by
    rw [pow_add,pow_mul]
    exact Nat.mul_le_mul (by decide) (Nat.pow_le_pow_left cap _)
  have price : 2+t*2 ≤ 3*t := by omega
  unfold smallCount
  calc
    _ ≤ 2^v * 2^t * 2^t * (2^(2+t*2))^s :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ hs) cap) (Nat.pow_le_pow_left gate _)
    _ = 2^(v+t+t+(2+t*2)*s) := by rw [← pow_mul,← pow_add,← pow_add,← pow_add]
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (by nlinarith [Nat.mul_le_mul_right s price])

private theorem log_cap {z k : ℕ} (pos : 1 ≤ z) (le : z ≤ 2^k) : Real.logb 2 z ≤ k := by
  have cast : (z:ℝ) ≤ 2^k := by exact_mod_cast le
  have h := Real.logb_le_logb_of_le (by norm_num : (1:ℝ) < 2) (Nat.cast_pos.mpr pos) cast
  rwa [Real.logb_pow,Real.logb_self_eq_one (by norm_num : (1:ℝ) < 2),mul_one] at h

/-- An absolute cutoff, charging the lengths of the two output blocks
    independently from the pointers in a scalar circuit description. -/
theorem absolute_band (hp : 1 ≤ p) (pb : p ≤ b) (hu : 1 ≤ u) (out : Cube b → Answer u v)
    (decode : (Fin v → Bool) → ℕ) (ts : List (QueryTree b p))
    (trees : ∀ x, ts.map (fun q => evalTree q x) = encodeScalarOutput hu v (out x))
    (correct : ∀ x, Fits {(out x).1} (decode (out x).2) ↔ parity x = false)
    (ht : 2 ≤ t) (bt : b ≤ 2^t) (cap : u+s ≤ 2^t)
    (rows : u ≤ t*(s+1)) (bud : v ≤ t*(s+1)) (scale : 256*p*t*(s+1) ≤ b) :
    1/2 ≤ prob false (expensive out decode s) := by
  let k := 4*t*(s+1)
  let m := t*(s+1)+1
  have count : smallCount u v s ≤ 2^k := pointer_count ht cap (by omega) bud
  have words : 2^u + v ≤ 2^m := by
    have le := Nat.pow_le_pow_right (by decide : 0 < 2) rows
    have := Nat.lt_two_pow_self (n := t*(s+1))
    rw [show m = t*(s+1)+1 from rfl,pow_succ]
    omega
  have mass := cheap_mass hp pb hu out decode ts trees correct (Nat.one_le_pow k 2 (by decide))
    count words
  have hp' : (1:ℝ) ≤ p := Nat.one_le_cast.mpr hp
  have hb : (0:ℝ) < b := Nat.cast_pos.mpr (hp.trans pb)
  have arg : (2:ℝ)*↑(2^k : ℕ)*b/p ≤ 2^(1+k+t) := by
    refine (div_le_self (by positivity) hp').trans ?_
    rw [pow_add,pow_add,pow_one,Nat.cast_pow,Nat.cast_ofNat]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast bt) (by positivity)
  have lg := Real.logb_le_logb_of_le (by norm_num : (1:ℝ) < 2) (by positivity) arg
  rw [Real.logb_pow,Real.logb_self_eq_one (by norm_num : (1:ℝ) < 2),mul_one] at lg
  have lm := log_cap (Nat.one_le_pow m 2 (by decide)) (le_refl _)
  have low : prob false (cheapYes out decode s) / 2 ≤ 1/4 := by
    refine mass.trans ((div_le_iff₀ (by positivity)).mpr ?_)
    have limit : (256:ℝ)*p*t*(s+1) ≤ b := by exact_mod_cast scale
    have top : (2:ℝ) ≤ t := by exact_mod_cast ht
    have pt : (p:ℝ) ≤ p*t := le_mul_of_one_le_right (by positivity) (by linarith)
    have steps : (p:ℝ)*t ≤ p*t*(s+1) := le_mul_of_one_le_right (by positivity) (by simp)
    have ts' : (t:ℝ)*(s+1) ≤ p*t*(s+1) := mul_le_mul_of_nonneg_right
      (le_mul_of_one_le_left (by positivity) hp') (by positivity)
    unfold k at lg
    unfold m at lm
    push_cast at lg lm ⊢
    linarith only [limit,steps,pt,ts',hp',lm,mul_le_mul_of_nonneg_left lg (by positivity : 0 ≤ (16:ℝ)*p)]
  linarith only [low,mass_split (hp.trans pb) out decode correct s]

end Multi.LadderRounding
