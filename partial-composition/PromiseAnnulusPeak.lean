module

public import PromiseAnnulusExistence

@[expose] public section
noncomputable section
namespace PartialComposition.PromiseGuard.Annulus
open Finset
open scoped Classical

open Filter Topology
variable {G L : ℕ}

lemma even (L : ℕ) (k : ℤ) : multiplier L (-k) = multiplier L k := by
  unfold multiplier
  rw [← sum_range_reflect (fun j => if passes L (-k) j then (1:ℝ) else 0) (2*L)]
  congr 1
  apply sum_congr rfl
  intro j hj
  have := mem_range.mp hj
  have e : passes L (-k) (2*L-1-j) ↔ passes L k j := by unfold passes offset; omega
  simp only [e]

lemma profile_peak (w : Fin G → ℕ) {d H : ℕ} (big : 200000 ≤ d) (hp : 1 ≤ H)
    (t : Fin G → ℝ) (high : (H:ℝ)/2 ≤ |score w t|) : profile w (threshold H d) d t = 1 := by
  have pd : (200000:ℝ) ≤ d := by exact_mod_cast big
  have low : (200000:ℝ) ≤ H*d :=
    pd.trans (le_mul_of_one_le_left (Nat.cast_nonneg d) (by exact_mod_cast hp))
  have cap : 100000*(threshold H d:ℝ) ≤ H*d := by
    exact_mod_cast (Nat.mul_div_le (H*d) 100000)
  let r := (d:ℝ)/32*score w t
  have z := abs_sub_le r (round r:ℝ) 0
  rw [sub_zero,sub_zero] at z
  have b : (d:ℝ)/32*|score w t| = |r| := by
    rw [show r = (d:ℝ)/32*score w t by rfl,abs_mul,abs_of_nonneg (by positivity : 0 ≤ (d:ℝ)/32)]
  have far : 4*(threshold H d:ℝ) ≤ |(round r:ℝ)| := by
    linarith only [low,cap,z,b,abs_sub_round r,
      mul_le_mul_of_nonneg_left high (Nat.cast_nonneg (α:=ℝ) d)]
  have e : 4*(threshold H d:ℤ) ≤ |centre w d t| := by
    unfold centre
    unfold r at far
    exact_mod_cast far
  rw [profile,cutoff e,sub_zero]

lemma lower_profile (h : Good G) {t : Fin G → ℝ} (high : ∀ i, 1/(dyadic i:ℝ) ≤ t i) :
    profile (fun _ => 1) (threshold G (4^G)) (4^G) t = 1 := by
  apply profile_peak _ (good_d h) h.pos
  apply le_trans _ (le_abs_self _)
  unfold score
  calc
    _ ≤ ∑ _i : Fin G, (1:ℝ) := by simp
    _ ≤ _ := by
      apply sum_le_sum
      intro i _
      rw [Nat.cast_one,div_one,mul_comm]
      exact (div_le_iff₀ (Nat.cast_pos.mpr (dyadic_pos i))).mp (high i)

lemma upper_profile (h : Good G) {t : Fin G → ℝ} (high : ∀ i, 1/(2*(G:ℝ)) ≤ t i) :
    profile dyadic (threshold 1 (4^G)) (4^G) t = 1 := by
  have p := h.pos
  apply profile_peak _ (good_d h) le_rfl
  apply le_trans _ (le_abs_self _)
  unfold score
  calc
    _ = ∑ _i : Fin G, (1:ℝ)/(2*G) := by simp; field_simp
    _ ≤ _ := by
      apply sum_le_sum
      intro i _
      rw [div_self (Nat.cast_pos.mpr (dyadic_pos i)).ne',one_mul]
      exact high i

lemma eventually_precise : ∀ᶠ G in atTop, Good G ∧ rate G ≤ 1/100 :=
  eventually_good.and (rate_limit.eventually (ge_mem_nhds (by norm_num)))

lemma uniform_plateau {a e : ℝ} (h : |a-1| ≤ e) (small : e ≤ 1/100) : 99/100 ≤ a := by
  linarith only [(abs_le.mp h).1,small]

end PartialComposition.PromiseGuard.Annulus
