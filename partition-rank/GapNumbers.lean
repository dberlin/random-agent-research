module

public import GapFilters
public import GapBudget

@[expose] public section
noncomputable section
namespace PureWords.Gap
open Classical Finset

def layerPrice (h L : ℕ) : ℝ := L.choose h * (6561*729^L*(19/162:ℝ)^(L-h))

private theorem count_index (h k i : ℕ) (hk : k = 2*h+1) (hi : i ≤ k) :
    k.choose i * (27:ℝ)^i * layerPrice h (k-i) =
      (k.choose h * (6561*729^h*27^(h+1):ℝ)) * ((1:ℝ)^i * (19/6)^(h+1-i) * (h+1).choose i) := by
  unfold layerPrice
  by_cases hs : i ≤ h+1
  · have hle : h ≤ k-i := by omega
    have he : k.choose i * (k-i).choose h = k.choose h * (h+1).choose i := by
      rw [← Nat.choose_symm hi,Nat.choose_mul hle,show k-h = h+1 by omega,
        show k-i-h = h+1-i by omega,Nat.choose_symm hs]
    have e : (k.choose i:ℝ) * (k-i).choose h = k.choose h * ((h+1).choose i : ℝ) := by exact_mod_cast he
    have hpow : (27:ℝ)^i * 729^(k-i) * (19/162:ℝ)^(k-i-h) =
        729^h * 27^(h+1) * (19/6:ℝ)^(h+1-i) := by
      rw [show k-i-h = h+1-i by omega,show k-i = h+(h+1-i) by omega,pow_add,
        show (27:ℝ)^(h+1) = 27^i * 27^(h+1-i) by rw [← pow_add,Nat.add_sub_of_le hs],
        show (19/6:ℝ) = 729*(19/162)/27 by norm_num,div_pow _ (27:ℝ),mul_pow]
      field_simp
    rw [one_pow]
    calc
      _ = (k.choose i:ℝ) * (k-i).choose h * 6561 * (27^i * 729^(k-i) * (19/162:ℝ)^(k-i-h)) := by ring
      _ = _ := by rw [e,hpow]; ring
  · rw [Nat.choose_eq_zero_of_lt (show k-i < h by omega),Nat.choose_eq_zero_of_lt (show h+1 < i by omega)]
    simp

theorem sum_layer {h k : ℕ} (hk : k = 2*h+1) :
    2 * ∑ S ∈ (univ : Finset (Fin k)).powerset.erase ∅,
      (27:ℝ)^S.card * layerPrice h (univ \ S).card ≤ 2^23 * 573^k := by
  let f (i : ℕ) := (27:ℝ)^i * layerPrice h (k-i)
  have le : ∑ S ∈ (univ : Finset (Fin k)).powerset.erase ∅, f S.card ≤
      ∑ S ∈ (univ : Finset (Fin k)).powerset, f S.card :=
    sum_le_sum_of_subset_of_nonneg (erase_subset ..) (by intros; unfold f layerPrice; positivity)
  simp only [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin]
  refine le_trans (mul_le_mul_of_nonneg_left le (by norm_num : (0:ℝ) ≤ 2)) ?_
  rw [sum_powerset_apply_card f,card_univ,Fintype.card_fin]
  let g (i : ℕ) := (1:ℝ)^i * (19/6)^(h+1-i) * (h+1).choose i
  have sumg : ∑ i ∈ range (k+1), g i = (25/6:ℝ)^(h+1) := by
    rw [← sum_subset (range_mono (show h+1+1 ≤ k+1 by omega)) (by
      intro i _ hi; rw [mem_range] at hi; simp [g,Nat.choose_eq_zero_of_lt (show h+1 < i by omega)])]
    rw [show (25/6:ℝ) = 1+19/6 by norm_num,add_pow]
  have eq (i : ℕ) (hi : i ∈ range (k+1)) : k.choose i • f i =
      (k.choose h * (6561*729^h*27^(h+1):ℝ)) * g i := by
    rw [nsmul_eq_mul]; unfold f; rw [← mul_assoc]; exact count_index _ _ _ hk (mem_range_succ_iff.mp hi)
  rw [sum_congr rfl eq,← mul_sum,sumg]
  have bound : (k.choose h : ℝ) ≤ 2^k := by exact_mod_cast Nat.choose_le_two_pow k h
  refine (show _ ≤ 2 * (2^k * (6561*729^h*27^(h+1):ℝ) * (25/6:ℝ)^(h+1)) by gcongr).trans ?_
  subst k
  rw [pow_succ (2:ℝ),pow_mul,pow_succ (573:ℝ),pow_mul,pow_succ (27:ℝ),pow_succ (25/6:ℝ)]
  calc
    _ = (2^2*729*27*(25/6:ℝ))^h * (2 * 2 * 6561 * 27 * (25/6)) := by simp only [mul_pow]; ring
    _ ≤ ((573:ℝ)^2)^h * (2^23*573) := by gcongr <;> norm_num
    _ = _ := by ring

/-- Substitute the rounded per-letter price without losing the target exponent. -/
theorem round {F : Type*} [Field F] {d p n : ℕ} (hd : 0 < d)
    (ha : 2 ≤ (p:ℝ)^n * d) (hu : (p:ℝ)^n * d ≤ 2^1180)
    (hg : (2:ℝ)^9 ≤ ((n:ℝ)/d)^26)
    (raw : ∀ a m : ℕ, 0 < m → Raw F (m * (p:ℝ)^(idx a*n) * (2^23*d^idx a) * 8)
      (m * (p:ℝ)^(idx a*n) * (n:ℝ)^idx a / 4))
    (r : ℕ) (hr : 2^20000000 ≤ r) : Result F r := by
  refine every ha hu (by positivity) hg ?_ r hr
  intro a m hm
  have h := raw a m hm
  rw [Nat.mul_comm (idx a),pow_mul] at h
  rw [mul_pow,div_pow]
  convert h using 1
  · ring
  · field_simp

end PureWords.Gap
end
