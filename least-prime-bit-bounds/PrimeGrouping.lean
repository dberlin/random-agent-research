module
public import PrimeIndependence
public import PrimeCycles

@[expose] public section
noncomputable section
namespace LeastPrimeBitBounds
open Finset Real
open scoped Classical
variable {I : Type} [Fintype I] {Q U V : Finset ℕ} {C D : ℝ} {c : ℕ → ℝ} {m a b : ℕ}

private theorem clash_card (pq : ∀ p ∈ Q, Nat.Prime p) (ha : a < b) (hb : b < 2^m) :
    (Q.filter fun p => a%p=b%p).card ≤ m := by
  let S := Q.filter fun p => a%p=b%p
  have sub : S ⊆ (b-a).primeFactors := by
    intro p hp
    obtain ⟨h,he⟩ := mem_filter.mp hp
    exact Nat.mem_primeFactors.mpr ⟨pq p h,(Nat.modEq_iff_dvd' ha.le).mp he,by omega⟩
  have ht : 2^S.card ≤ b-a := calc
    _ = ∏ _p ∈ S, (2:ℕ) := by rw [prod_const]
    _ ≤ ∏ p ∈ S, p := prod_le_prod fun p hp => (pq p (mem_filter.mp hp).1).two_le
    _ ≤ b-a := Nat.le_of_dvd (by omega) ((prod_dvd_prod_of_subset _ _ _ sub).trans
      (Nat.prod_primeFactors_dvd _))
  exact ((pow_lt_pow_iff_right₀ (by decide : (1:ℕ)<2)).mp (ht.trans_lt ((Nat.sub_le _ _).trans_lt hb))).le

private theorem collide_sum (pq : ∀ p ∈ Q, Nat.Prime p) (hs : Q ⊆ V) (hd : 0 < D)
    (hD : ∀ p ∈ Q, D ≤ p) (ha : a < 2^m) (hb : b < 2^m) (he : a ≠ b) (hm : 0 < m) :
    (∑ q ∈ Q, collision a b q) ≤ (1+harmonic V)*(m:ℝ)/D := by
  have hcl : (Q.filter fun p => a%p=b%p).card ≤ m := by
    rcases lt_or_gt_of_ne he with h|h
    · exact clash_card pq h hb
    · simpa only [eq_comm (a := b%_)] using clash_card pq h ha
  have hh : harmonic Q ≤ harmonic V := sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => by positivity)
  have hn : 0 ≤ harmonic V := by unfold harmonic; positivity
  have h1 : (1:ℝ) ≤ m := by exact_mod_cast hm
  calc
    _ ≤ ∑ q ∈ Q, (1/(q:ℝ) + if a%q=b%q then 1 else 0) * (1/D) := by
      apply sum_le_sum
      intro q hq
      exact mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le hd (hD q hq)) (by split <;> positivity)
    _ ≤ _ := by
      rw [← sum_mul, sum_add_distrib, sum_boole, ← div_eq_mul_one_div,div_le_div_iff_of_pos_right hd]
      change harmonic Q + _ ≤ _
      have hcr : ((Q.filter fun p => a%p=b%p).card:ℝ) ≤ m := by exact_mod_cast hcl
      nlinarith

theorem unique_test [Nonempty I] (s : I → ℕ) (pq : ∀ p ∈ Q, Nat.Prime p) (hs : Q ⊆ V)
    (hc : 1 ≤ C) (hcq : ∀ p ∈ Q, |c p| ≤ C) (hd : 0 < D) (hD : ∀ p ∈ Q, D ≤ p)
    (hm : 0 < m) (hl : ∀ j, s j < 2^m) (i : I) (hi : UniqueAt s i) :
    |avg (periodOf Q) (fun x => ∏ j, test Q c (x+s j))| ≤
      2*C*(1+harmonic V) * densityFee V (Fintype.card I) C * (Fintype.card I * (m:ℝ)/D) := by
  let S := univ.erase i
  let g (q : ℕ) (x : ℕ) := c q*(1/(q:ℝ)-hit q (x+s i)) * ∏ j ∈ S, test Q c (x+s j)
  have he (x : ℕ) : (∏ j, test Q c (x+s j)) = ∑ q ∈ Q, g q x := by
    rw [← mul_prod_erase _ _ (mem_univ i)]
    unfold g; rw [← sum_mul]; rfl
  simp_rw [he]
  rw [avg_sum _ _ g]
  refine (abs_sum_le_sum_abs ..).trans ((sum_le_sum (fun q hq => centered_term s S (s i) pq hq hs hc hcq)).trans ?_)
  rw [← sum_mul,← mul_sum,sum_comm]
  have hn : 0 ≤ harmonic V := by unfold harmonic; positivity
  have hb : (∑ j ∈ S, ∑ q ∈ Q, collision (s i) (s j) q) ≤
      Fintype.card I * ((1+harmonic V)*(m:ℝ)/D) := by
    apply (sum_le_sum (fun j hj => collide_sum pq hs hd hD (hl i) (hl j)
      (fun e => (mem_erase.mp hj).1 (hi j e).symm) hm)).trans
    rw [sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_univ _)) (by positivity)
  rw [show 2*C*(1+harmonic V) * densityFee V (Fintype.card I) C * (Fintype.card I * (m:ℝ)/D) =
    2*C * (Fintype.card I * ((1+harmonic V)*(m:ℝ)/D)) * densityFee V (Fintype.card I) C by ring]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hb (by positivity)) (fee_nonneg (by positivity) ..)

theorem crude_estimate [Nonempty I] (s : I → ℕ) (pq : ∀ p ∈ Q, Nat.Prime p) (hs : Q ⊆ V)
    (hc : 1 ≤ C) {F : ℕ → ℝ} (h : ∀ x, |F x| ≤ 2*C*shell Q x^2) :
    |avg (periodOf Q) (fun x => ∏ j, F (x+s j))| ≤ densityFee V (Fintype.card I) C := by
  apply (abs_avg_le ..).trans
  refine le_trans ?_ (envelope s pq hs univ hc)
  apply avg_mono
  intro x; rw [abs_prod]
  exact prod_le_prod₀ (fun _ _ => abs_nonneg _) fun j _ => h _

#print axioms unique_test
end LeastPrimeBitBounds
