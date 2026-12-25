module

public import LevelMatchCount

@[expose] public section
namespace SliceCore.LevelMatch

/-- Bound the factorial loss using the middle binomial coefficient. -/
private lemma choose_scaled (n k : ℕ) : k^k * n.choose k ≤ (4*n)^k := by
  have h : k^k ≤ k.factorial * 4^k := by
    calc
      _ ≤ (2*k+1-k)^k := Nat.pow_le_pow_left (by omega) _
      _ ≤ (2*k).descFactorial k := Nat.pow_sub_le_descFactorial _ _
      _ ≤ _ := by
        rw [Nat.descFactorial_eq_factorial_mul_choose]
        have b := Nat.choose_le_two_pow (2*k) k
        rw [pow_mul] at b
        exact Nat.mul_le_mul_left _ b
  calc
    _ ≤ k.factorial * 4^k * n.choose k := Nat.mul_le_mul_right _ h
    _ = 4^k * n.descFactorial k := by rw [Nat.descFactorial_eq_factorial_mul_choose]; ring
    _ ≤ _ := by rw [mul_pow]; exact Nat.mul_le_mul_left _ (Nat.descFactorial_le_pow _ _)

/-- Cross-multiplied count of the hole set and the padded blocker set, with C = 4r. -/
theorem sparse_choice_bound (r L n m : ℕ) (hr : 1 ≤ r) (hL : 1 ≤ L) :
    m^((L+1)*m) * (n.choose m * (r*n).choose (L*m)) ≤ (4*r*n)^((L+1)*m) := by
  rw [Nat.succ_mul, pow_add, pow_add, mul_comm (n.choose m), mul_mul_mul_comm]
  apply Nat.mul_le_mul
  · rw [mul_assoc 4]
    exact (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (Nat.le_mul_of_pos_left m hL) _)).trans
      (choose_scaled _ _)
  · exact (choose_scaled _ _).trans (Nat.pow_le_pow_left
      (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ hr)) _)

/-- Spend E powers on the scale n/m, then use the uniform gap to pay for the constants. -/
private lemma absorb {C a n m D E t : ℕ} (hc : 0 < C) (hd : D ≤ E)
    (hn : 4*(a*m) ≤ n) (ht : (1+C*a)*E ≤ t) :
    n^E * C^D * (a*m)^t ≤ m^E * n^t := by
  rw [add_mul, one_mul] at ht
  obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le ((Nat.le_add_right E _).trans ht)
  have hs : C*a*E ≤ s := Nat.le_of_add_le_add_left ht
  have b : C^D * a^E ≤ 4^s := by
    calc
      _ ≤ C^E * a^E := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hc hd)
      _ = (C*a)^E := (mul_pow ..).symm
      _ ≤ (4^(C*a))^E := Nat.pow_le_pow_left
        (Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left (by decide) _)) _
      _ ≤ _ := by rw [← pow_mul]; exact Nat.pow_le_pow_right (by decide) hs
  calc
    _ = m^E * n^E * ((C^D * a^E) * (a*m)^s) := by ring
    _ ≤ m^E * n^E * (4^s * (a*m)^s) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ b)
    _ ≤ _ := by
      rw [← mul_pow 4, pow_add n, ← mul_assoc (m^E)]
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hn _)

/-- Uniform numerical union estimate for every sufficiently large repetition count. -/
theorem sparse_power_bound (r L : ℕ) (hr : 1 ≤ r) (hL : 1 ≤ L) :
    ∃ K₀ : ℕ, ∀ K ≥ K₀, ∀ {n m p P : ℕ}, 2 ≤ m → 8*L*m ≤ n →
      n^(m-1)*p ≤ (2*L*m)^(m-1)*P →
      n^(2*m) * (n.choose m * (r*n).choose (L*m)) * p^K ≤ m^(2*m)*P^K := by
  let C := 4*r
  let a := 2*L
  refine ⟨(1+C*a)*(L+3)*2, ?_⟩
  intro K hK n m p P hm hn hp
  let D := (L+1)*m
  let E := 2*m+D
  let t := (m-1)*K
  have ht : (1+C*a)*E ≤ t := by
    calc
      _ = (1+C*a)*(L+3)*m := by unfold E D; ring
      _ ≤ (1+C*a)*(L+3)*(2*(m-1)) := Nat.mul_le_mul_left _ (by omega)
      _ ≤ _ := by rw [← mul_assoc, mul_comm]; exact Nat.mul_le_mul_left _ hK
  have hgap : 4*(a*m) ≤ n := by unfold a; convert hn using 1; ring
  have h := absorb (show 0 < C by unfold C; positivity) (show D ≤ E by unfold E; omega) hgap ht
  have count : m^D * (n.choose m * (r*n).choose (L*m)) ≤ C^D * n^D := by
    rw [← mul_pow]
    exact sparse_choice_bound r L n m hr hL
  have prob : n^t * p^K ≤ (a*m)^t * P^K := by
    unfold t
    rw [pow_mul, pow_mul (a*m), ← mul_pow, ← mul_pow]
    exact Nat.pow_le_pow_left hp _
  have hnpos : 0 < n := lt_of_lt_of_le (by positivity) hn
  apply Nat.le_of_mul_le_mul_left _ (show 0 < m^D * n^t by positivity)
  calc
    _ = n^(2*m) * (m^D * (n.choose m * (r*n).choose (L*m))) * (n^t * p^K) := by ring
    _ ≤ n^(2*m) * (C^D * n^D) * ((a*m)^t * P^K) :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ count) prob
    _ = n^E * C^D * (a*m)^t * P^K := by unfold E; ring
    _ ≤ m^E * n^t * P^K := Nat.mul_le_mul_right _ h
    _ = _ := by unfold E; ring

#check sparse_choice_bound
#print axioms sparse_choice_bound
#check sparse_power_bound
#print axioms sparse_power_bound
end SliceCore.LevelMatch
