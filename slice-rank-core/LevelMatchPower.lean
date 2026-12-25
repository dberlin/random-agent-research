module

public import LevelMatchCount

@[expose] public section
namespace SliceCore.LevelMatch
open Finset

private lemma choose_chunks (n m a : ℕ) : n.choose (a*m) ≤ n.choose m ^ a := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [Nat.succ_mul, pow_succ, mul_comm (_ ^ a)]
    have hm : m ≤ a*m + m := by omega
    calc
      _ ≤ n.choose (a*m+m) * (a*m+m).choose m := Nat.le_mul_of_pos_right _ (Nat.choose_pos hm)
      _ = n.choose m * (n-m).choose (a*m) := by rw [Nat.choose_mul hm, Nat.add_sub_cancel]
      _ ≤ _ := Nat.mul_le_mul_left _ ((Nat.choose_le_choose _ (Nat.sub_le _ _)).trans ih)

private lemma choose_lower {n m : ℕ} (hp : 0 < m) (hl : m < n) : n ≤ n.choose m := by
  apply Nat.le_of_mul_le_mul_right _ hp
  have h := Nat.choose_mul (n := n) (k := m) (s := 1) hp
  rw [Nat.choose_one_right, Nat.choose_one_right] at h
  rw [h]
  apply Nat.mul_le_mul_left
  exact (show m ≤ m.choose (m-1) by rw [Nat.choose_symm hp, Nat.choose_one_right]).trans
    (Nat.choose_le_choose _ (by omega))

private lemma ratio {x y b n : ℕ} (hxy : y ≤ x) (h : x*b ≤ y*n) (m : ℕ) :
    x^m * b.choose m ≤ y^m * n.choose m := by
  have aux (k : ℕ) : x^k * b.descFactorial k ≤ y^k * n.descFactorial k := by
    induction k with
    | zero => simp
    | succ k ih =>
      have sub : x*(b-k) ≤ y*(n-k) := by
        rw [Nat.mul_sub, Nat.mul_sub]
        have := Nat.mul_le_mul_right k hxy
        omega
      rw [Nat.descFactorial_succ, Nat.descFactorial_succ, pow_succ', pow_succ',
        mul_mul_mul_comm x, mul_mul_mul_comm y]
      exact Nat.mul_le_mul sub ih
  have h' := aux m
  rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_eq_factorial_mul_choose,
    mul_left_comm, mul_left_comm (y^m)] at h'
  exact Nat.le_of_mul_le_mul_left h' (Nat.factorial_pos _)

private lemma amplify (C d : ℕ) (hd : 0 < d) : ∃ k : ℕ, C * d^k ≤ (d+1)^k := by
  have aux (t : ℕ) : (d+t)*d^t ≤ d*(d+1)^t := by
    induction t with
    | zero => simp
    | succ t ih =>
      calc
        _ ≤ (d+t)*d^t*(d+1) := by rw [pow_succ]; nlinarith [Nat.zero_le (t*d^t)]
        _ ≤ _ := by rw [pow_succ, ← mul_assoc]; exact Nat.mul_le_mul_right _ ih
  refine ⟨d*C, Nat.le_of_mul_le_mul_left ?_ hd⟩
  rw [← mul_assoc]
  exact (Nat.mul_le_mul_right _ (Nat.le_add_left _ d)).trans (aux _)

/-- An entirely integral union bound. The same exponent works at every scale m.
The factor 2n pays for the union over all positive m less than n. -/
theorem power_bound (a b c d : ℕ) (hd : 0 < d) (hc : 0 < c)
    (ha : ∀ m, (a*m).choose m ≤ c^m) :
    ∃ K : ℕ, ∀ {n m p P : ℕ}, 0 < m → m < n →
      (d+1)*c*(b*m) ≤ d*n →
      n.choose m * p ≤ (a*m).choose m * (b*m).choose m * P →
      2*n * (n.choose (a*m) * n.choose (b*m)) * p^K ≤ P^K := by
  let j := a+b+1
  let C := c*2^b
  obtain ⟨k,hk⟩ := amplify (2*C^j) d hd
  refine ⟨j+k, ?_⟩
  intro n m p P hm hmn hscale hp
  have h1 : n.choose m * p ≤ C^m * P := by
    apply hp.trans
    unfold C
    rw [mul_pow, ← pow_mul]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul (ha _) (Nat.choose_le_two_pow _ _))
  have h2 : (d+1)^m * p ≤ d^m * P := by
    have hr := ratio (show d ≤ (d+1)*c from (Nat.le_succ _).trans (Nat.le_mul_of_pos_right _ hc)) hscale m
    rw [mul_pow] at hr
    apply Nat.le_of_mul_le_mul_right _ (Nat.choose_pos hmn.le)
    calc
      _ = (d+1)^m * (n.choose m * p) := by ring
      _ ≤ (d+1)^m * (c^m * (b*m).choose m * P) := Nat.mul_le_mul_left _
        (hp.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (ha _))))
      _ = ((d+1)^m * c^m * (b*m).choose m) * P := by ring
      _ ≤ _ := by rw [mul_right_comm (d^m) P]; exact Nat.mul_le_mul_right _ hr
  have h3 : 2*(C^m)^j * p^k ≤ P^k := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < (d^m)^k by positivity)
    have e : (d^m)^k * (2*(C^m)^j) ≤ ((d+1)^m)^k := by
      rw [← pow_mul, mul_comm m k, pow_mul, ← pow_mul C, mul_comm m j, pow_mul,
        ← pow_mul (d+1), mul_comm m k, pow_mul]
      calc
        _ ≤ (d^k)^m * (2^m * (C^j)^m) := Nat.mul_le_mul_left _
          (Nat.mul_le_mul_right _ (by simpa using Nat.pow_le_pow_right (show 0 < 2 by decide) hm))
        _ ≤ _ := by rw [← mul_pow, ← mul_pow, mul_comm (d^k)]; exact Nat.pow_le_pow_left hk _
    rw [← mul_assoc, ← mul_pow]
    exact (Nat.mul_le_mul_right _ e).trans (by rw [← mul_pow]; exact Nat.pow_le_pow_left h2 _)
  have index : n * (n.choose (a*m) * n.choose (b*m)) ≤ n.choose m ^ j := by
    unfold j
    rw [pow_succ', pow_add]
    exact Nat.mul_le_mul (choose_lower hm hmn) (Nat.mul_le_mul (choose_chunks ..) (choose_chunks ..))
  calc
    _ = 2 * (n * (n.choose (a*m) * n.choose (b*m))) * (p^j * p^k) := by ring
    _ ≤ 2 * n.choose m ^ j * (p^j * p^k) := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ index)
    _ = (n.choose m * p)^j * (2*p^k) := by ring
    _ ≤ (C^m * P)^j * (2*p^k) := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left h1 _)
    _ = P^j * (2*(C^m)^j * p^k) := by ring
    _ ≤ _ := by rw [pow_add P j k]; exact Nat.mul_le_mul_left _ h3

#check power_bound
#print axioms power_bound
end SliceCore.LevelMatch
