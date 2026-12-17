import Std

namespace Factoring

/-- Project the first already-written binary output word. -/
def first (xs : List (List Bool)) : List Bool := xs.headD []

theorem first_prime_divisor {n : Nat} {xs : List (List Bool)}
    {decode : List Bool → Nat} {prime : Nat → Prop}
    (hn : 2 ≤ n) (hc : ¬ prime n) (hmin : ∀ p, prime p → 1 < p)
    (hprod : (xs.map decode).prod = n) (hp : ∀ p ∈ xs.map decode, prime p) :
    let d := decode (first xs)
    prime d ∧ 1 < d ∧ d < n ∧ d ∣ n := by
  cases xs with
  | nil => simp at hprod; omega
  | cons x xs =>
    have hx := hp (decode x) (by simp)
    have hd : decode x ∣ n := by
      rw [← hprod, List.map_cons, List.prod_cons]
      exact Nat.dvd_mul_right _ _
    have hne : decode x ≠ n := fun eq => hc (eq ▸ hx)
    exact ⟨hx, hmin _ hx, Nat.lt_of_le_of_ne (Nat.le_of_dvd (by omega) hd) hne, hd⟩

#print axioms first_prime_divisor

end Factoring
