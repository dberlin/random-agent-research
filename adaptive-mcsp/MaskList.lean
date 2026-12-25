module

public import SpliceModel
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section
namespace AdaptiveMCSP
open Finset

variable {X A : Type} [Fintype X]

private theorem sign_sq (b : Bool) : sign b ^ 2 = 1 := by
  cases b <;> simp [sign]

private theorem full_self_dot (f : X → Bool) : dot univ f f = Fintype.card X := by
  simp [dot, ← sq, sign_sq]

/-- Expand the energy of a signed sum, charging one full diagonal entry per row. -/
private theorem signed_energy_le (f : A → X → Bool) (t : Finset A) (w : A → ℤ)
    (hw : ∀ a, |w a| = 1) (c : ℤ) (hc : 0 ≤ c)
    (hpair : ∀ a ∈ t, ∀ b ∈ t, a ≠ b → c * |dot univ (f a) (f b)| ≤ Fintype.card X) :
    c * (∑ x, (∑ a ∈ t, w a * sign (f a x)) ^ 2) ≤
      (t.card : ℤ) * ((t.card : ℤ) * Fintype.card X + c * Fintype.card X) := by
  classical
  let N : ℤ := Fintype.card X
  have hN : 0 ≤ N := Int.natCast_nonneg _
  have entry (a b : A) (ha : a ∈ t) (hb : b ∈ t) :
      c * (w a * w b * dot univ (f a) (f b)) ≤ N + if a = b then c * N else 0 := by
    calc
      _ ≤ c * |w a * w b * dot univ (f a) (f b)| :=
        mul_le_mul_of_nonneg_left (le_abs_self _) hc
      _ = c * |dot univ (f a) (f b)| := by rw [abs_mul, abs_mul, hw, hw, one_mul, one_mul]
      _ ≤ _ := by
        by_cases h : a = b
        · subst b
          rw [ite_eq_left rfl, full_self_dot, abs_of_nonneg hN]
          exact le_add_of_nonneg_left hN
        · rw [ite_eq_right h, add_zero]
          exact hpair a ha b hb h
  calc
    _ = ∑ a ∈ t, ∑ b ∈ t, c * (w a * w b * dot univ (f a) (f b)) := by
      simp_rw [sq, sum_mul_sum]
      rw [sum_comm, mul_sum]
      refine sum_congr rfl fun a _ => ?_
      rw [sum_comm, mul_sum]
      refine sum_congr rfl fun b _ => ?_
      unfold dot
      congr 1
      rw [mul_sum]
      exact sum_congr rfl fun x _ => by ring
    _ ≤ ∑ a ∈ t, ∑ b ∈ t, (N + if a = b then c * N else 0) :=
      sum_le_sum fun a ha => sum_le_sum fun b hb => entry a b ha hb
    _ = _ := by
      rw [← nsmul_eq_mul, ← sum_const]
      refine sum_congr rfl fun a ha => ?_
      rw [sum_add_distrib, sum_const, nsmul_eq_mul, sum_ite_eq, ite_eq_left ha]

/-- A large masked inner product forces large energy on the entire domain. -/
private theorem masked_energy_ge [Nonempty X] (g : X → Bool) (r : Finset X)
    (S : X → ℤ) (m q u : ℤ) (hm : 0 ≤ m) (hq : 0 ≤ q)
    (small : q ^ 2 * r.card ≤ u ^ 2 * Fintype.card X)
    (h : m * Fintype.card X ≤ q * ∑ x ∈ r, sign (g x) * S x) :
    m ^ 2 * Fintype.card X ≤ u ^ 2 * ∑ x, S x ^ 2 := by
  have hN : (0 : ℤ) < Fintype.card X := by exact_mod_cast Fintype.card_pos (α := X)
  have hcs := sum_mul_sq_le_sq_mul_sq r (fun x => sign (g x)) S
  simp only [sign_sq, sum_const, nsmul_eq_mul, mul_one] at hcs
  apply le_of_mul_le_mul_left _ hN
  calc
    _ = (m * Fintype.card X) ^ 2 := by ring
    _ ≤ (q * ∑ x ∈ r, sign (g x) * S x) ^ 2 :=
      pow_le_pow_left₀ (mul_nonneg hm hN.le) h 2
    _ ≤ q ^ 2 * r.card * ∑ x ∈ r, S x ^ 2 := by
      rw [mul_pow, mul_assoc]
      exact mul_le_mul_of_nonneg_left hcs (pow_nonneg hq 2)
    _ ≤ u ^ 2 * Fintype.card X * ∑ x, S x ^ 2 :=
      mul_le_mul small
        (sum_le_sum_of_subset_of_nonneg (subset_univ r) fun x _ _ => sq_nonneg (S x))
        (sum_nonneg fun x _ => sq_nonneg (S x)) (mul_nonneg (sq_nonneg u) hN.le)
    _ = _ := by ring

/-- A smaller mask allows the list and pairwise bounds to use a smaller scale `u`
while keeping the correlation threshold at scale `q`. -/
theorem mask_list_bound_scaled [Nonempty X] (f : A → X → Bool) (s : Finset A) (q : ℕ)
    (hq : 1 ≤ q) (u : ℕ) (hu : 1 ≤ u)
    (hpair : ∀ a ∈ s, ∀ b ∈ s, a ≠ b →
      (2 : ℤ) * (u : ℤ) ^ 2 * |dot univ (f a) (f b)| ≤ Fintype.card X)
    (g : X → Bool) (r : Finset X) (small : q ^ 2 * r.card ≤ u ^ 2 * Fintype.card X) :
    (s.filter fun a => (Fintype.card X : ℤ) < (q : ℤ) * |dot r g (f a)|).card ≤ 2 * u ^ 2 := by
  let t := s.filter fun a => (Fintype.card X : ℤ) < (q : ℤ) * |dot r g (f a)|
  let w := fun a => if 0 ≤ dot r g (f a) then (1 : ℤ) else -1
  let S := fun x => ∑ a ∈ t, w a * sign (f a x)
  have hw (a : A) : |w a| = 1 := by unfold w; split <;> simp
  have halign (a : A) : w a * dot r g (f a) = |dot r g (f a)| := by
    unfold w
    split
    · next h => rw [one_mul, abs_of_nonneg h]
    · next h => rw [neg_one_mul, abs_of_neg (lt_of_not_ge h)]
  have hlarge : (t.card : ℤ) * Fintype.card X ≤ (q : ℤ) * ∑ x ∈ r, sign (g x) * S x := by
    calc
      _ = ∑ _a ∈ t, (Fintype.card X : ℤ) := by rw [sum_const, nsmul_eq_mul]
      _ ≤ ∑ a ∈ t, (q : ℤ) * |dot r g (f a)| :=
        sum_le_sum fun _ ha => (mem_filter.mp ha).2.le
      _ = _ := by
        simp_rw [← halign, dot, mul_sum, S, mul_sum]
        rw [sum_comm]
        exact sum_congr rfl fun x _ => sum_congr rfl fun a _ => by ring
  have hq0 : (0 : ℤ) ≤ q := le_trans zero_le_one (by exact_mod_cast hq)
  have lower := masked_energy_ge g r S t.card q u (Int.natCast_nonneg _) hq0
    (by exact_mod_cast small) hlarge
  have hu0 : (0 : ℤ) ≤ u := le_trans zero_le_one (by exact_mod_cast hu)
  have upper := signed_energy_le f t w hw (2 * (u : ℤ) ^ 2)
    (mul_nonneg (by decide) (pow_nonneg hu0 2)) fun a ha b hb =>
      hpair a (mem_filter.mp ha).1 b (mem_filter.mp hb).1
  change t.card ≤ 2 * u ^ 2
  by_cases ht : t.card = 0
  · rw [ht]; exact Nat.zero_le _
  have hpos : (0 : ℤ) < (t.card : ℤ) * Fintype.card X := by
    exact_mod_cast Nat.mul_pos (Nat.pos_of_ne_zero ht) (Fintype.card_pos (α := X))
  suffices (t.card : ℤ) ≤ 2 * (u : ℤ) ^ 2 by exact_mod_cast this
  apply le_of_mul_le_mul_left _ hpos
  unfold S at lower
  linarith only [lower, upper]

/-- For any mask, few members of a pairwise weakly correlated family have
large absolute correlation with a fixed target on that mask. -/
theorem mask_list_bound [Nonempty X] (f : A → X → Bool) (s : Finset A) (q : ℕ)
    (hq : 1 ≤ q)
    (hpair : ∀ a ∈ s, ∀ b ∈ s, a ≠ b →
      (2 : ℤ) * (q : ℤ) ^ 2 * |dot univ (f a) (f b)| ≤ Fintype.card X)
    (g : X → Bool) (r : Finset X) :
    (s.filter fun a => (Fintype.card X : ℤ) < (q : ℤ) * |dot r g (f a)|).card ≤ 2 * q ^ 2 :=
  mask_list_bound_scaled f s q hq q hq hpair g r (Nat.mul_le_mul_left _ (card_le_univ r))

#check mask_list_bound_scaled
#print axioms mask_list_bound_scaled
#check mask_list_bound
#print axioms mask_list_bound

end AdaptiveMCSP
