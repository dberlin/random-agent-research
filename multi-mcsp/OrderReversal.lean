module

public import Capacity

@[expose] public section
noncomputable section
namespace Multi.OrderReversal
open Finset Classical Counting

abbrev Orders (m : ℕ) := Equiv.Perm (Fin m)
abbrev Graphs (h : ℕ) := Fin 9 → Equiv.Perm (Fin h)

private theorem population {k n : ℕ} (hn : 2^k ≤ n) :
    2^(k*n) ≤ n.factorial * 2^(2*n) := by
  rw [pow_mul, two_mul]
  exact (Nat.pow_le_pow_left hn n).trans (factorial_bound n n)

/-- With k = floor(log₂ h), allow 131072 · 2^k as the base in the gate count.
    The last inequality is an integer gate cutoff with no rounding convention. -/
structure Cut (u k N s r : ℕ) : Prop where
  size : 3*(u+s) ≤ 2^(k+17)
  budget : k*s + 21*s + 2*u + r + 2*N ≤ k*N

/-- For r = h (also after doubling for Markov), it suffices to lose
    ceil(27 N / k) gates from N, provided u ≤ N and N ≤ 18504 · 2^k.
    This covers the full dictionary allowance of 512 columns per vertex. -/
theorem dyadic {u k N s r : ℕ} (inputs : u ≤ N) (scale : N ≤ 18504 * 2^k)
    (rate : r ≤ 2*N) (hs : s ≤ N) (gap : k*s + 27*N ≤ k*N) : Cut u k N s r := by
  constructor
  · rw [pow_add, Nat.mul_comm (2^k)]
    omega
  · omega

private theorem tail {u k N s r P : ℕ} (cut : Cut u k N s r)
    (pop : 2^(k*N) ≤ P * 2^(2*N)) : capacity u s * 2^r ≤ P := by
  apply Nat.le_of_mul_le_mul_right _ (show 0 < 2^(2*N) by positivity)
  apply le_trans _ pop
  calc
    _ ≤ 2^s * (2^(u+s) * (2^(k+17))^s * 2^(u+s+s)) * 2^r * 2^(2*N) := by
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul
        (Nat.lt_two_pow_self (n := s)) (Nat.mul_le_mul_right _ (Nat.mul_le_mul
          (Nat.lt_two_pow_self (n := u+s)).le (Nat.pow_le_pow_left cut.size s)))))
    _ ≤ _ := by
      rw [← pow_mul]
      simp only [← pow_add, Nat.add_mul]
      apply Nat.pow_le_pow_right (by decide)
      have := cut.budget
      omega

private theorem count {X D : Type} [Fintype X] [Fintype D] (enc : X → Table D)
    (inj : Function.Injective enc) (s : ℕ) :
    #{x | Fits {enc x} s} ≤ capacity (Fintype.card D + 1) s := by
  let W := univ.filter fun x => Fits {enc x} s
  change W.card ≤ _
  rw [← card_image_of_injective W inj]
  apply scalar
  intro t ht
  obtain ⟨x,hx,rfl⟩ := mem_image.mp ht
  exact (mem_filter.mp hx).2

private theorem markov {X Y : Type} [Fintype X] [Fintype Y] (p : X × Y → Prop)
    (r : ℕ) (small : #{z | p z} * 2^(r+r) ≤ Fintype.card X * Fintype.card Y) :
    #{y | Fintype.card X < #{x | p (x,y)} * 2^r} * 2^r ≤ Fintype.card Y := by
  let f (y : Y) := #{x | p (x,y)}
  let B := univ.filter fun y => Fintype.card X < f y * 2^r
  by_cases hx : Fintype.card X = 0
  · have zero (y : Y) : f y = 0 := Nat.eq_zero_of_le_zero
      ((card_le_univ _).trans hx.le)
    simp [show ∀ y, #{x | p (x,y)} = 0 from zero]
  have total : ∑ y, f y = #{z | p z} := by
    simp only [f, card_filter, Fintype.sum_prod_type]
    exact sum_comm
  apply Nat.le_of_mul_le_mul_left _ (Nat.pos_of_ne_zero hx)
  calc
    Fintype.card X * (B.card * 2^r) = (∑ _y ∈ B, Fintype.card X) * 2^r := by
      simp only [sum_const, smul_eq_mul, ← mul_assoc, Nat.mul_comm (Fintype.card X) B.card]
    _ ≤ (∑ y ∈ B, f y * 2^r) * 2^r := Nat.mul_le_mul_right _
      (sum_le_sum fun y hy => (mem_filter.mp hy).2.le)
    _ ≤ (∑ y, f y * 2^r) * 2^r := Nat.mul_le_mul_right _
      (sum_le_sum_of_subset (subset_univ _))
    _ ≤ _ := by rw [← sum_mul, total, mul_assoc, ← pow_add]; exact small

variable {D : Type} [Fintype D] {h m k s r : ℕ}

theorem typical (yes : Graphs h × Orders m → Table D) (inj : Function.Injective yes)
    (hh : 2^k ≤ h) (hm : 2^k ≤ m) (cut : Cut (Fintype.card D + 1) k (9*h+m) s (r+r)) :
    #{p : Orders m | h.factorial^9 < #{g : Graphs h | Fits {yes (g,p)} s} * 2^r} * 2^r ≤
      m.factorial := by
  have G : Fintype.card (Graphs h) = h.factorial^9 := by
    simp only [Graphs, Fintype.card_fun, Fintype.card_perm, Fintype.card_fin]
  have M : Fintype.card (Orders m) = m.factorial := by simp [Orders, Fintype.card_perm]
  rw [← G, ← M]
  apply markov (fun z => Fits {yes z} s)
  apply (Nat.mul_le_mul_right _ (count yes inj s)).trans
  apply tail cut
  rw [G, M, Nat.mul_add, Nat.mul_add 2, pow_add, pow_add 2 (2*(9*h)),
    Nat.mul_left_comm k 9, Nat.mul_left_comm 2 9, Nat.mul_comm 9 (k*h),
    Nat.mul_comm 9 (2*h), pow_mul, pow_mul 2 (2*h)]
  have a := Nat.mul_le_mul (Nat.pow_le_pow_left (population hh) 9) (population hm)
  rw [mul_pow] at a
  exact a.trans_eq (mul_mul_mul_comm _ _ _ _)

theorem fixedNo (no : Orders m → Table D) (inj : Function.Injective no)
    (hm : 2^k ≤ m) (cut : Cut (Fintype.card D + 1) k m s r) :
    #{p | Fits {no p} s} * 2^r ≤ m.factorial :=
  (Nat.mul_le_mul_right _ (count no inj s)).trans (tail cut (population hm))

theorem cheapest (yes : Graphs h × Orders m → Table D) (inj : Function.Injective yes)
    (hh : 2^k ≤ h) (cut : Cut (Fintype.card D + 1) k (9*h) s r) :
    #{g : Graphs h | ∃ p, Fits {yes (g,p)} s} * 2^r ≤ h.factorial^9 := by
  let W := univ.filter fun z => Fits {yes z} s
  have sub : univ.filter (fun g => ∃ p, Fits {yes (g,p)} s) ⊆ W.image Prod.fst := by
    intro g hg
    obtain ⟨p,hp⟩ := (mem_filter.mp hg).2
    exact mem_image.mpr ⟨(g,p), mem_filter.mpr ⟨mem_univ _,hp⟩,rfl⟩
  apply (Nat.mul_le_mul_right _ ((card_le_card sub).trans
    (card_image_le.trans (count yes inj s)))).trans
  apply tail cut
  rw [Nat.mul_left_comm k 9, Nat.mul_left_comm 2 9, Nat.mul_comm 9 (k*h),
    Nat.mul_comm 9 (2*h), pow_mul, pow_mul 2 (2*h), ← mul_pow]
  exact Nat.pow_le_pow_left (population hh) 9

#check dyadic
#print axioms dyadic
#check typical
#check fixedNo
#check cheapest
#print axioms typical
#print axioms fixedNo
#print axioms cheapest
end Multi.OrderReversal
