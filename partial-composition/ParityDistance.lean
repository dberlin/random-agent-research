module
public import ParityFields

@[expose] public section
namespace PartialComposition.Secret.Linear.ParityPrice
open Finset LocalRead
open scoped Classical
noncomputable section
variable {m N : ℕ}

private def support (g : Mask m) : Finset (Fin m) :=
  univ.filter fun i => g.val (2^i.val) = -1

private theorem next_bit (x n : ℕ) :
    x % 2^(n+1) = (x % 2^n) ^^^ (if x.testBit n then 2^n else 0) := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_xor, Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow]
  by_cases e : n = i
  · subst i
    cases x.testBit n <;> simp
  · have lt : i < n + 1 ↔ i < n := by omega
    cases x.testBit n <;> simp [lt, e]

/-- Reveal bits from low to high, retaining just the powers of two on which
    the character takes the negative sign. -/
private theorem mask_bits (g : Mask m) (x : ℕ) :
    g.val x = ∏ i ∈ support g, sgn (!(x.testBit i.val)) := by
  have aux (n : ℕ) : g.val (x % 2^n) =
      ∏ i : Fin n, if g.val (2^i.val) = -1 then sgn (!(x.testBit i.val)) else 1 := by
    induction n with
    | zero => simp [Nat.mod_one, g.zero]
    | succ n ih =>
      rw [next_bit, g.add, ih, Fin.prod_univ_castSucc]
      congr 1
      change g.val (if x.testBit n then 2^n else 0) =
        if g.val (2^n) = -1 then sgn (!(x.testBit n)) else 1
      have sq : g.val (2^n) ^ 2 = 1 := by rw [sq, g.sq]
      rcases sq_eq_one_iff.mp sq with h | h <;> cases x.testBit n <;> norm_num [g.zero, h, sgn]
  rw [← g.trunc x, support, prod_filter]
  exact aux m

private theorem reader_bits (g : Mask (labels N)) (z : Group N → Bool) :
    g.val (reader N z).val = ∏ j, if z j then
      ∏ i ∈ support g, sgn (greedyColumns (Equiv.refl _) (groups N) j i) else 1 := by
  rw [mask_bits]
  have bit (i : Fin (labels N)) : (!(reader N z).val.testBit i.val) =
      signs (labels N) (reader N z) i := by rw [← word_bit]; rfl
  simp_rw [bit, reader, readBits, Equiv.apply_symm_apply, parity_sign]
  rw [prod_comm]
  refine prod_congr rfl fun j _ => ?_
  cases z j <;> simp

private theorem column_bits (g : Mask (labels N)) (j : Group N) :
    g.val (column N j) = ∏ i ∈ support g,
      sgn (greedyColumns (Equiv.refl _) (groups N) j i) := by
  simp only [column, reader_bits, decide_eq_true_eq, prod_ite_eq', mem_univ, ite_true]

theorem column_product (g : Mask (labels N)) (z : Group N → Bool) :
    g.val (reader N z).val = ∏ j, if z j then g.val (column N j) else 1 := by
  simp_rw [column_bits]
  exact reader_bits g z

theorem active_distance (large : 16 ≤ depth N) (g : Mask (labels N)) (ne : ∃ x, g.val x ≠ 1) :
    4 * groups N / 11 + 1 ≤ (active N g).card := by
  have nonempty : (support g).Nonempty := by
    obtain ⟨x,hx⟩ := ne
    apply nonempty_iff_ne_empty.mpr
    intro empty
    exact hx (by rw [mask_bits, empty, prod_empty])
  obtain ⟨hk,hp,_⟩ := group_bound large
  simp only [active, column_bits]
  exact RecoveryBound.distance hk (by omega) (support g) nonempty

#check column_product
#print axioms column_product
#check active_distance
#print axioms active_distance
end
end PartialComposition.Secret.Linear.ParityPrice
