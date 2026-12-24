module

public import Capacity

@[expose] public section
noncomputable section
namespace Multi.OrderedFamily
open Finset Classical Counting

private theorem upper_bits {m B d u s : ℕ} (hm : m ≤ 2^(B+d)) (hu : u ≤ m)
    (hs : s ≤ 2*m) : capacity u s ≤ 2^((B+d+5)*(s+1)+5*m) := by
  have first : u+s ≤ 2^(B+d+2) := by rw [pow_add]; omega
  have rest : 3*(u+s) ≤ 2^(B+d+4) := by rw [pow_add]; omega
  calc
    capacity u s ≤ 2^(s+1) * (2^(B+d+2) * (2^(B+d+4))^s * 2^(5*m)) := by
      exact Nat.mul_le_mul (Nat.lt_two_pow_self).le (Nat.mul_le_mul
        (Nat.mul_le_mul first (Nat.pow_le_pow_left rest s))
        (Nat.pow_le_pow_right (by decide) (by omega)))
    _ ≤ _ := by
      rw [← pow_mul, ← pow_add, ← pow_add, ← pow_add]
      exact Nat.pow_le_pow_right (by decide) (by nlinarith)

private theorem lower_bits {e m B : ℕ} (hm : 2^B ≤ m) :
    2^(B*(e+m)) ≤ ((2^B)^e * m.factorial) * 2^(m+m) := by
  rw [mul_add, pow_add, pow_mul, pow_mul, mul_assoc]
  exact Nat.mul_le_mul_left _ ((Nat.pow_le_pow_left hm m).trans (factorial_bound m m))

/-- The numerical comparison allows a further r bits to distinguish inputs
    with the same image. It controls the whole affordable subfamily. -/
private theorem tail {m e B l s u r N : ℕ} (hm : m ≤ 2^(B+(2*l+1)))
    (lo : 2^B ≤ m) (auxCost : B*m ≤ B*e + m) (hu : u ≤ m)
    (thin : B*s + (6*l+28)*m + r ≤ B*(2*m)) (hB : 0 < B)
    (small : N ≤ capacity u s * 2^r) :
    N * 2^m ≤ (2^B)^e * m.factorial := by
  have hs := Nat.le_of_mul_le_mul_left (show B*s ≤ B*(2*m) by omega) hB
  have bm : B ≤ m := (Nat.lt_two_pow_self).le.trans lo
  have sm : s+1 ≤ 3*m := by omega
  have exp : (B+(2*l+1)+5)*(s+1)+5*m+r+m+(m+m) ≤ B*(e+m) := by
    nlinarith only [thin, auxCost, bm, Nat.mul_le_mul_left (2*l+6) sm]
  apply Nat.le_of_mul_le_mul_right _ (show 0 < 2^(m+m) by positivity)
  calc
    _ ≤ (2^((B+(2*l+1)+5)*(s+1)+5*m) * 2^r) * 2^m * 2^(m+m) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
        (small.trans (Nat.mul_le_mul_right _ (upper_bits hm hu hs))))
    _ = 2^((B+(2*l+1)+5)*(s+1)+5*m+r+m+(m+m)) := by rw [← pow_add, ← pow_add, ← pow_add]
    _ ≤ _ := (Nat.pow_le_pow_right (by decide) exp).trans (lower_bits lo)

/-- Most of these ordered Section 2 instances are expensive under any encoding
    with small fibres, despite a joint budget of m+c. No evaluation rule is imposed. -/
theorem recovery {a B l : ℕ} {D : Type} [Fintype D] (hB : 0 < B)
    (ha : 1024*B ≤ a) (ha' : a ≤ 2^l) (s r : ℕ) :
    let b := 2^B
    let c := a*b
    let n := c+c
    let m := width n c a
    ∀ (v : Labels c a b n) (enc : (Fin m → Table (CodeBit n)) → Table D),
      Fintype.card D + 1 ≤ m → B*s + (6*l+28)*m + r ≤ B*(2*m) →
      (∀ t, #{x | enc (orderedColumns v x) = t} ≤ 2^r) →
      (∀ x, Fits (univ.image (orderedColumns v x)) (m+c)) ∧
      #{x | Fits {enc (orderedColumns v x)} s} * 2^m ≤ Fintype.card (Index c a b m) := by
  intro b c n m v enc hu thin fibres
  have apos : 1 ≤ a := by omega
  have bp : 0 < b := by unfold b; positivity
  have bc : b ≤ c := Nat.le_mul_of_pos_left _ apos
  have hn : 2 ≤ n := by unfold n; omega
  have ce : c ≤ c*a := Nat.le_mul_of_pos_right _ apos
  have lo : b ≤ m := bc.trans (ce.trans (Nat.le_add_left _ _))
  have cost : B*(aux n).card ≤ c*a := by
    calc
      _ ≤ B*(512*n) := Nat.mul_le_mul_left _ (aux_spec hn).2
      _ = c*(1024*B) := by unfold n; ring
      _ ≤ _ := Nat.mul_le_mul_left _ ha
  have ae := (Nat.le_mul_of_pos_left _ hB).trans cost
  have bitCost : B*m ≤ B*(c*a) + m := by unfold m width; rw [mul_add]; omega
  have hm : m ≤ 2^(B+(2*l+1)) := by
    calc
      m ≤ (c*a)*2 := by unfold m width; omega
      _ = (a*a)*b*2 := by unfold c; ring
      _ ≤ (2^l*2^l)*b*2 := Nat.mul_le_mul_right _
        (Nat.mul_le_mul_right _ (Nat.mul_le_mul ha' ha'))
      _ = _ := by unfold b; rw [show 2*l = l+l by omega, pow_add, pow_add, pow_add]; ring
  refine ⟨fun x => ?_, ?_⟩
  · rw [section_set]
    exact affordable hn v x.1
  · rw [population]
    exact tail hm lo bitCost hu thin hB (cheap (enc ∘ orderedColumns v) s (2^r) fibres)

theorem labels_exist (a b : ℕ) : Nonempty (Labels (a*b) a b (a*b+a*b)) :=
  ⟨Fintype.equivOfCardEq (by simp)⟩

/-- A decoder need only be correct on the indicated family. -/
theorem decoder_fibre {a b c n : ℕ} {D : Type} (v : Labels c a b n)
    (enc : (Fin (width n c a) → Table (CodeBit n)) → Table D)
    (dec : Table D → Fin (width n c a) → Table (CodeBit n))
    (correct : ∀ x, dec (enc (orderedColumns v x)) = orderedColumns v x) (t : Table D) :
    #{x | enc (orderedColumns v x) = t} ≤ 2^0 := by
  rw [pow_zero]
  apply card_le_one.mpr
  intro x hx y hy
  apply faithful v
  rw [← correct x, ← correct y, (mem_filter.mp hx).2, (mem_filter.mp hy).2]

#check recovery
#check decoder_fibre
#print axioms recovery
#print axioms labels_exist
#print axioms decoder_fibre
end Multi.OrderedFamily
