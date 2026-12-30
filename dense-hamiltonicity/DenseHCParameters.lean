module

public import DenseHCPacking
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Nat.Find
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.Ring

@[expose] public section

namespace DenseHC
namespace Parameters
open Sum

def ordered (a : ℕ) : Fin a ⊕ (Bool × Pair a) → Fin a × Fin a
  | inl i => (i,i)
  | inr (false,p) => p.val
  | inr (true,p) => (p.val.2,p.val.1)

theorem ordered_bij (a : ℕ) : Function.Bijective (ordered a) := by
  constructor
  · rintro (i|⟨d,p⟩) (j|⟨e,q⟩) he
    · exact congrArg inl (congrArg Prod.fst he)
    · have hq := q.property
      cases e <;> simp only [ordered] at he
      all_goals have hl := congrArg Prod.fst he; have hr := congrArg Prod.snd he
      all_goals simp only at hl hr; omega
    · have hp := p.property
      cases d <;> simp only [ordered] at he
      all_goals have hl := congrArg Prod.fst he; have hr := congrArg Prod.snd he
      all_goals simp only at hl hr; omega
    · have hp := p.property
      have hq := q.property
      cases d <;> cases e <;> simp only [ordered] at he
      · exact congrArg (fun r => inr (false,r)) (Subtype.ext he)
      · have hl := congrArg Prod.fst he
        have hr := congrArg Prod.snd he
        simp only at hl hr
        omega
      · have hl := congrArg Prod.fst he
        have hr := congrArg Prod.snd he
        simp only at hl hr
        omega
      · have hl := congrArg Prod.fst he
        have hr := congrArg Prod.snd he
        exact congrArg (fun r => inr (true,r)) (Subtype.ext (Prod.ext hr hl))
  · rintro ⟨i,j⟩
    rcases lt_trichotomy i j with h|h|h
    · exact ⟨inr (false,⟨(i,j),h⟩),rfl⟩
    · subst j
      exact ⟨inl i,rfl⟩
    · exact ⟨inr (true,⟨(j,i),h⟩),rfl⟩

theorem cardPair (a : ℕ) : a + 2 * Fintype.card (Pair a) = a * a := by
  simpa only [Fintype.card_sum,Fintype.card_prod,Fintype.card_bool,Fintype.card_fin] using
    Fintype.card_congr (Equiv.ofBijective _ (ordered_bij a))

/-- Bernoulli in denominator-free form. -/
theorem bernoulli (a k : ℕ) : a^k * a ≤ (a-1)^k * a + k * a^k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ,pow_succ]
    have bound := Nat.mul_le_mul_right (a-1) ih
    have ha : a ≤ a-1+1 := by omega
    calc
      a^k * a * a ≤ a^k * a * (a-1+1) := Nat.mul_le_mul_left _ ha
      _ = a^k * a * (a-1) + a^k * a := by ring
      _ ≤ ((a-1)^k * a + k * a^k) * (a-1) + a^k * a := Nat.add_le_add_right bound _
      _ ≤ (a-1)^k * (a-1) * a + (k+1) * (a^k * a) := by
        have h := Nat.mul_le_mul_left (k * a^k) (Nat.sub_le a 1)
        nlinarith

theorem matching_bounds {b k : ℕ} (hk : 1 ≤ k) (lo : 2^k ≤ 2*b) (hi : b ≤ 2^k) :
    let q := (2*k)^k
    let T := Fintype.card (Pair (2*k))^k
    T*b ≤ q^2 ∧ q^2 ≤ 4*(T*b) := by
  let a := 2*k
  have h : 2 * Fintype.card (Pair a) = a * (a-1) := by
    have h' := cardPair a
    have ha : a-1+1 = a := by unfold a; omega
    have eq := congrArg (a * ·) ha
    rw [Nat.mul_add,Nat.mul_one] at eq
    omega
  have he := congrArg (fun v => v^k) h
  simp only [mul_pow] at he
  have lower : a^k ≤ 2 * (a-1)^k := by
    have hb := bernoulli a k
    apply Nat.le_of_mul_le_mul_left _ (show 0 < k by omega)
    unfold a at *
    nlinarith
  have upper : (a-1)^k ≤ a^k := Nat.pow_le_pow_left (Nat.sub_le a 1) k
  change Fintype.card (Pair a)^k * b ≤ (a^k)^2 ∧ (a^k)^2 ≤ 4*(Fintype.card (Pair a)^k*b)
  constructor
  · calc
      _ ≤ 2^k * Fintype.card (Pair a)^k := by rw [mul_comm]; gcongr
      _ = a^k * (a-1)^k := he
      _ ≤ (a^k)^2 := by rw [sq]; gcongr
  · calc
      _ ≤ a^k * (2*(a-1)^k) := by rw [sq]; gcongr
      _ = 2 * (2^k * Fintype.card (Pair a)^k) := by rw [he]; ring
      _ ≤ 2 * ((2*b)*Fintype.card (Pair a)^k) := by gcongr
      _ = _ := by ring

theorem small_overhead {k w : ℕ} (hk : 12 ≤ k) (hw : 2^k ≤ 4*w) :
    (((2*k)^k)^2)^2 ≤ 2^w := by
  have grow : 16 * k * (k+1) ≤ 2^k := by
    clear hw
    induction k, hk using Nat.le_induction with
    | base => decide
    | succ k h ih => rw [pow_succ]; nlinarith
  have hpow : 2*k ≤ 2^(k+1) := by rw [pow_succ]; nlinarith
  calc
    _ ≤ (((2^(k+1))^k)^2)^2 := by gcongr
    _ = 2^((k+1)*k*2*2) := by rw [pow_mul,pow_mul,pow_mul]
    _ ≤ _ := by
      apply Nat.pow_le_pow_right (by decide : 0 < 2)
      nlinarith

theorem macroBound {P T b q : ℕ} (ht : 0 < T) (hq : q^2 ≤ 4*(T*b)) (small : q^2 ≤ P*b) :
    ∃ m, P ≤ m^2*T ∧ (m*q)^2 ≤ 16*(P*b) := by
  have ex : ∃ m, P ≤ m^2*T := by
    refine ⟨P,?_⟩
    have hp : P ≤ P^2 := by cases P <;> nlinarith
    exact le_trans hp (Nat.le_mul_of_pos_right _ ht)
  let m := Nat.find ex
  refine ⟨m,Nat.find_spec ex,?_⟩
  by_cases h : m ≤ 1
  · have h' : m*q ≤ q := by simpa using Nat.mul_le_mul_right q h
    nlinarith [Nat.pow_le_pow_left h' 2]
  · have prev := Nat.find_min ex (show m-1 < Nat.find ex by change m-1 < m; omega)
    have hm : m ≤ 2*(m-1) := by omega
    calc
      _ = m^2 * q^2 := mul_pow _ _ _
      _ ≤ (2*(m-1))^2 * (4*(T*b)) := by gcongr
      _ = 16*(((m-1)^2*T)*b) := by ring
      _ ≤ 16*(P*b) := by
        have : (m-1)^2*T ≤ P := by omega
        gcongr

end Parameters
end DenseHC
