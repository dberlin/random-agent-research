module

public import FEICube

@[expose] public section
namespace FEI
open Finset
open scoped BigOperators
variable {n : ℕ}

/-- A query branches on the product of the selected input signs. -/
inductive ParityTree (n : ℕ) where
  | leaf (value : Bool)
  | query (indices : Finset (Fin n)) (pos neg : ParityTree n)

namespace ParityTree

def depth : ParityTree n → ℕ
  | leaf _ => 0
  | query _ p m => max p.depth m.depth + 1

noncomputable section
open scoped Classical

def eval : ParityTree n → Cube n → Bool
  | leaf b, _ => b
  | query Q p m, x => if walsh x Q = 1 then p.eval x else m.eval x

private theorem unit_sq (x : Cube n) (S : Finset (Fin n)) : walsh x S ^ 2 = 1 := by
  unfold walsh
  rw [← prod_pow]
  exact prod_eq_one fun i _ => by cases x i <;> norm_num [sign]

private theorem shift (x : Cube n) (Q S : Finset (Fin n)) :
    walsh x ((Q \ S) ∪ (S \ Q)) = walsh x Q * walsh x S := by
  have hd : Disjoint (Q \ S) (S \ Q) := by simp [Finset.disjoint_left]; grind
  have h := unit_sq x (Q ∩ S)
  unfold walsh at *
  rw [prod_union hd, ← prod_inter_mul_prod_sdiff Q S, ← prod_inter_mul_prod_sdiff S Q,
    inter_comm S Q]
  linear_combination -(∏ i ∈ Q \ S, sign (x i)) * (∏ i ∈ S \ Q, sign (x i)) * h

private theorem mean (S : Finset (Fin n)) : ∃ z : ℤ, (𝔼 x, walsh x S) = (z : ℝ) := by
  rcases S.eq_empty_or_nonempty with rfl | ⟨i, hi⟩
  · exact ⟨1, by simp [walsh]⟩
  have e (x : Cube n) : walsh (toggle i x) S = -walsh x S := by
    have h : walsh (toggle i x) (S.erase i) = walsh x (S.erase i) :=
      prod_congr rfl fun j hj => by simp [toggle, (mem_erase.mp hj).1]
    have s : sign (toggle i x i) = -sign (x i) := by simp [toggle]; cases x i <;> norm_num [sign]
    unfold walsh at *
    rw [← mul_prod_erase _ _ hi, ← mul_prod_erase S (fun j => sign (x j)) hi, s, h, neg_mul]
  have h := avg_toggle i (fun x => walsh x S)
  simp only [e, expect_neg_distrib] at h
  exact ⟨0, by push_cast; linarith⟩

/-- Indicator of a negative answer, before conversion to the sign convention. -/
private def minus (t : ParityTree n) (x : Cube n) : ℝ := if t.eval x then 0 else 1

private theorem split_query (Q S : Finset (Fin n)) (p m : ParityTree n) :
    transform (minus (query Q p m)) S =
      (transform (minus p) S + transform (minus m) S +
       transform (minus p) ((Q \ S) ∪ (S \ Q)) - transform (minus m) ((Q \ S) ∪ (S \ Q))) / 2 := by
  have e (x : Cube n) : minus (query Q p m) x * walsh x S =
      (minus p x * walsh x S + minus m x * walsh x S +
       minus p x * walsh x ((Q \ S) ∪ (S \ Q)) - minus m x * walsh x ((Q \ S) ∪ (S \ Q))) / 2 := by
    rw [shift]
    rcases sq_eq_one_iff.mp (unit_sq x Q) with h | h
    · simp [minus, eval, h]
      ring
    · simp [minus, eval, h, show (-1 : ℝ) ≠ 1 by norm_num]
  simp only [transform, e, ← expect_div, expect_sub_distrib, expect_add_distrib]

private theorem minus_integer (t : ParityTree n) {D : ℕ} (hd : t.depth ≤ D)
    (S : Finset (Fin n)) : ∃ z : ℤ, (2 : ℝ)^D * transform (minus t) S = (z : ℝ) := by
  induction t generalizing D S with
  | leaf b =>
    obtain ⟨z, hz⟩ := mean S
    cases b
    · exact ⟨2^D * z, by simp [minus, eval, transform, hz]⟩
    · exact ⟨0, by simp [minus, eval, transform]⟩
  | query Q p m ip im =>
    simp only [depth] at hd
    cases D with
    | zero => omega
    | succ d =>
      have ⟨hp, hm⟩ := max_le_iff.mp (Nat.le_of_succ_le_succ hd)
      let T := (Q \ S) ∪ (S \ Q)
      obtain ⟨a, ha⟩ := ip hp S
      obtain ⟨b, hb⟩ := im hm S
      obtain ⟨c, hc⟩ := ip hp T
      obtain ⟨e, he⟩ := im hm T
      refine ⟨a + b + c - e, ?_⟩
      rw [pow_succ, split_query]
      push_cast
      rw [← ha, ← hb, ← hc, ← he]
      unfold T
      ring

end
end ParityTree

/-- Switching from the negative-leaf indicator to signs saves one power of two. -/
theorem parity_granular (t : ParityTree n) {f : Cube n → Bool} {D : ℕ}
    (he : t.eval = f) (hd : t.depth ≤ D) :
    ∀ S, ∃ z : ℤ, (2 : ℝ)^(D - 1) * coeff f S = (z : ℝ) := by
  subst f
  intro S
  obtain ⟨a, ha⟩ := ParityTree.mean S
  obtain ⟨b, hb⟩ := ParityTree.minus_integer t (D := D - 1 + 1) (by omega) S
  have h : coeff t.eval S = (𝔼 x, walsh x S) -
      2 * transform (ParityTree.minus t) S := by
    have e (x : Cube n) : sign (t.eval x) * walsh x S =
        walsh x S - 2 * (ParityTree.minus t x * walsh x S) := by
      cases hx : t.eval x <;> simp [sign, ParityTree.minus, hx]
      ring
    simp only [coeff, transform, e, expect_sub_distrib, mul_expect]
  refine ⟨2^(D - 1) * a - b, ?_⟩
  push_cast
  rw [h, ha, ← hb, pow_succ]
  ring

#print axioms parity_granular
end FEI
