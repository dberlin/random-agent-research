module
public import CubeDegree
public import Mathlib.Tactic

@[expose] public section
namespace PartialComposition.Weighted
open Finset
open scoped Classical
noncomputable section

inductive Budget {I Ω : Type} (w : I → ℕ) (x : I → Ω → ℝ) : ℕ → (Ω → ℝ) → Prop where
  | const (a : ℝ) : Budget w x 0 (fun _ => a)
  | var (i : I) : Budget w x (w i) (x i)
  | add {d p q} : Budget w x d p → Budget w x d q → Budget w x d (fun z => p z + q z)
  | mul {a b p q} : Budget w x a p → Budget w x b q → Budget w x (a+b) (fun z => p z * q z)
  | mono {a b p} : Budget w x a p → a ≤ b → Budget w x b p

namespace Budget
variable {I Ω J : Type} {w : I → ℕ} {x : I → Ω → ℝ} {d : ℕ} {p q : Ω → ℝ}

theorem constant (a : ℝ) : Budget w x d (fun _ => a) := (Budget.const a).mono (Nat.zero_le _)

theorem smul (c : ℝ) (h : Budget w x d p) : Budget w x d (fun z => c * p z) := by
  simpa only [zero_add] using (Budget.const c).mul h

theorem neg (h : Budget w x d p) : Budget w x d (fun z => -p z) := by simpa using h.smul (-1)

theorem sub (h : Budget w x d p) (g : Budget w x d q) : Budget w x d (fun z => p z - q z) := by
  simpa only [sub_eq_add_neg] using h.add g.neg

theorem sum (s : Finset J) (f : J → Ω → ℝ) (h : ∀ j ∈ s, Budget w x d (f j)) :
    Budget w x d (fun z => ∑ j ∈ s, f j z) := by
  induction s using Finset.induction_on with
  | empty => simp only [sum_empty]; exact constant _
  | insert j s g ih =>
    simp only [sum_insert g]
    exact (h _ (mem_insert_self ..)).add (ih fun i hi => h _ (mem_insert_of_mem hi))
end Budget

def signedRoots {I Ω : Type} (t : I → Ω → ℝ) (ib : I × Bool) (p : Ω × Cube I) : ℝ :=
  if ib.2 then sgn (p.2 ib.1) * Real.sqrt (1 - (t ib.1 p.1)^2) else t ib.1 p.1

variable {I Ω J : Type} [Fintype I] {x : J → Ω → ℝ} {w : I → ℕ} {t : I → Ω → ℝ}

private def roots (t : I → Ω → ℝ) (S : Finset I) (z : Ω) (s : Cube I) :=
  ∏ i ∈ S, signedRoots t (i,true) (z,s)

private theorem cancel_roots {S : Finset I} (h : S.Nonempty) (z : Ω) :
    ∑ s : Cube I, roots t S z s = 0 := by
  obtain ⟨i,hi⟩ := h
  let flip : Cube I → Cube I := fun s j => if j = i then !(s j) else s j
  have inv : Function.Involutive flip := by
    intro s; funext j; by_cases e : j = i <;> simp [flip,e]
  have odd (s : Cube I) : roots t S z (flip s) = -roots t S z s := by
    have rest : roots t (S.erase i) z (flip s) = roots t (S.erase i) z s := by
      apply prod_congr rfl
      intro j hj; simp [signedRoots,flip,(mem_erase.mp hj).1]
    have split (r : Cube I) : roots t S z r = signedRoots t (i,true) (z,r) * roots t (S.erase i) z r :=
      (mul_prod_erase _ _ hi).symm
    rw [split, split s, rest]
    cases e : s i <;> simp [signedRoots,flip,e,sgn]
  have eq := Equiv.sum_comp inv.toPerm (roots t S z)
  change (∑ s, roots t S z (flip s)) = _ at eq
  simp only [odd, sum_neg_distrib] at eq
  linarith

/-- Test against all squarefree radical products. Multiplying by a radical either
inserts it into the test or removes it at the price of one quadratic factor. -/
private def Moments (x : J → Ω → ℝ) (w : I → ℕ) (t : I → Ω → ℝ) (k : ℕ)
    (f : Ω × Cube I → ℝ) := ∀ S : Finset I,
  Deg x (k + ∑ i ∈ S, w i) (fun z => ∑ s : Cube I, f (z,s) * roots t S z s)

private theorem moments_mul (deg : ∀ i, Deg x (w i) (t i)) (unit : ∀ i z, |t i z| ≤ 1)
    {d : ℕ} {q : Ω × Cube I → ℝ}
    (h : Budget (fun ib : I × Bool => w ib.1) (signedRoots t) d q)
    {k : ℕ} {f : Ω × Cube I → ℝ} (hf : Moments x w t k f) :
    Moments x w t (d+k) (fun p => q p * f p) := by
  induction h generalizing k f with
  | const a =>
    intro S; simp only [zero_add, mul_assoc, ← Finset.mul_sum]; exact (hf S).smul a
  | add _ _ ih jh =>
    intro S; simp only [add_mul, sum_add_distrib]; exact (ih hf S).add (jh hf S)
  | mul _ _ ih jh =>
    simp only [Nat.add_assoc, mul_assoc]; exact ih (jh hf)
  | mono _ e ih => intro S; exact (ih hf S).mono (by omega)
  | var ib =>
    obtain ⟨i,b⟩ := ib
    intro S
    cases b with
    | false =>
      simp only [signedRoots, Bool.false_eq_true, ↓reduceIte, mul_assoc, ← Finset.mul_sum, Nat.add_assoc]
      exact (deg i).mul (hf S)
    | true =>
      by_cases hi : i ∈ S
      · have sqr (z : Ω) (s : Cube I) : signedRoots t (i,true) (z,s) ^ 2 = 1 - t i z ^ 2 := by
          have u := abs_le.mp (unit i z)
          simp only [signedRoots, ↓reduceIte, mul_pow, sgn_sq, one_mul]
          exact Real.sq_sqrt (by nlinarith [u.1,u.2])
        have e (z : Ω) (s : Cube I) : signedRoots t (i,true) (z,s) * f (z,s) * roots t S z s =
            (1 - t i z ^ 2) * (f (z,s) * roots t (S.erase i) z s) := by
          have split : roots t S z s = signedRoots t (i,true) (z,s) * roots t (S.erase i) z s :=
            (mul_prod_erase _ _ hi).symm
          rw [split, ← sqr z s]; ring
        simp only [e, ← Finset.mul_sum]
        apply ((Deg.constant 1).sub ((deg i).pow 2) |>.mul (hf (S.erase i))).mono
        have := Finset.add_sum_erase S w hi
        omega
      · have e (z : Ω) (s : Cube I) : signedRoots t (i,true) (z,s) * f (z,s) * roots t S z s =
            f (z,s) * roots t (insert i S) z s := by
          unfold roots; rw [prod_insert hi]; ring
        simp only [e]
        apply (hf (insert i S)).mono
        rw [sum_insert hi]; omega

theorem average_roots (deg : ∀ i, Deg x (w i) (t i)) (unit : ∀ i z, |t i z| ≤ 1)
    {d : ℕ} {q : Ω × Cube I → ℝ}
    (h : Budget (fun ib : I × Bool => w ib.1) (signedRoots t) d q) :
    Deg x d (fun z => (Fintype.card (Cube I) : ℝ)⁻¹ * ∑ s : Cube I, q (z,s)) := by
  have base : Moments x w t 0 (fun _ => 1) := by
    intro S; simp only [one_mul]
    rcases S.eq_empty_or_nonempty with rfl | hS
    · simp only [roots, prod_empty]; exact Deg.constant _
    · simp only [cancel_roots hS]; exact Deg.constant _
  apply Deg.smul
  simpa only [roots, prod_empty, mul_one, sum_empty, Nat.add_zero] using moments_mul deg unit h base ∅

#check average_roots
#print axioms average_roots
end
end PartialComposition.Weighted
