module

public import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic.Linarith

@[expose] public section

namespace GeodesicConsensus
open Finset

variable {I : Type} [DecidableEq I] {s t : Finset I} {p q : ℝ}

def mass (s : Finset I) (p : ℝ) (R : Finset I) := p^R.card * (1-p)^(s.card-R.card)

def toss (s : Finset I) (p : ℝ) (f : Finset I → ℝ) := ∑ R ∈ s.powerset, mass s p R * f R

omit [DecidableEq I] in
lemma mass_nonneg (hp : p ∈ Set.Icc (0:ℝ) 1) (s R : Finset I) : 0 ≤ mass s p R :=
  mul_nonneg (pow_nonneg hp.1 _) (pow_nonneg (sub_nonneg.mpr hp.2) _)

omit [DecidableEq I] in
lemma toss_mono (hp : p ∈ Set.Icc (0:ℝ) 1) {f g : Finset I → ℝ}
    (h : ∀ R ⊆ s, f R ≤ g R) : toss s p f ≤ toss s p g :=
  sum_le_sum fun R hR => mul_le_mul_of_nonneg_left (h R (mem_powerset.mp hR)) (mass_nonneg hp _ _)

omit [DecidableEq I] in
lemma toss_congr {f g : Finset I → ℝ} (h : ∀ R ⊆ s, f R = g R) : toss s p f = toss s p g :=
  sum_congr rfl fun R hR => congrArg _ (h R (mem_powerset.mp hR))

omit [DecidableEq I] in
lemma toss_add (s : Finset I) (p : ℝ) (f g : Finset I → ℝ) :
    toss s p (fun R => f R + g R) = toss s p f + toss s p g := by
  simp [toss,mul_add,sum_add_distrib]

omit [DecidableEq I] in
lemma toss_sub (s : Finset I) (p : ℝ) (f g : Finset I → ℝ) :
    toss s p (fun R => f R - g R) = toss s p f - toss s p g := by
  simp [toss,mul_sub,sum_sub_distrib]

omit [DecidableEq I] in
lemma toss_mul (s : Finset I) (p a : ℝ) (f : Finset I → ℝ) :
    toss s p (fun R => a * f R) = a * toss s p f := by
  simp only [toss,mul_sum]; exact sum_congr rfl fun _ _ => mul_left_comm ..

omit [DecidableEq I] in
@[simp] lemma toss_empty (p : ℝ) (f : Finset I → ℝ) : toss ∅ p f = f ∅ := by simp [toss,mass]

lemma toss_insert {i : I} (hi : i ∉ s) (p : ℝ) (f : Finset I → ℝ) :
    toss (insert i s) p f = (1-p)*toss s p f + p*toss s p (fun R => f (insert i R)) := by
  unfold toss
  rw [sum_powerset_insert hi,mul_sum,mul_sum]
  congr 1
  · refine sum_congr rfl fun R hR => ?_
    have h := card_le_card (mem_powerset.mp hR)
    rw [mass,mass,card_insert_of_notMem hi,show s.card+1-R.card = s.card-R.card+1 by omega,pow_succ]
    ring
  · refine sum_congr rfl fun R hR => ?_
    have hn := notMem_mono (mem_powerset.mp hR) hi
    rw [mass,mass,card_insert_of_notMem hi,card_insert_of_notMem hn,Nat.succ_sub_succ_eq_sub,pow_succ]
    ring

omit [DecidableEq I] in
@[simp] lemma toss_const (s : Finset I) (p a : ℝ) : toss s p (fun _ => a) = a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [toss_insert hi,ih]; ring

omit [DecidableEq I] in
@[simp] lemma toss_zero (s : Finset I) (f : Finset I → ℝ) : toss s 0 f = f ∅ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [toss_insert hi,ih]; ring

lemma toss_restrict (s t : Finset I) (p : ℝ) (f : Finset I → ℝ) :
    toss s p (fun R => f (R \ t)) = toss (s \ t) p f := by
  induction s using Finset.induction_on generalizing f with
  | empty => simp
  | insert i s hi ih =>
    rw [toss_insert hi,ih]
    by_cases h : i ∈ t
    · have e (R : Finset I) : insert i R \ t = R \ t := by ext; simp; grind
      simp_rw [e,ih]; ring
    · have e (R : Finset I) : insert i R \ t = insert i (R \ t) := by ext; simp; grind
      simp_rw [e]
      rw [ih (fun R => f (insert i R)),toss_insert (show i ∉ s \ t by simp [hi])]

/-- Independent masks have a Bernoulli union, including on an empty ground set. -/
lemma toss_union (s : Finset I) (p q : ℝ) (f : Finset I → ℝ) :
    toss s p (fun R => toss s q (fun T => f (R ∪ T))) = toss s (p+(1-p)*q) f := by
  induction s using Finset.induction_on generalizing f with
  | empty => simp
  | insert i s hi ih =>
    rw [toss_insert hi,toss_insert hi (p+(1-p)*q)]
    have a (R T : Finset I) : R ∪ insert i T = insert i (R ∪ T) := by ext; simp
    have b (R T : Finset I) : insert i R ∪ T = insert i (R ∪ T) := by ext; simp
    simp_rw [toss_insert hi q,a,b,insert_idem,toss_add,toss_mul]
    rw [ih,ih (fun T => f (insert i T))]; ring

/-- A second mask sampled only on unused coordinates gives the same union. -/
lemma toss_fresh (s : Finset I) (p q : ℝ) (f : Finset I → ℝ) :
    toss s p (fun R => toss (s \ R) q (fun T => f (R ∪ T))) = toss s (p+(1-p)*q) f := by
  rw [← toss_union]
  refine toss_congr fun R _ => ?_
  rw [← toss_restrict]
  exact toss_congr fun T _ => congrArg f (by ext; simp)

/-- Marginal of a later labelled chunk after an earlier one is erased. -/
lemma toss_later (s : Finset I) (p q : ℝ) (f : Finset I → ℝ) :
    toss s p (fun R => toss (s \ R) q f) = toss s ((1-p)*q) f := by
  induction s using Finset.induction_on generalizing f with
  | empty => simp
  | insert i s hi ih =>
    have e (R : Finset I) : insert i s \ insert i R = s \ R := by ext; simp; grind
    have a (R : Finset I) (h : R ⊆ s) : insert i s \ R = insert i (s \ R) := by ext; simp; grind
    rw [toss_insert hi,toss_insert hi ((1-p)*q)]
    simp_rw [e,ih]
    have eq : toss s p (fun R => toss (insert i s \ R) q f) =
        toss s p (fun R => (1-q)*toss (s \ R) q f + q*toss (s \ R) q (fun T => f (insert i T))) :=
      toss_congr fun R h => by rw [a R h,toss_insert (show i ∉ s \ R by simp [hi])]
    rw [eq,toss_add,toss_mul,toss_mul,ih,ih]; ring

end GeodesicConsensus
