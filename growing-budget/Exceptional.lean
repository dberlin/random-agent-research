module

public import FourCycle
public import Mathlib.Data.Fintype.Powerset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Positivity

@[expose] public section
noncomputable section
namespace GrowingBudget
open Real Finset

/-- Unnormalized minimum size of each extracted side. -/
def side (a : ℕ) := exp (255 / 256 * a * log 2)

def ProductAt {m N : ℕ} (P : Program m N) (T : ℕ) (A B : Finset (Fin m)) (z : Input m) :=
  ∃ (U : Finset (Bits A)) (V : Finset (Bits B)),
    side A.card ≤ U.card ∧ side B.card ≤ V.card ∧
    ∀ u ∈ U, ∀ v ∈ V, P.Accept T (box A B z u v)

structure Scale where
  H : ℕ
  p : ℝ
  pos : 0 < p
  le_one : p ≤ 1

namespace Scale
variable (s : Scale)

/-- `x = ln(2^(4H)/p)` and `rate = 2^(-4H)p`. -/
def x := 4 * (s.H:ℝ) * log 2 - log s.p
def rate := exp (-s.x)
def h := ⌈512 * (1+s.x) / log 2⌉₊

theorem x_nonneg : 0 ≤ s.x :=
  sub_nonneg.mpr ((log_nonpos s.pos.le s.le_one).trans (by positivity))

theorem h_lower : 512 * (1+s.x) ≤ (s.h:ℝ) * log 2 :=
  (div_le_iff₀ (by positivity : 0 < log 2)).mp (Nat.le_ceil _)

variable {m N T : ℕ}

/-- Both size constraints are retained; in particular the two endpoint
bounds alone are not used to estimate the number of row copies. -/
structure Admissible (A B : Finset (Fin m)) : Prop where
  disjoint : Disjoint A B
  lower : exp (-(3 * (s.H:ℝ) * log 2)) * s.p * m ≤ A.card
  order : A.card ≤ B.card
  upper : (B.card:ℝ) ≤ 2 * s.p * m
  ratio : B.card ≤ 2^17 * s.H * A.card

theorem Admissible.rate_le {s : Scale} {A B : Finset (Fin m)} (ha : s.Admissible A B) :
    s.rate * m ≤ B.card := by
  have hh := mul_nonneg (Nat.cast_nonneg (α := ℝ) s.H) (show 0 ≤ log 2 by positivity)
  unfold rate x
  rw [neg_sub, exp_sub, exp_log s.pos, div_eq_mul_inv, ← exp_neg, mul_comm s.p]
  refine le_trans ?_ (ha.lower.trans (by exact_mod_cast ha.order))
  have hp := s.pos
  gcongr
  linarith

/-- The fixed-position four-cycle estimate needed from the Fourier argument.
The exponent `1/12` reserves `1/24` of the `hb/8` gain for the overhead.
It is independent of the program, acceptance set, and witness choices. -/
def MomentEstimate (m : ℕ) : Prop :=
  ∀ A B : Finset (Fin m), s.Admissible A B →
    ∃ (Q : Finset ℕ) (t : ℕ), (∀ q ∈ Q, q.Prime ∧ q ≤ 2^((m+1)/6)) ∧
      t*A.card ≤ 2*B.card ∧
      ∑ z : Input m, (trace4 (lifted A B z Q t))^s.h ≤
        (2:ℝ)^m * exp ((2*((t:ℝ)*A.card+B.card) - B.card/12) * s.h * log 2)

variable (P : Program m N)

def bad (T : ℕ) (A B : Finset (Fin m)) : Finset (Input m) := by
  classical
  exact univ.filter (ProductAt P T A B)

theorem fixed_bound (hs : P.Sound T) (hm : s.MomentEstimate m)
    (A B : Finset (Fin m)) (ha : s.Admissible A B) :
    ((bad P T A B).card : ℝ) ≤ (2:ℝ)^m * exp (-(B.card * (s.h:ℝ) * log 2 / 20)) := by
  classical
  obtain ⟨Q,t,hq,ht,htop⟩ := hm A B ha
  let M := fun z => trace4 (lifted A B z Q t)
  let l : ℝ := 2*(255/256)*((t:ℝ)*A.card+B.card)*s.h*log 2
  have low (z) (hz : z ∈ bad P T A B) : exp l ≤ (M z)^s.h := by
    obtain ⟨U,V,hu,hv,acc⟩ := (mem_filter.mp hz).2
    have hp := lifted_lower_bound hs U V acc Q hq t
    have hu0 : 0 ≤ side A.card := (exp_pos _).le
    have hv0 : 0 ≤ side B.card := (exp_pos _).le
    have hlow : (side A.card ^ t * side B.card)^2 ≤ M z := by
      apply le_trans _ hp
      gcongr
    have he : exp l = ((side A.card ^ t * side B.card)^2)^s.h := by
      unfold side
      rw [← exp_nat_mul, ← exp_add, ← exp_nat_mul, ← exp_nat_mul]
      congr 1
      unfold l; push_cast; ring
    rw [he]
    exact pow_le_pow_left₀ (sq_nonneg _) hlow _
  have lower : ((bad P T A B).card:ℝ) * exp l ≤ ∑ z, (M z)^s.h := by
    calc
      _ = ∑ _z ∈ bad P T A B, exp l := by simp
      _ ≤ ∑ z ∈ bad P T A B, (M z)^s.h := sum_le_sum low
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ =>
        pow_nonneg (trace4_nonneg _) _
  apply le_of_mul_le_mul_right _ (exp_pos l)
  refine (lower.trans htop).trans ?_
  rw [mul_assoc ((2:ℝ)^m), ← exp_add]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply exp_le_exp.mpr
  have ht' : (t:ℝ)*A.card ≤ 2*B.card := by exact_mod_cast ht
  have hh := mul_nonneg (Nat.cast_nonneg (α := ℝ) s.h) (show 0 ≤ log 2 by positivity)
  unfold l
  nlinarith only [mul_le_mul_of_nonneg_right ht' hh,
    mul_nonneg (Nat.cast_nonneg (α := ℝ) B.card) hh]

def pairs (m : ℕ) : Finset (Finset (Fin m) × Finset (Fin m)) := by
  classical
  exact univ.filter fun p => s.Admissible p.1 p.2

def exceptional (T : ℕ) := (s.pairs m).biUnion fun p => bad P T p.1 p.2

/-- A weighted union bound avoids a binomial coefficient estimate and any
loss for the number of possible size pairs. -/
lemma powerset_weight (q : ℝ) (m : ℕ) :
    ∑ p : Finset (Fin m) × Finset (Fin m), q^(p.1.card+p.2.card) =
      ((1+q)^m)^2 := by
  have h : ∑ A : Finset (Fin m), q^A.card = (1+q)^m := by
    simpa using (prod_one_add (f := fun _ : Fin m => q) univ).symm
  rw [Fintype.sum_prod_type, sq, ← h, sum_mul]
  apply sum_congr rfl
  intro A _
  rw [mul_sum]
  exact sum_congr rfl fun B _ => pow_add _ _ _

lemma weight_bound {A B : Finset (Fin m)} (ha : s.Admissible A B) :
    exp (-(B.card * (s.h:ℝ) * log 2 / 20)) ≤
      exp (-(2*s.rate*m*log 2)) * exp (-(s.x + 4)) ^ (A.card+B.card) := by
  rw [← exp_nat_mul, ← exp_add, exp_le_exp]
  push_cast
  have horder : (A.card:ℝ) ≤ B.card := by exact_mod_cast ha.order
  have hba : 0 ≤ (B.card:ℝ) := by positivity
  have xa := mul_le_mul_of_nonneg_right horder s.x_nonneg
  have hh := mul_le_mul_of_nonneg_left s.h_lower hba
  have hb := mul_le_mul_of_nonneg_left log_two_le (show 0 ≤ s.rate*m by unfold rate; positivity)
  nlinarith only [hh, hb, ha.rate_le, horder, xa, hba, mul_nonneg hba s.x_nonneg]

theorem exceptional_bound (hs : P.Sound T) (hm : s.MomentEstimate m) :
    ((s.exceptional P T).card:ℝ) ≤ (2:ℝ)^m * exp (-(s.rate*m*log 2)) := by
  classical
  let q := exp (-(s.x+4))
  let w := fun p : Finset (Fin m) × Finset (Fin m) => q^(p.1.card+p.2.card)
  let C := (2:ℝ)^m * exp (-(2*s.rate*m*log 2))
  have hq : 0 < q := exp_pos _
  have hc : 0 < C := by unfold C; positivity
  have sub : ((s.exceptional P T).card:ℝ) ≤
      ∑ p ∈ s.pairs m, ((bad P T p.1 p.2).card:ℝ) := by
    unfold exceptional
    exact_mod_cast (card_biUnion_le (s := s.pairs m) (t := fun p => bad P T p.1 p.2))
  have up : 2*q ≤ s.rate * log 2 := by
    have he : 4 ≤ exp (4:ℝ) := by linarith [add_one_le_exp (4:ℝ)]
    have hrate : 0 < s.rate := exp_pos _
    have hq' : q = s.rate / exp 4 := by unfold q rate; rw [neg_add, ← sub_eq_add_neg, exp_sub]
    rw [hq', ← mul_div_assoc, div_le_iff₀ (exp_pos _)]
    nlinarith only [mul_le_mul_of_nonneg_left half_le_log_two hrate.le,
      mul_le_mul_of_nonneg_left he (show 0 ≤ s.rate * log 2 by positivity)]
  calc
    _ ≤ ∑ p ∈ s.pairs m, C * w p := by
      apply sub.trans
      apply sum_le_sum
      intro p hp
      have ha := (mem_filter.mp hp).2
      apply (s.fixed_bound P hs hm p.1 p.2 ha).trans
      unfold C w
      rw [mul_assoc ((2:ℝ)^m)]
      exact mul_le_mul_of_nonneg_left (s.weight_bound ha) (by positivity)
    _ ≤ ∑ p, C * w p := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ =>
      mul_nonneg hc.le (pow_nonneg hq.le _)
    _ = C * ((1+q)^m)^2 := by rw [← mul_sum, ← powerset_weight]
    _ ≤ C * ((exp q)^m)^2 := by
      have h : 1 + q ≤ exp q := by linarith [add_one_le_exp q]
      gcongr
    _ ≤ _ := by
      unfold C
      rw [← exp_nat_mul, ← exp_nat_mul, mul_assoc, ← exp_add]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      rw [exp_le_exp]
      push_cast
      nlinarith only [mul_le_mul_of_nonneg_left up (Nat.cast_nonneg (α := ℝ) m)]

theorem not_product (A B : Finset (Fin m)) (ha : s.Admissible A B)
    {z : Input m} (hz : z ∉ s.exceptional P T) : ¬ ProductAt P T A B z := by
  classical
  intro h
  apply hz
  exact mem_biUnion.mpr ⟨(A,B),mem_filter.mpr ⟨mem_univ _,ha⟩,mem_filter.mpr ⟨mem_univ _,h⟩⟩

#print axioms fixed_bound
#print axioms exceptional_bound
end Scale
end GrowingBudget
