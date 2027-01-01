module

public import PromiseTotalMinimum
public import PromiseCodeScores

@[expose] public section
noncomputable section
namespace PartialComposition.MajoritySeed
open Finset
open scoped Classical

open ProductLaw Unbounded.PromiseCode
variable {I : Type} {m : ℕ}

abbrev Column (m : ℕ) := Finset (Fin m)
abbrev Message (m : ℕ) := Cube (Fin m)

def readSign (b : Column m) (x : Message m) := decide (walsh b x = 1)

def encode (A : I → Column m) (x : Message m) (i : I) := readSign (A i) x

lemma read_value (b : Column m) (x : Message m) : sgn (readSign b x) = walsh b x := by
  have p : |walsh b x| = |(1:ℝ)| := by rw [abs_walsh,abs_one]
  rcases eq_or_eq_neg_of_abs_eq p with h|h <;> norm_num [readSign,sgn,h]

lemma walsh_product {T : Type} [dec : DecidableEq T] (S U : Finset T) (x : Cube T) :
    walsh S x * walsh U x = walsh (symmDiff S U) x := by
  have h : dec = fun a b => Classical.propDecidable (a=b) := Subsingleton.elim _ _
  subst dec
  exact walsh_mul S U x

lemma frequency (A : I → Column m) (S : Finset I) :
    ∃ T : Column m, ∀ x, walsh S (encode A x) = walsh T x := by
  induction S using Finset.induction_on with
  | empty => exact ⟨∅,fun _ => by simp [walsh]⟩
  | @insert i S hi ih =>
    obtain ⟨T,h⟩ := ih
    refine ⟨symmDiff (A i) T,fun x => ?_⟩
    rw [← walsh_product,← h]
    change (∏ j ∈ insert i S, bit j (encode A x)) = _
    rw [prod_insert hi]
    exact congrArg (fun u => u*walsh S (encode A x)) (read_value (A i) x)

def freq (A : I → Column m) (S : Finset I) := (frequency A S).choose

lemma freq_eq (A : I → Column m) (S : Finset I) (x : Message m) :
    walsh S (encode A x) = walsh (freq A S) x := (frequency A S).choose_spec x

def Separated (A : I → Column m) (b : Column m) (v : I → ℕ) (H : ℕ) :=
  ∀ S : Finset I, (∑ i ∈ S, v i) ≤ H → freq A S ≠ b

lemma both {A : I → Column m} {b : Column m} {v : I → ℕ} {H : ℕ}
    (sep : Separated A b v H) : ∀ c, ∃ x, readSign b x = c := by
  have z := walsh_orthog (freq A ∅) b
  rw [ite_eq_right (sep ∅ (by simp))] at z
  intro c
  by_contra! no
  have eq (x : Message m) : walsh (freq A ∅) x * walsh b x = sgn (!c) := by
    rw [← freq_eq,show walsh ∅ (encode A x) = 1 by simp [walsh],one_mul,← read_value]
    have h := no x
    have a : readSign b x = !c := by cases c <;> cases e : readSign b x <;> simp_all
    rw [a]
  simp_rw [eq] at z
  rw [unifAvg_const] at z
  cases c <;> norm_num [sgn] at z

variable [Fintype I]

lemma zero_pair {A : I → Column m} {b : Column m} {v w : I → ℕ} {H D c : ℕ}
    (sep : Separated A b v H) (le : ∀ i, v i ≤ c*w i) (cheap : c*D ≤ H)
    {p : Cube I → ℝ} (d : Weighted.Budget w bit D p) :
    unifAvg (fun x => p (encode A x)*walsh b x) = 0 := by
  have expansion (x : Message m) : p (encode A x)*walsh b x =
      ∑ S : Finset I, walshCoeff p S * (walsh (freq A S) x * walsh b x) := by
    rw [walsh_expansion p (encode A x),sum_mul]
    simp only [freq_eq,mul_assoc]
  simp_rw [expansion]
  rw [unifAvg_sum univ (fun S x => walshCoeff p S * (walsh (freq A S) x * walsh b x))]
  apply sum_eq_zero
  intro S _
  rw [unifAvg_mul_left,walsh_orthog]
  by_cases a : ∑ i ∈ S, w i ≤ D
  · have bound : ∑ i ∈ S, v i ≤ H := by
      apply le_trans (sum_le_sum (fun i _ => le i))
      rw [← mul_sum]
      exact (Nat.mul_le_mul_left c a).trans cheap
    rw [ite_eq_right (sep S bound),mul_zero]
  have cost : (D:ℝ) < ∑ i ∈ S, (w i:ℝ) := by exact_mod_cast lt_of_not_ge a
  rw [(Weighted.budget_iff.mp d) S cost,zero_mul]

theorem price_obstruction {A : I → Column m} {b : Column m} {v w : I → ℕ} {H c : ℕ}
    (sep : Separated A b v H) (le : ∀ i, v i ≤ c*w i) (pos : ∀ i, 0 < w i)
    (inj : Function.Injective (encode A)) :
    H < c*ParityReset.price w (outer (encode A) (readSign b)) := by
  let f := outer (encode A) (readSign b)
  have best := (ParityReset.fibres_iff pos f _).mp (ParityReset.price_eq pos f).ge
  obtain ⟨p,d,_,l⟩ := best
  by_contra! bad
  have a : (1:ℝ)/3 ≤ unifAvg (fun x => p (encode A x) * walsh b x) := by
    apply le_trans (unifAvg_const (I:=Fin m) ((1:ℝ)/3)).symm.le
    apply unifAvg_mono
    intro x
    rw [mul_comm,← read_value]
    exact l _ _ (on_word inj (readSign b) x)
  rw [zero_pair sep le bad d] at a
  norm_num at a

end PartialComposition.MajoritySeed
