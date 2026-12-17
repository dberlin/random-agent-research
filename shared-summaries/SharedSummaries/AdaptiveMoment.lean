module

public import SharedSummaries.ParityTree
public import SharedSummaries.Rademacher
public import SharedSummaries.Counting
import Mathlib.Tactic.GCongr

@[expose] public section
noncomputable section
namespace SharedSummaries.AdaptiveSummary
open Finset

variable {b t r : ℕ}

abbrev Trees (b : ℕ) := Fin b → ParityTree (2*b)

def score (L : Trees b) (x : Word (2*b)) (p : Word b) :=
  ∑ i, sign ((L i).eval x) * sign (p i)

def countMean (b : ℕ) (F : Word (2*b) → Word b → ℝ) :=
  (∑ x, ∑ p ∈ primes b, if p ∣ value x then F x (bits b p) else 0) / (2:ℝ)^(2*b)

def referenceMean (b : ℕ) (F : Word (2*b) → Word b → ℝ) :=
  (∑ x, ∑ p ∈ primes b, F x (bits b p) / (p:ℝ)) / (2:ℝ)^(2*b)

/-- Conversion of the Hamming threshold into a signed correlation. -/
theorem score_lower (L : Trees b) (x : Word (2*b)) (p : Word b) (δ : ℝ)
    (ha : agrees δ (fun i => (L i).eval x) p) : 2*δ*b ≤ score L x p := by
  have e (a d : Bit) : sign a * sign d = 2*(if a = d then (1:ℝ) else 0) - 1 := by
    rcases bit_cases a with rfl | rfl <;> rcases bit_cases d with rfl | rfl <;> norm_num [sign]
  unfold score
  simp only [e,sum_sub_distrib,← mul_sum,sum_boole,sum_const,card_univ,Fintype.card_fin,
    nsmul_eq_mul,mul_one]
  unfold agrees at ha
  linarith

theorem reference_moment (hb : 21 ≤ b) (L : Trees b) (h : ℕ) :
    referenceMean b (fun x p => score L x p ^ (2*h)) ≤ 2*(2*(h:ℝ)*b)^h := by
  have step (x : Word (2*b)) : (∑ p ∈ primes b, score L x (bits b p) ^ (2*h) / (p:ℝ)) ≤
      2*(2*(h:ℝ)*b)^h := by
    apply (majorize hb (fun p => score L x p ^ (2*h)) (fun _ => by rw [pow_mul']; positivity)).trans
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    rw [div_le_iff₀ (by positivity),mul_comm _ ((2:ℝ)^b)]
    exact rademacher_moment (fun i => sign ((L i).eval x)) (fun i => (abs_sign _).le) h
  unfold referenceMean
  rw [div_le_iff₀ (by positivity)]
  apply (sum_le_sum fun x _ => step x).trans
  simp only [sum_const,card_univ,card_word,Nat.cast_pow,Nat.cast_ofNat,nsmul_eq_mul]
  exact le_of_eq (mul_comm ..)

private def coeff {k : ℕ} (L : Trees b) (u : Fin k → Fin b) (x : Word (2*b)) :=
  ∏ i, sign ((L (u i)).eval x)

private def test {k : ℕ} (u : Fin k → Fin b) (p : ℕ) := ∏ i, sign (bits b p (u i))

/-- The moment is expanded only in the centered error, where terms may
be signed. The comparison mean uses the original nonnegative test. -/
private lemma expansion (L : Trees b) (k : ℕ) :
    countMean b (fun x p => score L x p ^ k) - referenceMean b (fun x p => score L x p ^ k) =
    ∑ u : Fin k → Fin b, discrepancy b (coeff L u) (test u) := by
  unfold countMean referenceMean discrepancy
  rw [← sub_div, ← sum_sub_distrib]
  simp only [div_eq_mul_inv, ← sum_mul]
  rw [sum_comm (s := (univ : Finset (Fin k → Fin b)))]
  congr 1
  apply sum_congr rfl
  intro x _
  simp only [mul_sum]
  rw [← sum_sub_distrib,sum_comm (s := (univ : Finset (Fin k → Fin b)))]
  apply sum_congr rfl
  intro p _
  have eq : score L x (bits b p)^k = ∑ u : Fin k → Fin b, coeff L u x * test u p := by
    unfold score
    rw [Fintype.sum_pow]
    exact sum_congr rfl fun u _ => prod_mul_distrib
  simp only [← mul_assoc,← sum_mul,← eq]
  split <;> ring

/-- High-moment bound for one fixed summary on the entire input cube. -/
theorem fixed_moment (hb : 21 ≤ b) (L : Trees b) (ht : ∀ i, (L i).depth ≤ t)
    (h : ℕ) {A : ℝ} (ha : 0 ≤ A)
    (hw : ∀ (a : Word (2*b)) (g : ℕ → ℝ), (∀ p ∈ primes b, |g p| ≤ 1) →
      |discrepancy b (chi a) g| ≤ A) :
    countMean b (fun x p => score L x p ^ (2*h)) ≤
      2*(2*(h:ℝ)*b)^h + (b:ℝ)^(2*h)*(A*2^((2*h)*t)) := by
  have bound (u : Fin (2*h) → Fin b) : discrepancy b (coeff L u) (test u) ≤ A*2^((2*h)*t) := by
    apply (le_abs_self _).trans
    apply ParityTree.tuple_discrepancy ha (test u) _ L ht u
    intro a
    apply hw a
    intro p _
    simp [test,abs_prod,abs_sign]
  have he := sum_le_sum (s := univ) fun u _ => bound u
  rw [← expansion] at he
  simp only [sum_const,card_univ,Fintype.card_fun,Fintype.card_fin,nsmul_eq_mul,Nat.cast_pow] at he
  exact (sub_le_iff_le_add'.mp he).trans (add_le_add_left (reference_moment hb L h) _)

private theorem mean_score (M : AdaptiveSummary b r t) {δ A : ℝ} (hδ : 0 < δ) (hb : 21 ≤ b)
    (ha : 0 ≤ A) (hw : ∀ (a : Word (2*b)) (g : ℕ → ℝ), (∀ p ∈ primes b, |g p| ≤ 1) →
      |discrepancy b (chi a) g| ≤ A) (h : ℕ) :
    success b (fun x p => agrees δ (M.predict x) p) ≤
      72*(b:ℝ)^2*((2:ℝ)^r * ((2*(2*(h:ℝ)*b)^h + (b:ℝ)^(2*h)*(A*2^((2*h)*t))) /
        (2*δ*b)^(2*h))) := by
  let F := fun x p => ∑ u, score (M.tree u) x p ^ (2*h)
  have nn (u x p) : 0 ≤ score (M.tree u) x p ^ (2*h) := by rw [pow_mul']; positivity
  have bn : 0 < (b:ℝ) := by exact_mod_cast (by omega : 0 < b)
  have num (x p) : 0 ≤ F x p := sum_nonneg fun u _ => nn u x p
  have hpos : 0 < (2*δ*b)^(2*h) := by positivity
  have dom (x p) (hx : agrees δ (M.predict x) p) : 1 ≤ F x p / (2*δ*b)^(2*h) := by
    rw [one_le_div hpos]
    exact (pow_le_pow_left₀ (by positivity) (score_lower (M.tree (M.summary x)) x p δ hx) _).trans
      (single_le_sum (f := fun u => score (M.tree u) x p ^ (2*h))
        (fun u _ => nn u x p) (mem_univ _))
  apply (success_le hb _ (fun x p => F x p / (2*δ*b)^(2*h))
    (fun x p => div_nonneg (num x p) hpos.le) dom).trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have eq : countMean b (fun x p => F x p / (2*δ*b)^(2*h)) =
      (∑ u, countMean b (fun x p => score (M.tree u) x p ^ (2*h))) / (2*δ*b)^(2*h) := by
    unfold countMean F
    have factor (p : Prop) [Decidable p] (f d : ℝ) :
        (if p then f*d else 0) = (if p then f else 0)*d := by split <;> simp
    simp only [div_eq_mul_inv,factor,← sum_mul]
    rw [mul_right_comm _ (((2*δ*b)^(2*h))⁻¹),sum_comm (s := (univ : Finset (Word r)))]
    congr 2
    apply sum_congr rfl
    intro x _
    rw [sum_comm (s := (univ : Finset (Word r)))]
    apply sum_congr rfl
    intro p _
    by_cases hp : p ∣ value x <;> simp [hp]
  rw [show (∑ x, ∑ p ∈ primes b, if p ∣ value x then F x (bits b p) / (2*δ*b)^(2*h) else 0) /
      (2:ℝ)^(2*b) = _ from eq, ← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ hpos.le
  apply (sum_le_sum (s := univ) (fun u _ => fixed_moment hb (M.tree u) (M.bounded u) h ha hw)).trans
  simp only [sum_const,card_univ,card_word,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat,le_refl]

/-- Equation (5), with the explicit factor for the promise distribution
and the single union over the common summary. -/
theorem finite_bound (M : AdaptiveSummary b r t) {δ A : ℝ} (hδ : 0 < δ) (hb : 21 ≤ b)
    (ha : 0 ≤ A) (hw : ∀ (a : Word (2*b)) (g : ℕ → ℝ), (∀ p ∈ primes b, |g p| ≤ 1) →
      |discrepancy b (chi a) g| ≤ A) (h : ℕ) :
    success b (fun x p => agrees δ (M.predict x) p) ≤
      72*(b:ℝ)^2*((2:ℝ)^r * (2*((h:ℝ)/(2*δ^2*b))^h + A*((2:ℝ)^t/(2*δ))^(2*h))) := by
  have bn : 0 < (b:ℝ) := by exact_mod_cast (by omega : 0 < b)
  apply (mean_score M hδ hb ha hw h).trans_eq
  congr 2
  rw [add_div,mul_div_assoc,show 2*h*t = t*(2*h) by ring,pow_mul (2:ℝ) t]
  congr 1
  · rw [pow_mul (2*δ*b) 2 h,← div_pow]
    congr 2; field_simp
  · rw [div_pow,mul_pow (2*δ) (b:ℝ)]; field_simp

#print axioms fixed_moment
#print axioms finite_bound
end SharedSummaries.AdaptiveSummary
