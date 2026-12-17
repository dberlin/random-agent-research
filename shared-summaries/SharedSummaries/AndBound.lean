module
public import SharedSummaries.AndWeighted
public import SharedSummaries.Counting
import Mathlib.Tactic.GCongr

@[expose] public section
noncomputable section
namespace SharedSummaries
open Finset
open scoped Classical
variable {b k m s : ℕ}

namespace AND

/-- Separate the nonnegative comparison term before bounding the signed
Walsh expansion; the arithmetic estimate is only applied to characters. -/
theorem comparison (hb : 21 ≤ b) (Y : Word (2*b) → Word m) (Q : Word b →ₗ[Bit] Word m)
    (hq : Function.Surjective Q) (E : Finset (Word m)) (B : ℝ) (hB : 0 ≤ B)
    (hd : ∀ a, |discrepancy b (fun x => chi a (Y x)) (fun p => chi a (Q (bits b p)))| ≤ B) :
    (∑ x : Word (2*b), ∑ p ∈ primes b, if p ∣ value x then ind E (Y x + Q (bits b p)) else 0) /
      (2:ℝ)^(2*b) ≤ 2*(E.card / (2:ℝ)^m) + Real.sqrt E.card * B := by
  let L := fun x p => ind E (Y x + Q p)
  let W := fun a => discrepancy b (fun x => chi a (Y x)) (fun p => chi a (Q (bits b p)))
  have hw : (∑ a, hat (ind E) a * W a) ≤ Real.sqrt E.card * B := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (ind_norm E) hB)
    rw [sum_mul]; refine sum_le_sum fun a _ => ?_
    refine (le_abs_self _).trans ?_; rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hd a) (abs_nonneg _)
  have hdiff : (∑ a, hat (ind E) a * W a) =
      (∑ x, ∑ p ∈ primes b, ((if p ∣ value x then L x (bits b p) else 0) -
        L x (bits b p)/(p:ℝ))) / (2:ℝ)^(2*b) := by
    unfold W discrepancy
    simp only [← mul_div_assoc, ← sum_div, mul_sum]
    rw [sum_comm]; congr 1
    refine sum_congr rfl fun x _ => ?_
    rw [sum_comm]; refine sum_congr rfl fun p _ => ?_
    calc
      _ = (∑ a, hat (ind E) a * chi a (Y x + Q (bits b p))) *
          ((if p ∣ value x then 1 else 0) - 1/(p:ℝ)) := by
            rw [sum_mul]; apply sum_congr rfl; intro a _; rw [chi_add]; ring
      _ = _ := by rw [inversion]; unfold L; split <;> ring
  have hm (x) : (∑ p ∈ primes b, L x (bits b p)/(p:ℝ)) ≤ 2*(E.card/(2:ℝ)^m) := by
    have h := majorize hb (L x) (fun p => by unfold L ind; split <;> norm_num)
    unfold L at h; rw [projection_mean Q hq] at h; exact h
  have hav : (∑ x, ∑ p ∈ primes b, L x (bits b p)/(p:ℝ))/(2:ℝ)^(2*b) ≤ 2*(E.card/(2:ℝ)^m) := by
    rw [div_le_iff₀ (by positivity)]
    refine (sum_le_sum (s := univ) fun x _ => hm x).trans_eq ?_
    rw [sum_const,card_univ,card_word,nsmul_eq_mul]; push_cast; ring
  simp only [hdiff,sum_sub_distrib,sub_div] at hw
  unfold L at hw hav; exact by linarith only [hw,hav]

theorem sigma_rate (s : ℕ) : (1+σ^2)^s = (2:ℝ)^(τ*(s:ℝ)) := by
  rw [Real.rpow_mul (by norm_num), Real.rpow_natCast]
  unfold τ; rw [Real.rpow_logb (by norm_num) (by norm_num) (by positivity)]
end AND

/-- Equation (6), with the floor-free exponent `b-(k-s)` and arbitrary
fixed XOR errors. `WalshBound` is precisely the analytic character lemma. -/
theorem and_success (hw : WalshBound) :
    ∃ C : ℝ, 0 < C ∧ ∀ b : ℕ, 21 ≤ b → ∀ {k s : ℕ}, s ≤ k → ∀ (c : AndCircuit b k) (E : Finset (Word b)),
      success b (fun x p => c.eval x + p ∈ E) ≤ 72*(b:ℝ)^2 *
        (2 * (E.card / (2:ℝ)^(b-(k-s))) + Real.sqrt E.card *
          (C*b*(2:ℝ)^(τ*(s:ℝ)-β*(b:ℝ)))) := by
  obtain ⟨C,hC,hbound⟩ := hw
  refine ⟨C,hC,?_⟩
  intro b hb k s hs c E
  obtain ⟨m,Q,hm,hQ,he⟩ := c.eliminate hs
  let Y := fun x => Q (c.eval x)
  let L := fun x p => AND.ind (E.image Q) (Y x + Q p)
  let B := C*b*(2:ℝ)^(τ*(s:ℝ)-β*(b:ℝ))
  have hB : 0 ≤ B := by unfold B; positivity
  have hd (a : Word m) : |discrepancy b (fun x => chi a (Y x)) (fun p => chi a (Q (bits b p)))| ≤ B := by
    have norm := AND.weighted_norm (c.forms hs) (fun x => chi a (Y x)) (fun x => AND.chi_sq _ _)
      (fun d h => ⟨chi a (Q (c.direct d)),fun x => by unfold Y; rw [he x d h, AND.chi_add]⟩)
    refine (AND.apply_walsh _ _ (C*b*((2:ℝ)^(-β*(b:ℝ)))) (by positivity)
      (fun z => hbound b hb z _ (fun p _ => (abs_sign _).le)) norm).trans_eq ?_
    unfold B; rw [AND.sigma_rate, mul_assoc, ← Real.rpow_add (by norm_num)]
    congr 2; ring
  have hL (x p) : 0 ≤ L x p := by unfold L AND.ind; split <;> norm_num
  have hsuccess (x p) (h : c.eval x + p ∈ E) : 1 ≤ L x p := by
    have hi := mem_image_of_mem Q h
    rw [map_add] at hi
    unfold L AND.ind Y; rw [ite_eq_left hi]
  refine (success_le hb _ L hL hsuccess).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  refine (AND.comparison hb Y Q hQ (E.image Q) B hB hd).trans ?_
  have hc : ((E.image Q).card:ℝ) ≤ E.card := by exact_mod_cast card_image_le
  refine add_le_add (mul_le_mul_of_nonneg_left ?_ (by norm_num))
    (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hc) hB)
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  exact mul_le_mul hc (pow_le_pow_right₀ (by norm_num) hm) (by positivity) (by positivity)

#print axioms AND.comparison
#print axioms and_success
end SharedSummaries
