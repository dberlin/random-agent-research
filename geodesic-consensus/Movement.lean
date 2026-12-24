module

public import Segments

@[expose] public section

namespace GeodesicConsensus
open Finset
open scoped Classical
noncomputable section
variable {I : Type} [DecidableEq I] {p c : ℝ} {K : ℕ} {C : Set (Word I)}
  {M : Moves I} {L : Finset (Word I)} {U : Finset I}

/-- The move count on a fixed chunk, before division by the live population. -/
def moved (M : Moves I) (L : Finset (Word I)) (R : Finset I) := ∑ x ∈ L, bit (M R x ≠ x)

omit [DecidableEq I] in
lemma moved_le (M : Moves I) (L : Finset (Word I)) (R : Finset I) : moved M L R ≤ L.card := by
  calc
    _ ≤ ∑ _x ∈ L, (1:ℝ) := sum_le_sum fun _ _ => by unfold bit; split <;> simp
    _ = _ := by simp

omit [DecidableEq I] in
lemma sum_toss {α : Type} (s : Finset I) (p : ℝ) (l : Finset α) (f : α → Finset I → ℝ) :
    ∑ x ∈ l, toss s p (f x) = toss s p (fun R => ∑ x ∈ l, f x R) := by
  simp only [toss,mul_sum]; exact sum_comm

/-- Conditional on each individual chunk the swap permutes the live set.
In particular the later contributions may be averaged on the original set. -/
lemma stationary (perm : ∀ R ⊆ U, Set.BijOn (M R) ↑L ↑L) (b : ℕ) {s : Finset I}
    (hs : s ⊆ U) (hp : 0 ≤ p) (size : (b:ℝ)*p < 1) :
    ∑ x ∈ L, future M b s p x = b * toss s p (moved M L) := by
  induction b generalizing s p with
  | zero => simp [future]
  | succ b ih =>
    push_cast at size ⊢
    have lt : p < 1 := by nlinarith [show 0 ≤ (b:ℝ)*p by positivity]
    have pos : 0 < 1-p := by linarith
    have smaller : (b:ℝ)*(p/(1-p)) < 1 := by rw [← mul_div_assoc,div_lt_iff₀ pos]; linarith
    simp only [future]
    rw [sum_toss]
    calc
      _ = toss s p (fun R => moved M L R + b * toss (s \ R) (p/(1-p)) (moved M L)) := by
        apply toss_congr
        intro R hR
        rw [sum_add_distrib,moved]
        have e := perm R (hR.trans hs)
        have eq : ∑ x ∈ L, future M b (s \ R) (p/(1-p)) (M R x) =
            ∑ x ∈ L, future M b (s \ R) (p/(1-p)) x :=
          sum_bij (fun x _ => M R x) (fun _ hx => e.mapsTo hx)
            (fun _ hx _ hy eq => e.injOn hx hy eq)
            (fun _ hy => by obtain ⟨x,hx,eq⟩ := e.surjOn hy; exact ⟨x,hx,eq⟩) (by simp)
        rw [eq,ih (sdiff_subset.trans hs) (div_nonneg hp pos.le) smaller]
      _ = _ := by
        rw [toss_add,toss_mul,toss_later,mul_div_cancel₀ _ pos.ne',add_mul,one_mul,add_comm]

variable [Fintype I]

/-- A dimension-free Bernoulli version of the matching estimate. -/
theorem movement (budget : Budget M L U C K) (perm : ∀ R ⊆ U, Set.BijOn (M R) ↑L ↑L)
    (hc : c ∈ Set.Ioc (0:ℝ) 1) (hC : c ≤ density C) (hp : p ∈ Set.Ioc (0:ℝ) 1) :
    toss U p (moved M L) ≤ 64*(K+1:ℝ)*price c*p*L.card := by
  have hp0 := hp.1
  have one := price_ge hc
  have positive : 0 < price c := by linarith
  by_cases huge : 1 ≤ 32*price c*p
  · have triv := toss_mono (s := U) (f := moved M L) (g := fun _ => (L.card:ℝ))
      ⟨hp0.le,hp.2⟩ (fun R _ => moved_le M L R)
    rw [toss_const] at triv
    refine triv.trans (le_mul_of_one_le_left (by positivity) ?_)
    nlinarith [show 0 ≤ (K:ℝ)*price c*p by positivity]
  let b := ⌈1 / (32 * price c * p)⌉₊
  have ub : (b:ℝ) < 1/(32*price c*p) + 1 := Nat.ceil_lt_add_one (by positivity)
  have lb : 1/(32*price c*p) ≤ (b:ℝ) := Nat.le_ceil _
  have up := (sub_lt_iff_lt_add.mpr ub : (b:ℝ)-1 < 1/(32*price c*p))
  rw [lt_div_iff₀ (by positivity)] at up
  have bp : 0 ≤ (b:ℝ)*p := by positivity
  have m : price c*(b*p) < 1/16 := by linarith
  have bsmall : (b:ℝ)*p < 1 := by nlinarith [mul_le_mul_of_nonneg_right one bp]
  have size : (10 * price c+1)*(b*p) ≤ 1 := by nlinarith [mul_le_mul_of_nonneg_right one bp]
  have bound := sum_le_sum (s := L) (fun _ hx => budget.future_le hc hC b hp0.le size hx)
  rw [stationary perm b (Subset.refl _) hp0.le bsmall,sum_const,nsmul_eq_mul] at bound
  have pos : (0:ℝ) < b := lt_of_lt_of_le (by positivity) lb
  apply le_of_mul_le_mul_left _ pos
  refine bound.trans ?_
  rw [div_le_iff₀ (by positivity)] at lb
  calc
    _ ≤ (L.card:ℝ) * (2*(K+1)) * (b*(32*price c*p)) := le_mul_of_one_le_right (by positivity) lb
    _ = _ := by ring

end
end GeodesicConsensus
