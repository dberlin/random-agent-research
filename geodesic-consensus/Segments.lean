module

public import Projection

@[expose] public section

namespace GeodesicConsensus
open Finset
open scoped Classical
noncomputable section

variable {I : Type} [DecidableEq I]

abbrev Moves (I : Type) := Finset I → Word I → Word I

/-- A segment uses disjoint chunks. The start is fixed for testing projection;
its working endpoint changes as the swaps are performed. -/
inductive Trace (M : Moves I) (x : Word I) : Finset I → Word I → ℕ → Prop where
  | start : Trace M x ∅ x 0
  | next {S : Finset I} {y : Word I} {a : ℕ} (prev : Trace M x S y a)
      (R : Finset I) (dis : Disjoint S R) :
      Trace M x (S ∪ R) (M R y) (a + if M R y = y then 0 else 1)

/-- At each draw, unused sites have conditional inclusion probability p.
All later labels have probability p/(1-p) on the new ground set. -/
def future (M : Moves I) : ℕ → Finset I → ℝ → Word I → ℝ
  | 0, _, _, _ => 0
  | b+1, s, p, y => toss s p fun R => bit (M R y ≠ y) + future M b (s \ R) (p/(1-p)) (M R y)

variable [Fintype I] {c p : ℝ} {b K : ℕ} {M : Moves I} {L : Finset (Word I)}
  {U : Finset I} {C : Set (Word I)}

structure Budget (M : Moves I) (L : Finset (Word I)) (U : Finset I) (C : Set (Word I)) (K : ℕ) : Prop where
  closed : ∀ R ⊆ U, ∀ x ∈ L, M R x ∈ L
  bound : ∀ {x S y a}, x ∈ L → S ⊆ U → Trace M x S y a → projects C x S → a ≤ K

def survives (C : Set (Word I)) (x : Word I) (S s : Finset I) (t : ℝ) :=
  toss s t fun R => bit (projects C x (S ∪ R))

lemma survives_step (C : Set (Word I)) (x : Word I) (S s : Finset I) (b : ℕ) (hp : p < 1) :
    survives C x S s ((b+1 : ℕ)*p) =
    toss s p (fun R => survives C x (S ∪ R) (s \ R) (b*(p/(1-p)))) := by
  have e : ((b+1 : ℕ) : ℝ)*p = p+(1-p)*(b*(p/(1-p))) := by
    have h : 0 < 1-p := by linarith
    push_cast; field_simp; ring
  unfold survives
  rw [e,← toss_fresh]; simp_rw [union_assoc]

lemma survives_empty (x : Word I) (s : Finset I) (hc : c ∈ Set.Ioc (0:ℝ) 1) (hC : c ≤ density C)
    (hp : 0 ≤ p) (size : (10 * price c + 1) * (b*p) ≤ 1) :
    1/2 ≤ survives C x ∅ s (b*p) := by
  simp only [survives,empty_union]
  exact projection_half _ _ _ hc hC (by positivity) (by nlinarith [show 0 ≤ (b:ℝ)*p by positivity])

lemma survives_failed {x : Word I} {S : Finset I} (s : Finset I) (p : ℝ) (bad : ¬projects C x S) :
    survives C x S s p = 0 := by
  refine (toss_congr (g := fun _ => 0) ?_).trans (toss_const ..)
  intro R _; apply bit_false
  rintro ⟨y,hy,e⟩
  exact bad ⟨y,hy,subset_union_left.trans e⟩

lemma next_rate (hc : c ∈ Set.Ioc (0:ℝ) 1) (hp : 0 ≤ p)
    (size : (10 * price c + 1) * (((b+1 : ℕ) : ℝ)*p) ≤ 1) :
    p < 1 ∧ (10 * price c + 1) * (b*(p/(1-p))) ≤ 1 := by
  push_cast at size
  have low := price_ge hc
  have ge : 1 ≤ 10 * price c + 1 := by linarith
  have e : p < 1 := by
    have h : (10 * price c + 1) * p ≤ 1 :=
      le_trans (mul_le_mul_of_nonneg_left (by nlinarith : p ≤ (b+1:ℝ)*p) (by linarith)) size
    nlinarith
  refine ⟨e,?_⟩
  rw [← mul_div_assoc,← mul_div_assoc,div_le_iff₀ (by linarith : 0 < 1-p)]
  nlinarith [mul_le_mul_of_nonneg_right ge hp]

/-- A failed next chunk costs at most one extra move and restarts the argument.
The remaining union is tested against the segment's *initial* word only. -/
lemma Budget.segment (h : Budget M L U C K) (hc : c ∈ Set.Ioc (0:ℝ) 1) (hC : c ≤ density C)
    (b : ℕ) {p : ℝ} (hp : 0 ≤ p) (size : (10 * price c+1)*(b*p) ≤ 1)
    {s S : Finset I} (hs : s ⊆ U) (hS : S ⊆ U) (dis : Disjoint S s)
    {x y : Word I} {a : ℕ} (hx : x ∈ L) (hy : y ∈ L) (hist : Trace M x S y a)
    (ok : projects C x S) :
    a + future M b s p y ≤ (K+1:ℝ) + 2*(K+1)*(1-survives C x S s (b*p)) := by
  induction b generalizing s S x y a p with
  | zero =>
    have e : (a : ℝ) ≤ K := by exact_mod_cast h.bound hx hS hist ok
    simp only [future,Nat.cast_zero,zero_mul,survives,toss_zero,union_empty,bit_true ok]; linarith
  | succ b ih =>
    obtain ⟨lt,sm⟩ := next_rate hc hp size
    have pn : 0 ≤ p/(1-p) := div_nonneg hp (by linarith)
    rw [future,survives_step C x S s b lt]
    let cost := fun R => bit (M R y ≠ y) + future M b (s \ R) (p/(1-p)) (M R y)
    let surv := fun R => survives C x (S ∪ R) (s \ R) (b*(p/(1-p)))
    have step (R : Finset I) (hr : R ⊆ s) :
        (a:ℝ)+cost R ≤ (K+1:ℝ) + 2*(K+1)*(1-surv R) := by
      have u := hr.trans hs
      have live := h.closed R u y hy
      have hr' : s \ R ⊆ U := sdiff_subset.trans hs
      have he := hist.next R (dis.mono_right hr)
      unfold cost surv
      by_cases g : projects C x (S ∪ R)
      · have hd : Disjoint (S ∪ R) (s \ R) := disjoint_union_left.mpr
          ⟨dis.mono_right sdiff_subset,disjoint_sdiff_self_right⟩
        have z := ih pn sm hr' (union_subset hS u) hd hx live he g
        by_cases e : M R y = y
        · simpa [e,bit] using z
        · simpa [e,bit,add_assoc] using z
      · rw [survives_failed _ _ g]
        have empty_ok : projects C (M R y) ∅ := by
          obtain ⟨w,hw,_⟩ := ok; exact ⟨w,hw,empty_subset _⟩
        have tail := ih pn sm hr' (empty_subset _) (by simp) live live .start empty_ok
        have surv0 := survives_empty (M R y) (s \ R) hc hC pn sm
        have paid : (a:ℝ) ≤ K := by exact_mod_cast h.bound hx hS hist ok
        have j : bit (M R y ≠ y) ≤ 1 := by unfold bit; split <;> simp
        push_cast at tail
        nlinarith [mul_le_mul_of_nonneg_left surv0 (show (0:ℝ) ≤ K+1 by positivity)]
    have avg := toss_mono ⟨hp,lt.le⟩ step
    rw [toss_add,toss_const,toss_add s p (fun _ => (K:ℝ)+1),toss_const,
      toss_mul s p (2*(K+1:ℝ)),toss_sub,toss_const] at avg
    exact avg

lemma Budget.future_le (h : Budget M L U C K) (hc : c ∈ Set.Ioc (0:ℝ) 1) (hC : c ≤ density C)
    (b : ℕ) (hp : 0 ≤ p) (size : (10 * price c+1)*(b*p) ≤ 1) {x : Word I} (hx : x ∈ L) :
    future M b U p x ≤ 2*(K+1:ℝ) := by
  have ok : projects C x ∅ := by
    by_contra bad
    have e := survives_failed U (b*p) bad
    linarith [survives_empty x U hc hC hp size]
  have z := h.segment hc hC b hp size (Subset.refl U) (empty_subset _) (by simp) hx hx .start ok
  push_cast at z
  nlinarith [mul_le_mul_of_nonneg_left (survives_empty x U hc hC hp size) (show (0:ℝ) ≤ K+1 by positivity)]

end
end GeodesicConsensus
