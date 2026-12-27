module

public import FormulaComposition.EntropyBasic
public import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

namespace FormulaComposition.Entropy
open Finset Real FormulaComposition.Count
open scoped Classical
noncomputable section

variable {Ω α β γ ι : Type} {s : Finset Ω} {f : Ω → α} {g : Ω → β} {k : Ω → γ}

theorem H_nonneg (s : Finset Ω) (f : Ω → α) : 0 ≤ H s f := by
  apply sum_nonneg
  intro x hx
  exact sub_nonneg.mpr (log_le_log (fpos f hx) (Nat.cast_le.mpr (card_le_card (filter_subset _ _))))

theorem H_const (s : Finset Ω) (a : α) : H s (fun _ => a) = 0 := by simp [H, fiber]

theorem shared (hf : Knows s f k) (hg : Knows s g k) :
    H s (join f g) + H s k ≤ H s f + H s g := by
  have hf' := (Knows.both hf (show Knows s f f from fun _ _ _ _ h => h)).le
  have hg' := (Knows.both hg (show Knows s g g from fun _ _ _ _ h => h)).le
  have hu : Knows s (join k (join f g)) (join f g) := fun _ _ _ _ h => congrArg Prod.snd h
  have hb := hu.le
  rw [chain s k] at hf' hg' hb
  have hh := sum_le_sum (s := s.image k) fun a _ => subadd (fiber s k a) f g
  rw [sum_add_distrib] at hh
  linarith

theorem H_pi [Fintype ι] (s : Finset Ω) (X : Ω → ι → α) :
    H s X ≤ ∑ i, H s (fun x => X x i) := by
  have aux (t : Finset ι) : ∀ {δ : Type} (f : Ω → δ),
      (∀ x ∈ s, ∀ y ∈ s, (∀ i ∈ t, X x i = X y i) → f x = f y) →
      H s f ≤ ∑ i ∈ t, H s (fun x => X x i) := by
    induction t using Finset.induction_on with
    | empty =>
      intro δ f h
      have hf : Knows s (fun _ => ()) f := fun x hx y hy _ => h x hx y hy (by simp)
      simpa only [H_const, sum_empty] using hf.le
    | @insert a t ha ih =>
      intro δ f h
      let F (x : Ω) (i : t) := X x i
      have hi := ih F (fun _ _ _ _ he => funext fun i => he i i.property)
      have hf : Knows s (join (fun x => X x a) F) f := by
        intro x hx y hy he
        apply h x hx y hy
        intro i hi
        rcases mem_insert.mp hi with rfl | hi
        · exact congrArg Prod.fst he
        exact congrFun (show F x = F y from congrArg Prod.snd he) ⟨i,hi⟩
      rw [sum_insert ha]
      exact hf.le.trans ((subadd _ _ _).trans (add_le_add le_rfl hi))
  exact aux univ X (fun _ _ _ _ h => funext fun i => h i (mem_univ i))

theorem bit_bound (s : Finset Ω) (f : Ω → Bool) : H s f ≤ s.card * log 2 := by
  simpa using H_card s f

/-- A deliberately loose affine bound with a very small intercept, so that
error rates can be averaged before taking the entropy penalty. -/
theorem bit_rare (s : Finset Ω) (f : Ω → Bool) (b : Bool) :
    H s f ≤ (s.card : ℝ) / 10^45 + 200 * (s.filter fun x => f x ≠ b).card := by
  let p : ℝ := (2^200 : ℝ)⁻¹
  have hp : 0 < p := by unfold p; positivity
  have hq : 0 < 1 - p := by unfold p; norm_num
  let w (a : Bool) := if a = b then 1-p else p
  have hw (a : Bool) : 0 < w a := by unfold w; split <;> assumption
  have hu : (∑ a ∈ @Finset.image Ω Bool (fun x y => Classical.propDecidable (x = y)) f s, w a) ≤ 1 := by
    apply le_trans (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun a _ _ => (hw a).le))
    cases b <;> simp [w]
  have h := gibbs s f w (fun x _ => hw (f x))
  refine le_trans ((le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr hu))).trans h) ?_
  have hw0 : -log (1-p) ≤ (1 : ℝ) / 10^45 := by
    rw [← log_inv]
    exact (log_le_sub_one_of_pos (inv_pos.mpr hq)).trans (by unfold p; norm_num)
  have hw1 : -log p ≤ 200 := by
    unfold p; rw [log_inv, neg_neg, log_pow]; push_cast; linarith [log_two_lt_d9]
  have hh (x) (_ : x ∈ s) : -log (w (f x)) ≤ 1 / 10^45 + (if f x ≠ b then 200 else 0) := by
    by_cases hx : f x = b
    · simpa [w,hx] using hw0
    simp only [w,hx,ite_false,ne_eq,not_false_eq_true,ite_true]
    exact hw1.trans (le_add_of_nonneg_left (by positivity))
  have hi := sum_le_sum hh
  rw [sum_add_distrib, ← sum_filter] at hi
  simp only [sum_const,nsmul_eq_mul] at hi
  linarith

def known [Fintype ι] (v : ι → Option Bool) := ((univ.filter fun i => v i ≠ none).card : ℝ)

def mistakes [Fintype ι] (r t : ι → Bool) := ((univ.filter fun i => r i ≠ t i).card : ℝ)

theorem H_patch [Fintype ι] (s : Finset Ω) (r t : Ω → ι → Bool) :
    H s r ≤ H s t + (s.card : ℝ) * Fintype.card ι / 10^45 +
      200 * ∑ x ∈ s, mistakes (r x) (t x) := by
  let E (x : Ω) (i : ι) := xor (r x i) (t x i)
  have he : Knows s (join t E) r := by
    intro x _ y _ h
    have ht : t x = t y := congrArg Prod.fst h
    have hi : E x = E y := congrArg Prod.snd h
    funext i
    have hh := congrFun hi i
    simp only [E,ht] at hh
    cases hy : t y i <;> simp [hy] at hh <;> exact hh
  have hi := sum_le_sum (s := (univ : Finset ι)) fun i _ => bit_rare s (fun x => E x i) false
  have hm : (∑ i, ((s.filter fun x => E x i ≠ false).card : ℝ)) = ∑ x ∈ s, mistakes (r x) (t x) := by
    have hk (i : ι) : ((s.filter fun x => E x i ≠ false).card : ℝ) =
        ∑ x ∈ s, if r x i ≠ t x i then (1 : ℝ) else 0 := by rw [← sum_filter]; simp [E]
    simp_rw [hk]; rw [sum_comm]; simp only [← sum_filter, sum_const, nsmul_eq_mul, mul_one,mistakes]
  rw [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, ← mul_sum, hm] at hi
  linarith [H_pi s E, he.le, subadd s t E]

theorem H_patch_bound [Fintype ι] (s : Finset Ω) (r t : Ω → ι → Bool) {ε : ℝ}
    (h : ∀ x ∈ s, mistakes (r x) (t x) ≤ ε * Fintype.card ι) :
    H s r ≤ H s t + (1/10^45 + 200 * ε) * (s.card : ℝ) * Fintype.card ι := by
  have hh := sum_le_sum h
  rw [sum_const,nsmul_eq_mul] at hh
  linarith [H_patch s r t]

/-- A common recovered key saves one entropy term, even when neither
encoder is close to injective. -/
theorem code_pair (a : Knows s (join f g) id) (b : Knows s f k) (c : Knows s g k) :
    total s + H s k ≤ H s f + H s g := (add_le_add a.inj le_rfl).trans (shared b c)

end
end FormulaComposition.Entropy

#check FormulaComposition.Entropy.H_patch_bound
#print axioms FormulaComposition.Entropy.H_patch_bound
