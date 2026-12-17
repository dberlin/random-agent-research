module
public import OverlapOrders
public import Hardness
@[expose] public section
namespace Overlap
open Finset
noncomputable section
open scoped Classical

theorem answer_hardness : AnswerHardness := by
  intro s h u
  obtain ⟨c,p,n₀,h₀⟩ := MissingWord.Xor.answer_hardness h u.le
  refine ⟨c,p,n₀,fun n hn P W w good factors => ?_⟩
  let q : MissingWord.Xor.Answers (2^n) (n+1) s W := ⟨P,good.1,good.2.1,good.2.2,factors⟩
  exact (h₀ n hn W w q).trans (Real.log_le_log w (by linarith))

/-- The maximum, not mean, overlap is bounded below; only orientations
between records that can be active together are used. -/
theorem maximum_overlap {p : ℝ} (hp : 1/2 < p) (hp' : p ≤ 1) :
    ∃ a : ℝ, 0 < a ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ (T B : ℕ) (S : Type) [Fintype S],
      0 < B → B ≤ T → Scheme (Share n) (Share n) (Word n) (Fin T) S (missing n) B p →
      a * Real.sqrt (2^n) ≤ Real.sqrt B * Real.log (2*((T:ℝ)/B)) :=
  xor_overlap answer_hardness hp hp'

theorem maximum_overlap_squared {p : ℝ} (hp : 1/2 < p) (hp' : p ≤ 1) :
    ∃ a : ℝ, 0 < a ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ (T B : ℕ) (S : Type) [Fintype S],
      0 < B → B ≤ T → Scheme (Share n) (Share n) (Word n) (Fin T) S (missing n) B p →
      a * 2^n ≤ B * Real.log (2*(T:ℝ)/B)^2 := by
  obtain ⟨a,h,n₀,e⟩ := maximum_overlap hp hp'
  refine ⟨a^2,by positivity,n₀,fun n hn T B S _ b t D => ?_⟩
  have q := pow_le_pow_left₀ (by positivity) (e n hn T B S b t D) 2
  rw [mul_pow,mul_pow,Real.sq_sqrt (by positivity),Real.sq_sqrt (by positivity),← mul_div_assoc] at q
  exact q

theorem polynomial_log {p : ℝ} (hp : 1/2<p) (hp' : p≤1) (d : ℕ) :
    ∃ a : ℝ, 0<a ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ (T B : ℕ) (S : Type) [Fintype S],
      0<B → B≤T → Real.log T ≤ (n:ℝ)^d →
      Scheme (Share n) (Share n) (Word n) (Fin T) S (missing n) B p →
      a * 2^n / (n:ℝ)^(2*d) ≤ B := by
  obtain ⟨a,h,n₀,e⟩ := maximum_overlap_squared hp hp'
  refine ⟨a/4,by positivity,max 1 n₀,fun n hn T B S _ b t l D => ?_⟩
  have q := e n (by omega) T B S b t D
  have z : (1:ℝ) ≤ B := by exact_mod_cast b
  have y : (B:ℝ) ≤ T := by exact_mod_cast t
  have u : (0:ℝ) < B := by linarith
  have v : (0:ℝ) < T := by linarith
  have w : (1:ℝ) ≤ n := by exact_mod_cast (by omega : 1≤n)
  have pos := Real.log_nonneg (show 1 ≤ 2*(T:ℝ)/B from (le_div_iff₀ u).mpr (by linarith))
  have upper : Real.log (2*(T:ℝ)/B) ≤ 2*(n:ℝ)^d := by
    rw [Real.log_div (by positivity) u.ne',Real.log_mul (by norm_num) v.ne']
    linarith [Real.log_nonneg z,Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2),one_le_pow₀ (n:=d) w]
  have g := q.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ pos upper 2) u.le)
  rw [div_le_iff₀ (by have : (0:ℝ)<n := (by linarith); positivity),mul_comm 2 d,pow_mul]; linarith

#print axioms polynomial_log
#print axioms answer_hardness
#print axioms maximum_overlap
#print axioms maximum_overlap_squared
end
end Overlap
