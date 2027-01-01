module

public import PromiseAdaptiveForward

@[expose] public section
noncomputable section
namespace PartialComposition.Adaptive
open Finset
open scoped Classical

open WeightedRounding (walk walk_bound walk_degree speed)

/-- A set of m active classes shares total square-root error at most 1/8. -/
def target (m : ℕ) : ℝ := 1/(64*(max 1 (m:ℝ))^2)

def times (m : ℕ) := speed * (4+Nat.log 2 m)

lemma target_range (m : ℕ) : 0 ≤ target m ∧ target m ≤ 1/64 := by
  unfold target
  have h : 1 ≤ max 1 (m:ℝ) := le_max_left ..
  have h2 := one_le_pow₀ h (n:=2)
  exact ⟨by positivity,one_div_le_one_div_of_le (by norm_num) (by linarith)⟩

lemma target_total (m : ℕ) : m*√(target m) ≤ 1/8 := by
  let t := max 1 (m:ℝ)
  have h : 0 < t := zero_lt_one.trans_le (le_max_left ..)
  have eq : target m = (1/(8*t))^2 := by change 1/(64*t^2) = _; ring
  rw [eq,Real.sqrt_sq (by positivity)]
  have l : (m:ℝ) ≤ t := le_max_right ..
  rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
  linarith

lemma speed_error (m : ℕ) : (19/20:ℝ)^times m ≤ target m := by
  have v : (19/20:ℝ)^speed ≤ 1/4 :=
    (exists_pow_lt_of_lt_one (by norm_num : (0:ℝ)<1/4) (by norm_num : (19/20:ℝ)<1)).choose_spec.le
  have t : max 1 (m:ℝ) ≤ (2:ℝ)^(Nat.log 2 m+1) := by
    apply max_le (one_le_pow₀ (by norm_num))
    exact_mod_cast (Nat.lt_pow_succ_log_self (by decide : 1 < 2) m).le
  rw [times,pow_mul]
  apply (pow_le_pow_left₀ (by positivity) v _).trans
  rw [target,one_div,inv_pow,← one_div]
  apply one_div_le_one_div_of_le (by positivity)
  calc
    _ ≤ 64*((2:ℝ)^(Nat.log 2 m+1))^2 := by gcongr
    _ = 4^(4+Nat.log 2 m) := by
      rw [show (4:ℝ)=2^2 by norm_num,show (64:ℝ)=2^6 by norm_num,← pow_mul,← pow_add,← pow_mul]
      congr 1
      omega

/-- Ordinary signed bounded amplification at the precision used by a
chosen number of classes. Works on arbitrary promises. -/
theorem amplified {A : Type} [Fintype A] (g : Promise (Cube A)) (m : ℕ) :
    SmallError.cost (ordinary A) g (target m) ≤ times m * bdeg g := by
  obtain ⟨u,d,cap,margin⟩ := optimal (ordinary A) g
  let a (x : Cube A) := walk (times m) 1 (u x)
  have h (x) := walk_bound (cap x) (times m) 1 one_pos
  apply Nat.sInf_le (s:={n : ℕ | ∃ p, Approx (ordinary A) g n p (1-2*target m)})
  refine ⟨fun x => 2*a x-1,((walk_degree d (times m) 1).smul 2).sub (Deg.constant 1),?_,?_⟩
  · intro x
    unfold a
    rw [abs_le]
    constructor <;> linarith only [(h x).1,(h x).2.1]
  · intro x b e
    have l := margin x b e
    cases b <;> simp only [a,sgn,Bool.false_eq_true,ite_false,ite_true,one_mul,neg_one_mul] at l ⊢
    · linarith only [speed_error m,(h x).2.2.2 (by linarith only [l])]
    · linarith only [speed_error m,(h x).2.2.1 l]

end PartialComposition.Adaptive
