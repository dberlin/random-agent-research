module
public import Walk
public import CriticalOverlap

@[expose] public section
namespace CriticalOverlap
noncomputable section
open Finset Real
open scoped Classical

/-- Bernoulli source and independent reveal process at the entropy threshold. -/
structure CriticalSource where
  a : ℝ
  r : ℝ
  ha : 0 < a
  ha' : a < 1
  hr : 0 < r
  hr' : r < 1
  critical : r * log 2 = -(a * log a + (1-a) * log (1-a))

namespace CriticalSource
variable (s : CriticalSource)

def bit (b : Bool) := if b then 1 - s.a else s.a
def reveal (b : Bool) := if b then s.r else 1 - s.r

lemma bit_pos (b : Bool) : 0 < s.bit b := by cases b <;> simp [bit, s.ha, s.ha']
lemma reveal_pos (b : Bool) : 0 < s.reveal b := by cases b <;> simp [reveal, s.hr, s.hr']

def law (n : ℕ) : Source n where
  w _ := s.bit
  pos _ := s.bit_pos
  norm _ := by simp [bit]

/-- Positive steps increase the remaining distance to the likelihood barrier. -/
def walk : Walk (Bool × Bool) where
  w x := s.bit x.1 * s.reveal x.2
  z x := -log (s.bit x.1) - (if x.2 then log 2 else 0)
  nonneg x := (mul_pos (s.bit_pos x.1) (s.reveal_pos x.2)).le
  norm := by simp [Fintype.sum_prod_type, bit, reveal]; ring
  centered := by
    simp [Fintype.sum_prod_type, bit, reveal]
    linarith only [s.critical]
  spread := by
    refine sum_pos' (fun x _ => mul_nonneg (mul_pos (s.bit_pos _) (s.reveal_pos _)).le
      (sq_nonneg _)) ⟨(false, false), mem_univ _, ?_⟩
    refine mul_pos (mul_pos (s.bit_pos _) (s.reveal_pos _)) (sq_pos_of_ne_zero ?_)
    simpa [bit] using (log_neg s.ha s.ha').ne

def mask (n : ℕ) (m : Mask n) := ∏ i : Fin n, s.reveal (decide (i ∈ m))

theorem mask_nonneg (n : ℕ) (m : Mask n) : 0 ≤ s.mask n m :=
  prod_nonneg fun _ _ => (s.reveal_pos _).le

private def maskBits (n : ℕ) : Mask n ≃ Bits n where
  toFun m i := decide (i ∈ m)
  invFun y := univ.filter fun i => y i
  left_inv m := by ext; simp
  right_inv y := by funext i; simp

theorem mask_sum (n : ℕ) : ∑ m, s.mask n m = 1 := by
  change ∑ m, ∏ i, s.reveal (maskBits n m i) = 1
  rw [Equiv.sum_comp (maskBits n) (fun y => ∏ i, s.reveal (y i)),
    ← Fintype.prod_sum (fun _ : Fin n => s.reveal)]
  simp [reveal]

/-- Pair the input and its mask without changing either marginal. -/
def letters (n : ℕ) (m : Mask n) (x : Bits n) : Fin n → Bool × Bool :=
  fun i => (x i, decide (i ∈ m))

private def pairEquiv (n : ℕ) : Mask n × Bits n ≃ (Fin n → Bool × Bool) where
  toFun z := letters n z.1 z.2
  invFun y := ((maskBits n).symm (fun i => (y i).2), fun i => (y i).1)
  left_inv z := Prod.ext ((maskBits n).symm_apply_apply z.1) rfl
  right_inv y := by
    funext i
    exact Prod.ext rfl (congrFun ((maskBits n).apply_symm_apply (fun j => (y j).2)) i)

lemma prefix_steps (n : ℕ) (m : Mask n) (x : Bits n) (t : Time n) :
    (∑ i : Fin n with i.val < t.val, s.walk.z (letters n m x i)) = -score (s.law n) m x t := by
  have hmass : log (prefixMass (s.law n) x t) =
      ∑ i : Fin n with i.val < t.val, log (s.bit (x i)) :=
    log_prod (fun i _ => (s.bit_pos (x i)).ne')
  have hset : ((univ : Finset (Fin n)).filter fun i => i.val < t.val).filter (fun i => i ∈ m) =
      m.filter (fun i => i.val < t.val) := by ext; simp [and_comm]
  rw [score, hmass]
  simp only [walk, letters, decide_eq_true_eq, sum_sub_distrib, sum_neg_distrib, ← sum_filter,
    hset, sum_const, nsmul_eq_mul]
  ring

lemma above_iff (n : ℕ) (m : Mask n) (x : Bits n) (h : ℝ) :
    s.walk.above n h (letters n m x) ↔ peak (s.law n) m x ≤ h := by
  unfold Walk.above
  simp only [prefix_steps, ← sub_eq_add_neg, sub_nonneg]
  exact ⟨fun H => H (tau (s.law n) m x), fun H t => (score_le_peak (s.law n) m x t).trans H⟩

lemma letter_mass (n : ℕ) (m : Mask n) (x : Bits n) :
    (∏ i, s.walk.w (letters n m x i)) = s.mask n m * mass (s.law n) x := by
  simp only [walk, letters, prod_mul_distrib, mask, mass, law, mul_comm]

theorem average_letters (n : ℕ) (F : (Fin n → Bool × Bool) → ℝ) :
    average (s.mask n) (fun m => expect (s.law n) (fun x => F (letters n m x))) =
      s.walk.avg n F := by
  rw [Walk.avg, ← Equiv.sum_comp (pairEquiv n), Fintype.sum_prod_type, average]
  refine sum_congr rfl fun m _ => ?_
  rw [expect, mul_sum]
  refine sum_congr rfl fun x _ => ?_
  change _ = (∏ i, s.walk.w (letters n m x i)) * F (letters n m x)
  rw [letter_mass, mul_assoc]

theorem average_expect (n : ℕ) (f : Mask n → Bits n → ℝ) :
    average (s.mask n) (fun m => expect (s.law n) (f m)) =
      s.walk.avg n (fun y => f (univ.filter fun i => (y i).2) (fun i => (y i).1)) := by
  let F := fun y => f ((pairEquiv n).symm y).1 ((pairEquiv n).symm y).2
  change _ = s.walk.avg n F
  rw [← average_letters]
  have he (m : Mask n) (x : Bits n) : F (letters n m x) = f m x := by
    change F (pairEquiv n (m, x)) = _
    simp only [F, Equiv.symm_apply_apply]
  simp only [he]

/-- The probability of staying below the barrier, averaged over the independent
reveal mask, equals random-walk survival including the initial time. -/
theorem peak_survival (n : ℕ) (h : ℝ) :
    average (s.mask n) (fun m => prob (s.law n) (fun x => peak (s.law n) m x ≤ h)) =
      s.walk.survive n h := by
  rw [Walk.survive, ← average_letters]
  refine congrArg (average (s.mask n)) (funext fun m => ?_)
  rw [prob, expect]
  refine sum_congr rfl fun x _ => ?_
  by_cases hh : peak (s.law n) m x ≤ h <;> simp [Walk.alive, above_iff, hh]

end CriticalSource
end
end CriticalOverlap
