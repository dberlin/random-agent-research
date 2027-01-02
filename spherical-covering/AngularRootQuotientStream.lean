module

public import AngularRootColumn
public import AngularRootQuotientTable

@[expose] public section
namespace SphericalCovering.AngularLoss.AngularRoot.Cell.Expansion.Stream
open ChartGaussian.Moments.Mass.Taylor

/-- If the stored prefix is empty, its tail already encloses every shifted term. -/
def drop (p : Stream) : Stream := ⟨p.data.tail,p.tail⟩

def shrinkBall (x : JetBall) : JetBall := (x.times 2).byNat 7

def shrink (p : Stream) : Stream := ⟨p.data.map shrinkBall,shrinkBall p.tail⟩

/-- Divide by 3.5 only after addition, using small integer scaling instead
of a second full-width fixed-point multiplication at every coefficient. -/
def «next» (p prev : Stream) : Stream := (p.drop.add (prev.drop.mul step)).shrink

variable {p prev : Stream} {g : Column} {f : ℕ → ℕ → ℝ} {a : ℕ} {A B C : ℝ}
local notation "Q" => Division.quotient (speed 46 6.5)

lemma Has.drop (hp : p.Has g) : p.drop.Has (fun j => g (j+1)) := by
  intro j
  rw [get,Stream.drop,List.getElem?_tail]
  exact hp (j+1)

lemma Has.shrink (hp : p.Has g) : p.shrink.Has (fun j => g j/3.5) := by
  intro j
  have h := ((hp j).times 2).byNat (by decide : 0 < 7)
  rw [show g j * (↑(2:ℕ):ℝ) / (↑(7:ℕ):ℝ) = g j/3.5 by push_cast; ring] at h
  have he : p.shrink.get j = shrinkBall (p.get j) := by
    simp only [get,Stream.shrink,List.getElem?_map]
    cases p.data[j]? <;> rfl
  rw [he]
  exact h

lemma next_zero_has (hp : p.Has (f 0)) :
    (p.next (constant JetBall.zero)).Has (Q f 0) := by
  have hz : (constant JetBall.zero).Has (fun _ => 0) := fun _ => JetBall.has_zero
  intro j
  rw [Division.quotient_zero]
  simpa only [Stream.next,mul_zero,add_zero] using (hp.drop.add (hz.drop.mul step_at)).shrink j

lemma next_has (hp : p.Has (f (a+1))) (hq : prev.Has (Q f a)) :
    (p.next prev).Has (Q f (a+1)) := by
  intro j
  rw [Division.quotient_succ,div_mul_eq_mul_div,← add_div]
  exact (hp.drop.add (hq.drop.mul step_at)).shrink j

lemma ratio_bound : |speed 46 6.5/3.5| ≤ 0.64 := by
  apply le_of_sq_le_sq _ (by norm_num)
  rw [sq_abs,div_pow,speed_sq]
  norm_num

/-- Uniform propagation for the forced recurrence. The input term is
needed for the second quotient even after the original input has stopped. -/
lemma next_bound (hp : ∀ j, |f (a+1) j| ≤ A) (hq : ∀ j, |Q f a j| ≤ B) (j : ℕ) :
    |Q f (a+1) j| ≤ A/3.5 + 0.64*B := by
  rw [Division.quotient_succ]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_div,abs_of_pos (by norm_num : (0:ℝ) < 3.5)]
    exact div_le_div_of_nonneg_right (hp _) (by norm_num)
  · rw [abs_mul]
    exact mul_le_mul ratio_bound (hq _) (abs_nonneg _) (by norm_num)

lemma tail_step (hp : ∀ j, f (a+1) j = 0) (hq : ∀ j, |Q f a j| ≤ B) (j : ℕ) :
    |Q f (a+1) j| ≤ 0.64*B := by
  rw [Division.quotient_succ,hp,zero_div,zero_add,abs_mul]
  exact mul_le_mul ratio_bound (hq _) (abs_nonneg _) (by norm_num)

lemma tail_bound (hp : ∀ i j, 32 ≤ i → f i j = 0) (ha : 31 ≤ a)
    (hq : ∀ j, |Q f a j| ≤ B) (k j : ℕ) : |Q f (a+k) j| ≤ 0.64^k*B := by
  induction k generalizing j with
  | zero => simpa only [Nat.add_zero,pow_zero,one_mul] using hq j
  | succ k ih =>
    rw [Nat.add_succ,pow_succ',mul_assoc]
    exact tail_step (fun l => hp _ l (by omega)) ih j

/-- The repeated division adds a linear factor to the geometric tail, not
a second independent time-loop. Both starting bounds refer to row `a`. -/
lemma tail_bound₂ (hp : ∀ i j, 32 ≤ i → f i j = 0) (ha : 31 ≤ a)
    (hq : ∀ j, |Q f a j| ≤ B) (hqq : ∀ j, |Q (Q f) a j| ≤ C) (k j : ℕ) :
    |Q (Q f) (a+k) j| ≤ 0.64^k*(C+k*(B/3.5)) := by
  induction k generalizing j with
  | zero => simpa using hqq j
  | succ k ih =>
    apply (next_bound (tail_bound hp ha hq (k+1)) ih j).trans_eq
    rw [pow_succ,Nat.cast_succ]
    ring

end SphericalCovering.AngularLoss.AngularRoot.Cell.Expansion.Stream
