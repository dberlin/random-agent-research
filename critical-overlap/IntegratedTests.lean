module
public import KilledKernel

@[expose] public section
namespace CriticalOverlap.Walk
noncomputable section
open Real Finset
open scoped Classical
variable {α : Type} [Fintype α] (p : Walk α)

private lemma peak_nonneg (n : ℕ) (x : Fin n → α) : 0 ≤ p.maxPos n x := by
  simpa using (p.maxPos_le_iff n x _).mp le_rfl 0

lemma wall_nonneg (b : ℕ) (y : Fin b → α) : 0 ≤ p.wall b y :=
  p.reversedSign.peak_nonneg b y

private lemma peak_mean_bound (T : ℕ) :
    p.avg T (p.maxPos T) ≤ √(p.mean (fun a => p.z a ^ 2)) * √(T : ℝ) := by
  let u := p.avg T (p.maxPos T)
  have h := p.avg_mono (n := T) (f := fun x => 2*u*p.maxPos T x)
    (g := fun x => p.maxPos T x ^ 2 + u^2) fun x => by
      nlinarith [sq_nonneg (p.maxPos T x - u)]
  rw [avg_mul, avg_add, avg_const] at h
  rw [mul_comm, ← Real.sqrt_mul (Nat.cast_nonneg T)]
  apply Real.le_sqrt_of_sq_le
  apply le_trans _ (p.maxPos_square_le T)
  unfold u at h
  linarith

private lemma swap_avg (m n : ℕ) (f : (Fin m → α) → (Fin n → α) → ℝ) :
    (p.avg m fun x => p.avg n (f x)) = p.avg n fun y => p.avg m fun x => f x y := by
  simp only [avg, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_left_comm _ _ _

private lemma avg_error (n : ℕ) (f g : (Fin n → α) → ℝ) (r : ℝ) (hr : 0 ≤ r) :
    |p.avg n f - p.avg n g| * r ≤ p.avg n fun x => |f x - g x| * r := by
  unfold avg
  rw [← sum_sub_distrib]
  apply (mul_le_mul_of_nonneg_right (abs_sum_le_sum_abs _ _) hr).trans
  rw [sum_mul]
  apply sum_le_sum
  intro x _
  rw [← mul_sub, abs_mul, abs_of_nonneg (prod_nonneg fun i _ => p.nonneg (x i)), mul_assoc]

private lemma wall_hit (b : ℕ) (x : ℝ) :
    (p.avg b fun y => hit (p.wall b y) x) = p.survive b x := by
  unfold survive
  congr 1
  funext y
  have h : p.wall b y ≤ x ↔ p.above b x y := by
    simp only [wall, maxPos_le_iff, reversedSign, sum_neg_distrib, above]
    exact forall_congr' fun t => by constructor <;> intro <;> linarith
  simp only [hit, h, alive]

private lemma integrate_shift (b m T : ℕ) (H D C M : ℝ) (hC : 0 ≤ C)
    (modulus : ∀ x y : ℝ, |p.survive b x - p.survive b y| * √(b:ℝ) ≤
      C * (logLength b + |x-y|))
    (F : ℝ → (Fin T → α) → ℝ) (P : (Fin T → α) → ℝ)
    (dist : ∀ x z, |F x z - x| = D + P z) (bound : p.avg T P ≤ M * √(T:ℝ)) :
    |(p.avg b fun y => p.run m (fun x => p.avg T fun z => hit (p.wall b y) (F x z)) H) -
      p.survive (m+b) H| * √(b:ℝ) ≤ C * (logLength b + D + M * √(T:ℝ)) * p.survive m H := by
  have step (x : ℝ) :
      |(p.avg b fun y => p.avg T fun z => hit (p.wall b y) (F x z)) - p.survive b x| *
        √(b:ℝ) ≤ C * (logLength b + D + M * √(T:ℝ)) := by
    rw [swap_avg]
    simp only [wall_hit]
    nth_rw 1 [← p.avg_const T (p.survive b x)]
    refine (p.avg_error T _ _ _ (sqrt_nonneg _)).trans ?_
    apply le_trans (b := p.avg T fun z => C * (logLength b + D + P z))
    · apply p.avg_mono
      intro z
      simpa only [dist, add_assoc] using modulus (F x z) x
    rw [avg_mul, avg_add, avg_const]
    exact mul_le_mul_of_nonneg_left (by gcongr) hC
  have one (n : ℕ) : p.run n (fun _ => 1) = p.survive n := by
    funext x
    simp [run, survive]
  have split := p.run_add m b (fun _ => 1) H
  rw [one, one] at split
  simp only [split, run]
  rw [p.swap_avg b m, show p.survive m H = p.avg m (p.alive m H) from rfl,
    ← p.avg_mul m _ (p.alive m H)]
  refine (p.avg_error m _ _ _ (sqrt_nonneg _)).trans (p.avg_mono ?_)
  intro w
  rw [avg_mul, ← mul_sub, abs_mul, abs_of_nonneg (show 0 ≤ p.alive m H w by
    unfold alive; split <;> simp), mul_assoc, mul_comm _ (p.alive m H w)]
  exact mul_le_mul_of_nonneg_left (step _) (by unfold alive; split <;> simp)

theorem integrated_tests : ∃ M : ℝ, 0 < M ∧ ∀ (b m T : ℕ) (A K D C : ℝ),
    0 ≤ C → 0 ≤ D →
    (∀ x y : ℝ, |p.survive b x - p.survive b y| * √(b:ℝ) ≤ C * (logLength b + |x-y|)) →
    |p.avg b (fun y => p.upperTest m T A K D (p.wall b y)) - p.survive (m+b) (A+K)| *
      √(b:ℝ) ≤ C * (logLength b + D + M * √(T:ℝ)) * p.survive m (A+K) ∧
    |p.avg b (fun y => p.lowerTest m T A D (p.wall b y)) - p.survive (m+b) A| *
      √(b:ℝ) ≤ C * (logLength b + D + M * √(T:ℝ)) * p.survive m A := by
  refine ⟨√(p.mean (fun a => p.z a ^ 2)) + 1, by positivity, ?_⟩
  intro b m T A K D C hC hD modulus
  constructor
  · apply p.integrate_shift b m T (A+K) D C _ hC modulus
      (fun x z => x + D + p.maxPos T z) (p.maxPos T)
    · intro x z
      rw [show x + D + p.maxPos T z - x = D + p.maxPos T z by ring,
        abs_of_nonneg (add_nonneg hD (p.peak_nonneg T z))]
    exact (p.peak_mean_bound T).trans (mul_le_mul_of_nonneg_right (by linarith) (sqrt_nonneg _))
  · apply p.integrate_shift b m T A D C _ hC modulus
      (fun x z => x - D - p.reversedSign.maxPos T z) (p.reversedSign.maxPos T)
    · intro x z
      rw [show x - D - p.reversedSign.maxPos T z - x = -(D + p.reversedSign.maxPos T z) by ring,
        abs_neg, abs_of_nonneg (add_nonneg hD (p.reversedSign.peak_nonneg T z))]
    have h := p.reversedSign.peak_mean_bound T
    simp only [reversedSign, neg_sq] at h
    exact h.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (sqrt_nonneg _))

end
end CriticalOverlap.Walk
