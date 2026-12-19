module
public import Walk

@[expose] public section
namespace CriticalOverlap.Walk
noncomputable section
open Finset

variable {α : Type} [Fintype α] (p : Walk α)

private lemma mean_le {f g : α → ℝ} (h : ∀ a, f a ≤ g a) : p.mean f ≤ p.mean g :=
  sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (h a) (p.nonneg a)

/-- On one coordinate, two functions increasing in the same increment have
nonnegative covariance. Different symbols may have the same increment. -/
private lemma scalar_association (f g : α → ℝ)
    (hf : ∀ a b, p.z a ≤ p.z b → f a ≤ f b) (hg : ∀ a b, p.z a ≤ p.z b → g a ≤ g b) :
    p.mean f * p.mean g ≤ p.mean (fun a => f a * g a) := by
  have hconst (c : ℝ) : p.mean (fun _ => c) = c := by rw [mean, ← sum_mul, p.norm, one_mul]
  have hadd (u v : α → ℝ) : p.mean (fun a => u a + v a) = p.mean u + p.mean v := by
    simp only [mean, mul_add, sum_add_distrib]
  have hmul (c : ℝ) (u : α → ℝ) : p.mean (fun a => c * u a) = c * p.mean u := by
    rw [mean, mean, mul_sum]
    exact sum_congr rfl fun _ _ => mul_left_comm ..
  have hcross (a b : α) : f a * g b + g a * f b ≤ f a * g a + f b * g b := by
    have h : 0 ≤ (f a - f b) * (g a - g b) := by
      rcases le_total (p.z a) (p.z b) with hab | hba
      · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (hf a b hab))
          (sub_nonpos.mpr (hg a b hab))
      · exact mul_nonneg (sub_nonneg.mpr (hf b a hba)) (sub_nonneg.mpr (hg b a hba))
    linarith only [h]
  have hone (a : α) : p.mean g * f a + p.mean f * g a ≤
      f a * g a + p.mean (fun b => f b * g b) := by
    have h := mean_le p (hcross a)
    rw [hadd, hmul, hmul, hadd, hconst] at h
    simpa only [mul_comm] using h
  have h := mean_le p hone
  rw [hadd, hmul, hmul, hadd, hconst] at h
  linarith only [h]

/-- Harris inequality for the finite product of increments, with the order
pulled back from `ℝ` rather than assumed on the alphabet. -/
theorem avg_association (n : ℕ) (f g : (Fin n → α) → ℝ)
    (hf : ∀ x y, (∀ i, p.z (x i) ≤ p.z (y i)) → f x ≤ f y)
    (hg : ∀ x y, (∀ i, p.z (x i) ≤ p.z (y i)) → g x ≤ g y) :
    p.avg n f * p.avg n g ≤ p.avg n (fun x => f x * g x) := by
  induction n with
  | zero =>
    have he (u : (Fin 0 → α) → ℝ) : p.avg 0 u = u Fin.elim0 := by
      have h : u = fun _ => u Fin.elim0 := funext fun x => congrArg u (Subsingleton.elim x _)
      exact (congrArg (p.avg 0) h).trans (p.avg_const _ _)
    rw [he, he, he]
  | succ n ih =>
    have hcons (a b : α) (x y : Fin n → α) (ha : p.z a ≤ p.z b)
        (hx : ∀ i, p.z (x i) ≤ p.z (y i)) :
        ∀ i : Fin (n+1), p.z (Fin.cons (α := fun _ => α) a x i) ≤
          p.z (Fin.cons (α := fun _ => α) b y i) := by
      simp only [Fin.forall_fin_succ, Fin.cons_zero, Fin.cons_succ]
      exact ⟨ha, hx⟩
    rw [avg_succ, avg_succ, avg_succ]
    refine (scalar_association p _ _ ?_ ?_).trans (mean_le p fun a => ?_)
    · intro a b hab
      exact p.avg_mono fun x => hf _ _ (hcons a b x x hab fun _ => le_rfl)
    · intro a b hab
      exact p.avg_mono fun x => hg _ _ (hcons a b x x hab fun _ => le_rfl)
    · exact ih (fun x => f (Fin.cons a x)) (fun x => g (Fin.cons a x))
        (fun x y h => hf _ _ (hcons a a x y le_rfl h))
        (fun x y h => hg _ _ (hcons a a x y le_rfl h))

/-- Survival biases the endpoint upwards. On the surviving event the final
headroom dominates the positive part of the unshifted endpoint. -/
theorem positive_correlation (n : ℕ) (h : ℝ) (hh : 0 ≤ h) :
    p.survive n h * p.avg n (fun x => max 0 (p.pos n x)) ≤ p.killed n h 1 := by
  refine (p.avg_association n (p.alive n h) (fun x => max 0 (p.pos n x)) ?_ ?_).trans
    (p.avg_mono fun x => ?_)
  · intro x y hxy
    have hstep (ha : p.above n h x) : p.above n h y := fun t =>
      (ha t).trans (add_le_add_right (sum_le_sum fun i _ => hxy i) h)
    unfold alive
    split_ifs with hx hy <;> first | exact le_rfl | exact zero_le_one | exact (hy (hstep hx)).elim
  · intro x y hxy
    exact max_le_max le_rfl (sum_le_sum fun i _ => hxy i)
  · by_cases hx : p.above n h x
    · have ht : 0 ≤ h + p.pos n x := by
        simpa [pos] using hx (Fin.last n)
      simp only [alive, ite_eq_left hx, one_mul, pow_one]
      exact max_le ht (le_add_of_nonneg_left hh)
    · simp [alive, hx]

end
end CriticalOverlap.Walk
