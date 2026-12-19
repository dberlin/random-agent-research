module
public import ReturnBound

@[expose] public section
namespace CriticalOverlap
noncomputable section
open Finset
open scoped Classical

namespace Walk
variable {α : Type} [Fintype α] (p : Walk α)

private lemma suffix_return {a b D R : ℕ} {h : ℝ} (x : Fin a → α) (y : Fin b → α)
    (j : Time (a+b)) (hd : a + D ≤ j.val) (hr : j.val + R ≤ a+b)
    (hj : p.peakGap (a+b) j (Fin.append x y) ≤ h) :
    ∃ t : Time b, D ≤ t.val ∧ t.val + R ≤ b ∧
      (∑ i : Fin b with i.val < t.val, p.z (y i)) ≤ h := by
  obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le (show a ≤ j.val by omega)
  refine ⟨⟨k, by omega⟩, by dsimp; omega, by dsimp; omega, ?_⟩
  have hc := ((p.peakGap_le_iff _ _ _ _).mp hj) ⟨a, by omega⟩
  have hl (i : Fin a) : i.val < a + k := by omega
  have hr' (i : Fin b) : ¬ a + i.val < a := by omega
  dsimp only at hc ⊢
  rw [hk, sum_filter, Fin.sum_univ_add, sum_filter, Fin.sum_univ_add] at hc
  rw [sum_filter]
  simp [hl, hr'] at hc
  linarith only [hc]

/-- For a fixed first time, only the left survival factor is reversed. The
second visit may occur anywhere in the allowed window, including its endpoints. -/
theorem separated_bound (n : ℕ) (i : Time n) (D R : ℕ) (h : ℝ) :
    p.avg n (fun x => if p.peakGap n i x ≤ h ∧ ∃ j : Time n,
      i.val + D ≤ j.val ∧ j.val + R ≤ n ∧ p.peakGap n j x ≤ h then 1 else 0) ≤
        p.reversedSign.survive i.val h * p.survive D h * p.survive R (2*h) := by
  obtain ⟨a,ha⟩ := i
  obtain ⟨b,hb⟩ := Nat.exists_eq_add_of_le (Nat.le_of_lt_succ ha)
  subst n
  dsimp only
  have h₀ : 0 ≤ p.reversedSign.survive a h := by
    rw [← p.reversedSign.avg_const a 0]
    exact p.reversedSign.avg_mono fun x => by unfold alive; split <;> norm_num
  rw [mul_assoc]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (p.return_bound b D R h) h₀)
  let rev : Equiv.Perm (Fin a → α) :=
    ⟨fun x i => x i.rev, fun x i => x i.rev, by intro x; funext i; simp,
      by intro x; funext i; simp⟩
  rw [avg, ← Equiv.sum_comp (Fin.appendEquiv a b), Fintype.sum_prod_type]
  conv_rhs => rw [survive, avg, ← Equiv.sum_comp rev, sum_mul]
  refine sum_le_sum fun x _ => ?_
  have hw : (∏ i, p.reversedSign.w (rev x i)) = ∏ i, p.w (x i) :=
    Equiv.prod_comp Fin.revPerm (fun i => p.w (x i))
  rw [hw, avg, mul_sum]
  refine sum_le_sum fun y _ => ?_
  change (∏ i, p.w (Fin.append x y i)) * (if p.peakGap (a+b) ⟨a, ha⟩ (Fin.append x y) ≤ h ∧
    ∃ j : Time (a+b), a + D ≤ j.val ∧ j.val + R ≤ a+b ∧
      p.peakGap (a+b) j (Fin.append x y) ≤ h then 1 else 0) ≤ _
  rw [Fin.prod_univ_add, mul_mul_mul_comm]
  simp only [Fin.append_left, Fin.append_right]
  refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (prod_nonneg fun _ _ => p.nonneg _)
    (prod_nonneg fun _ _ => p.nonneg _))
  split_ifs with hv hs
  · have hl := ((p.peakGap_append a b x y h).mp hv.1).1
    change (1 : ℝ) ≤ p.reversedSign.alive a h (fun i => x i.rev) * 1
    simp [alive, hl]
  · obtain ⟨hi,j,hd,hr,hj⟩ := hv
    exact (hs ⟨((p.peakGap_append a b x y h).mp hi).2, p.suffix_return x y j hd hr hj⟩).elim
  · unfold alive; split <;> norm_num
  · simp

end Walk
end
end CriticalOverlap
