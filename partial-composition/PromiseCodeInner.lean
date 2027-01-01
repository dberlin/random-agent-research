module

public import PromiseCodeErase
public import PromiseCodeMajority

@[expose] public section
noncomputable section
namespace PartialComposition.Unbounded.PromiseCode
open Finset Majority
open scoped Classical
namespace Inner

variable {m k H N D : ℕ} {η : ℝ}

lemma forced (hp : 0 < k) {h : ℕ} (big : 2 ≤ h)
    (P : Conditioned (2*(100*h)) H N D (D/k) η)
    (hH : 0 < H) (hN : 0 < N) (room : (D:ℝ) ≤ η*H)
    (paid : 3^(2*(100*h)) * (3^H * (4*(D:ℝ)^2)) ≤ (N:ℝ)/6) : h*k ≤ D := by
  rw [← Nat.le_div_iff_mul_le hp]
  by_contra! bad
  apply bad.not_ge
  apply Majority.lower big (P.low (fun _ => blank))
  intro z
  have hit := blank_fit P (by omega) hH hN room paid z
  constructor
  · intro e
    simpa [sgn] using hit true (by simpa [sgn] using e)
  intro e
  simpa [sgn] using hit false (by simp [sgn]; linarith)

lemma sizes (m t : ℕ) (p : 0 < η) :
    ∃ H N : ℕ, 0 < H ∧ 0 < N ∧ ∀ D : ℕ, D ≤ t →
      (D:ℝ) ≤ η*H ∧ 3^m * (3^H * (4*(D:ℝ)^2)) ≤ (N:ℝ)/6 := by
  obtain ⟨H,h⟩ := exists_nat_gt ((t:ℝ)/η)
  obtain ⟨N,n⟩ := exists_nat_gt (6 * (3^m * (3^H * (4*(t:ℝ)^2))))
  have a : 0 < H := Nat.cast_pos.mp (lt_of_le_of_lt (by positivity) h)
  have b : 0 < N := Nat.cast_pos.mp (lt_of_le_of_lt (by positivity) n)
  refine ⟨H,N,a,b,fun D le => ?_⟩
  have c : (D:ℝ) ≤ t := Nat.cast_le.mpr le
  constructor
  · rw [mul_comm]
    exact c.trans ((div_lt_iff₀ p).mp h).le
  apply le_trans _ (show 3^m * (3^H * (4*(t:ℝ)^2)) ≤ (N:ℝ)/6 by linarith only [n])
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) c _) (by norm_num)) (by positivity)) (by positivity)

/-- All the hint parameters are chosen after the prescribed accuracy.
Their lengths do not contribute to the exact flag degree. -/
theorem construct (hk : 0 < k) {h : ℕ} (big : 2 ≤ h) (p : 0 < η) :
    ∃ (B : Type) (_ : Fintype B) (g : Promise (Cube B)),
      Nonempty (Hints g (2*(100*h)) k (2*(100*h)*k) η) ∧
      h*k ≤ udeg (ordinary B) g (1/3) ∧ udeg (ordinary B) g (1/3) ≤ 2*(100*h)*k := by
  let m := 2*(100*h)
  have mp : 0 < m := by unfold m; positivity
  obtain ⟨H,N,hH,hN,pay⟩ := sizes m (m*k) p
  let g := target m k H N η
  have up : udeg (ordinary _) g (1/3) ≤ m*k := exact_upper mp
  obtain ⟨f,hf⟩ := udeg_spec (ordinary _) g (ε:=1/3) (by norm_num)
  obtain ⟨P⟩ := condition hk hf
  exact ⟨Input m k H N,inferInstance,g,⟨hints mp⟩,forced hk big P hH hN
    (pay _ up).1 (pay _ up).2,up⟩

end Inner

end PartialComposition.Unbounded.PromiseCode
