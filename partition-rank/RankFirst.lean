module

public import RankDetect
public import RankExponent

@[expose] public section
noncomputable section
namespace PartitionRank.Detect
open Real Coins Classical
universe w

private theorem tail (D N q n t : ℕ) (hq : q ≤ N) (hn : n = 4096*(D+1)*N)
    (ht : n = 4*t) (hN : 1 ≤ N) :
    price q (n*D) * (exp (-(n:ℝ)/16) + price q (t*D) * exp (-(t:ℝ)/16)) ≤ exp (-(N:ℝ)) := by
  let x : ℝ := (13+2*D)*N
  have a : price q (n*D) ≤ exp x := mark_price (D := D) hq (by rw [hn])
  have b : price q (t*D) ≤ exp x := mark_price (D := D) hq (Nat.mul_le_mul_right _ (by omega))
  have h : exp (-(n:ℝ)/16) ≤ exp x * exp (-(t:ℝ)/16) := by
    rw [← exp_add,Real.exp_le_exp]
    have ht' : (t:ℝ) ≤ n := by exact_mod_cast (show t ≤ n by omega)
    have hx : 0 ≤ x := by unfold x; positivity
    linarith
  calc
    _ ≤ exp x * (exp x * exp (-(t:ℝ)/16) + exp x * exp (-(t:ℝ)/16)) := by
      apply mul_le_mul a (add_le_add h (mul_le_mul_of_nonneg_right b (exp_pos _).le))
      · unfold price; positivity
      · positivity
    _ = 2 * (exp x * exp x * exp (-(t:ℝ)/16)) := by ring
    _ ≤ exp 1 * (exp x * exp x * exp (-(t:ℝ)/16)) :=
      mul_le_mul_of_nonneg_right (by linarith [add_one_le_exp 1]) (by positivity)
    _ ≤ _ := by
      rw [← exp_add,← exp_add,← exp_add,exp_le_exp]
      have e : 4*(t:ℝ) = 4096*(D+1:ℝ)*N := by exact_mod_cast ht.symm.trans hn
      have hn' : (1:ℝ) ≤ N := by exact_mod_cast hN
      unfold x
      nlinarith [show 0 ≤ (D:ℝ)*N by positivity]

/-- Uniform over all evaluations into all extensions, even when the
homomorphism is chosen after observing the entire fair cut. -/
theorem simultaneous {X σ F : Type*} [Fintype X] [Fintype σ] [Field F]
    (P : X → X → MvPolynomial σ F) (D N r : ℕ) (hd : ∀ x y, (P x y).totalDegree ≤ D)
    (hq : Fintype.card σ + 1 ≤ N) (hr : 16*r < 4096*(D+1)*N) :
    Rare (Bad.{w} P (4096*(D+1)*N-1) r) (exp (-(N:ℝ))) := by
  let n := 4096*(D+1)*N-1
  let t := 1024*(D+1)*N
  have h : n+1 = 4096*(D+1)*N := by unfold n; omega
  have ht : n+1 = 4*t := by rw [h]; unfold t; ring
  exact (first_minors P D r hd ht (by omega)).mono (fun _ h => h)
    (tail D N _ _ t (by omega) h ht (by omega))

end PartitionRank.Detect
end
