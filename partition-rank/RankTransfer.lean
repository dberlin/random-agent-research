module

public import RankFiniteLift
public import RankSampling

@[expose] public section
noncomputable section
namespace PartitionRank
open Classical Coins GraphWitness Real

universe w
variable {I E X F σ : Type*} [Field F] [Fintype E] [Fintype I] [Nontrivial I]
  [Fintype X] [Fintype σ]

def AllFailure (l r : E → I) (T : (I → X) → MvPolynomial σ F) (H c : ℝ) (draw : E → X → Bool) :=
  ∃ (K : Type w) (_ : Field K) (ψ : MvPolynomial σ F →+* K) (n : ℕ),
    H ≤ essential l r (ψ ∘ T) ∧ Fits (ψ ∘ T) (sample l r draw) n ∧
    (n:ℝ) < c * essential l r (ψ ∘ T)

omit [Fintype E] [Fintype σ] in
theorem lift_failure {A : ℕ → ℕ} (cy : Stability.{w} A I X) (l r : E → I)
    (C : ℕ) (compare : ∀ (K : Type w) [Field K] [Finite K], ∀ (U : (I → X) → K) (n : ℕ),
      BoxBound l r U n → Completes l r U (C*n))
    (T : (I → X) → MvPolynomial σ F) {H c : ℝ} (hc : 0 ≤ c) (draw : E → X → Bool)
    {L : ℕ} (hL : 1 ≤ L) (loss : C * ((Fintype.card I - 1) * A (Fintype.card I)) ≤ L)
    (fail : AllFailure.{w} l r T H (c / L) draw) :
    SamplingFailure.{w} l r T (H / L) c draw := by
  obtain ⟨K,_,ψ,n,hs,fit,short⟩ := fail
  let U := ψ ∘ T
  have hl : 0 < (L:ℝ) := by exact_mod_cast hL
  have use (V : ℕ) (le : essential l r U ≤ L * V) :
      H / L ≤ V ∧ (n:ℝ) < c * V := by
    have e : (essential l r U:ℝ) / L ≤ V := by
      rw [div_le_iff₀ hl,mul_comm]; exact_mod_cast le
    refine ⟨(div_le_div_of_nonneg_right hs hl.le).trans e,short.trans_le ?_⟩
    rw [div_mul_eq_mul_div,mul_div_assoc]
    exact mul_le_mul_of_nonneg_left e hc
  rcases finite_or_infinite K with fin|inf
  · let φ := (toLine K).comp ψ
    let V := essential l r (φ ∘ T)
    have bound : essential l r U ≤ L * V := by
      have box := (essential_spec l r (φ ∘ T)).boxBound
      apply le_trans (compare K U (((Fintype.card I-1)*A (Fintype.card I))*V)
        (fun B hB => Fits.stable cy (T := U) (box B hB))).bound
      rw [← mul_assoc]; exact Nat.mul_le_mul_right _ loss
    obtain ⟨a,b⟩ := use V bound
    obtain ⟨W,hw,eq⟩ := fit
    exact ⟨Line K,inferInstance,infiniteLine K,φ,n,a,
      ⟨_,hw.map (toLine K),fun x hx => congrArg (toLine K) (eq x hx)⟩,b⟩
  · obtain ⟨a,b⟩ := use _ (Nat.le_mul_of_pos_left _ hL)
    exact ⟨K,inferInstance,inf,ψ,n,a,fit,b⟩

/-- Transfer lemma. The scalar-extension cost is used only for fully
specified padded boxes; the short presentation on the sampled box is
extended in the other direction for free. -/
theorem transfer {A : ℕ → ℕ} (cy : Stability.{w} A I X) (l r : E → I)
    (ne : ∀ e, l e ≠ r e) (inj : Function.Injective (fun e => (l e,r e)))
    (C : ℕ) (compare : ∀ (K : Type w) [Field K] [Finite K], ∀ (U : (I → X) → K) (n : ℕ),
      BoxBound l r U n → Completes l r U (C*n))
    (T : (I → X) → MvPolynomial σ F) (b : ℕ) (hd : ∀ x, (T x).totalDegree ≤ b)
    (L : ℕ) (hL : 1 ≤ L) (loss : C * ((Fintype.card I - 1) * A (Fintype.card I)) ≤ L)
    (H : ℝ) (hH : (L:ℝ) * cutoff b (Fintype.card I) * ((Fintype.card σ:ℝ)+1) ≤ H) :
    Rare (AllFailure.{w} l r T H (fraction b (Fintype.card I) / L))
      (exp (-(fraction b (Fintype.card I) / L * H))) := by
  have hl : 0 < (L:ℝ) := by exact_mod_cast hL
  have h : cutoff b (Fintype.card I) * ((Fintype.card σ:ℝ)+1) ≤ H / L := by
    rw [le_div_iff₀ hl,mul_comm,← mul_assoc]; exact hH
  apply (sampling_infinite.{w} l r ne inj T b hd _ h).mono
  · exact fun draw => lift_failure cy l r C compare T (fraction_pos _ _).le draw hL loss
  · rw [div_mul_eq_mul_div,mul_div_assoc]

end PartitionRank
end
