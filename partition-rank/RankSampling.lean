module

public import RankKaram
public import RankTail

@[expose] public section
noncomputable section
namespace PartitionRank
open Classical Coins GraphWitness Real

universe w
variable {I E X F σ : Type*} [Field F] [Fintype E] [Fintype I] [Nontrivial I]
  [Fintype X] [Fintype σ]

def fraction (b d : ℕ) : ℝ := 1 / (8 * (maximumLoss b d : ℝ))

def cutoff (b d : ℕ) : ℝ := (8 * (maximumLoss b d : ℝ)) * (2 * ((d*d:ℕ):ℝ) + 1)

theorem fraction_pos (b d : ℕ) : 0 < fraction b d := by
  have h := maximumLoss_pos b d
  unfold fraction; positivity

theorem cutoff_pos (b d : ℕ) : 0 < cutoff b d := by
  have h := maximumLoss_pos b d
  unfold cutoff; positivity

/-- The bad event has a witness consisting of an evaluation and a short
presentation on the one sampled box, measured against the essential minimum. -/
def SamplingFailure (l r : E → I) (T : (I → X) → MvPolynomial σ F)
    (H c : ℝ) (draw : E → X → Bool) :=
  ∃ (K : Type w) (_ : Field K) (_ : Infinite K) (ψ : MvPolynomial σ F →+* K) (n : ℕ),
    H ≤ essential l r (ψ ∘ T) ∧ Fits (ψ ∘ T) (sample l r draw) n ∧
    (n:ℝ) < c * essential l r (ψ ∘ T)

private theorem thresholds {d b t : ℕ} {H : ℝ} (hH : cutoff b d * ((t:ℝ)+1) ≤ H) :
    ∃ a : ℕ, t+1 ≤ a ∧ 2 * ((d*d:ℕ):ℝ) * exp (-(a:ℝ)) ≤ exp (-(fraction b d * H)) ∧
    ∀ s n : ℕ, H ≤ (s:ℝ) → (n:ℝ) < fraction b d * s → maximumLoss b d * max a n < s := by
  let P := maximumLoss b d
  let M : ℝ := ((d*d:ℕ):ℝ)
  let y := fraction b d * H
  have hp : 0 < (P:ℝ) := by exact_mod_cast maximumLoss_pos b d
  have hm : 0 ≤ M := Nat.cast_nonneg _
  have base : (2*M+1)*((t:ℝ)+1) ≤ y := by
    unfold y fraction
    rw [one_div,inv_mul_eq_div,le_div_iff₀ (by positivity : 0 < 8*(P:ℝ))]
    change 8 * (P:ℝ) * (2*M+1) * ((t:ℝ)+1) ≤ H at hH
    linarith
  have hy : 2*M+1 ≤ y := (le_mul_of_one_le_right (by positivity)
    (show 1 ≤ (t:ℝ)+1 by simp)).trans base
  have ht : (t:ℝ)+1 ≤ y := (le_mul_of_one_le_left (by positivity)
    (show 1 ≤ 2*M+1 by linarith)).trans base
  obtain ⟨a,ha,ub,tail⟩ := choose_start y M (t+1) hm hy ht
  refine ⟨a,by exact_mod_cast ha,tail,?_⟩
  intro s n hs hn
  let v := fraction b d * s
  have le : y ≤ v := mul_le_mul_of_nonneg_left hs (fraction_pos b d).le
  have hv : (1:ℝ) ≤ v := by linarith
  have lt : ((max a n:ℕ):ℝ) < 8*v := by
    rw [Nat.cast_max, max_lt_iff]
    change (n:ℝ) < v at hn
    constructor <;> linarith
  have eq : (P:ℝ) * (8*v) = s := by
    change (P:ℝ) * (8 * (1 / (8 * (P:ℝ)) * s)) = _
    field_simp
  have h := (mul_lt_mul_of_pos_left lt hp).trans_eq eq
  exact_mod_cast h

/-- One random graph box, all extension evaluations and all rank scales.
Only the polynomial degree and order enter the two positive constants. -/
theorem sampling_infinite (l r : E → I) (ne : ∀ e, l e ≠ r e)
    (inj : Function.Injective (fun e => (l e,r e))) (T : (I → X) → MvPolynomial σ F)
    (b : ℕ) (hd : ∀ x, (T x).totalDegree ≤ b) (H : ℝ)
    (hH : cutoff b (Fintype.card I) * ((Fintype.card σ:ℝ)+1) ≤ H) :
    Rare (SamplingFailure.{w} l r T H (fraction b (Fintype.card I)))
      (exp (-(fraction b (Fintype.card I) * H))) := by
  let d := Fintype.card I
  let M := d*d
  have card : Fintype.card E ≤ M := (Fintype.card_le_of_injective _ inj).trans_eq
    (Fintype.card_prod _ _)
  let P (n : ℕ) := Miss.{w} l r T n (threshold b (Fintype.card E) d * n)
  obtain ⟨a,ha,tailbound,low⟩ := thresholds hH
  have bound (n : ℕ) (hn : a ≤ n) : Rare (P n) ((M:ℝ)*exp (-(n:ℝ))) := by
    apply (one_threshold.{w} l r ne T b n _ hd (ha.trans hn) rfl).mono (fun _ h => h)
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast card) (exp_pos _).le
  apply (Coins.tail P _ (Nat.cast_nonneg M) a bound).mono _ tailbound
  rintro draw ⟨K,_,_,ψ,n,hs,⟨V,hv,eq⟩,hn⟩
  refine ⟨max a n,le_max_left _ _,K,inferInstance,inferInstance,ψ,
    ⟨_,hv.mono (le_max_right _ _),eq⟩,?_⟩
  intro h
  exact (not_lt_of_ge (h.bound.trans (Nat.mul_le_mul_right _ (threshold_le b card))))
    (low _ _ hs hn)

end PartitionRank
end
