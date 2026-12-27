module

public import RankThreshold
public import RankPencil

@[expose] public section
noncomputable section
namespace PartitionRank
open Classical Finset GraphWitness Coins

variable {I E X F : Type*} [Field F] [Fintype I] [Nontrivial I] [Fintype E] [Fintype X]

def maximumLoss (b d : ℕ) := 1 + ∑ m ∈ range (d*d+1), threshold b m d

def linearLoss (d : ℕ) := maximumLoss 0 d * (d*d+1)

theorem maximumLoss_pos (b d : ℕ) : 0 < maximumLoss b d := Nat.add_pos_left (by decide) _

theorem threshold_le {m d : ℕ} (b : ℕ) (hm : m ≤ d*d) :
    threshold b m d ≤ maximumLoss b d := by
  apply le_trans _ (Nat.le_add_left _ 1)
  exact single_le_sum (f := fun m => threshold b m d) (fun _ _ => Nat.zero_le _)
    (mem_range.mpr (Nat.lt_succ_of_le hm))

theorem Coins.Rare.escape {Ω : Type*} [Fintype Ω] [Nonempty Ω] {p : Ω → Prop} {δ : ℝ}
    (hp : Rare p δ) (small : δ < 1) : ∃ c, ¬ p c := by
  by_contra! all
  have pos : 0 < (Fintype.card Ω : ℝ) := by exact_mod_cast Fintype.card_pos (α := Ω)
  have h : (Fintype.card Ω : ℝ) ≤ δ * Fintype.card Ω := by simpa [Rare,bit,all] using hp
  exact (not_lt_of_ge h) (mul_lt_of_lt_one_left pos small)

theorem comparison [Infinite F] (l r : E → I) (ne : ∀ e, l e ≠ r e)
    (card : Fintype.card E ≤ Fintype.card I * Fintype.card I)
    (T : (I → X) → F) (s : ℕ) (h : BoxBound l r T s) :
    Completes l r T (linearLoss (Fintype.card I) * s) := by
  by_cases hs : s = 0
  · subst s; rw [Nat.mul_zero]; exact h.zero
  let d := Fintype.card I
  let n := (d*d+1)*s
  have sn : s ≤ n := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
  have hn : Fintype.card Empty + 1 ≤ n := by simp; omega
  let U (x : I → X) := MvPolynomial.C (σ := Empty) (T x)
  have hd (x) : (U x).totalDegree ≤ 0 := by simp [U]
  have rare := one_threshold l r ne U 0 n _ hd hn rfl
  have small : (Fintype.card E : ℝ) * Real.exp (-(n:ℝ)) < 1 := by
    rw [Real.exp_neg,← div_eq_mul_inv,div_lt_one (Real.exp_pos _)]
    have lt : Fintype.card E < n := lt_of_lt_of_le (Nat.lt_succ_of_le card)
      (Nat.le_mul_of_pos_right _ (by omega))
    have hh : (Fintype.card E : ℝ) < n := by exact_mod_cast lt
    linarith [Real.add_one_le_exp (n:ℝ)]
  obtain ⟨c,hc⟩ := rare.escape small
  have fit : Fits T (sample l r c) n := by
    obtain ⟨V,hv,eq⟩ := h _ (sample_admissible l r c)
    exact ⟨_,hv.mono sn,eq⟩
  have comp : Completes l r T (threshold 0 (Fintype.card E) d * n) := by
    by_contra bad
    have eq : MvPolynomial.eval (0 : Empty → F) ∘ U = T := by ext; simp [U]
    exact hc ⟨F,inferInstance,inferInstance,MvPolynomial.eval 0,eq.symm ▸ fit,eq.symm ▸ bad⟩
  unfold linearLoss
  rw [Nat.mul_assoc]
  exact comp.mono (Nat.mul_le_mul_right _ (threshold_le 0 card))

/-- The constant has no dependence on labels, graph or field. Arbitrary
orientations of simple graphs (even both orientations together) fit. -/
theorem karam_infinite [Infinite F] (l r : E → I) (ne : ∀ e, l e ≠ r e)
    (inj : Function.Injective (fun e => (l e,r e))) (T : (I → X) → F) :
    disjoint l r T ≤ essential l r T ∧
    essential l r T ≤ linearLoss (Fintype.card I) * disjoint l r T := by
  have card := Fintype.card_le_of_injective _ inj
  rw [Fintype.card_prod] at card
  exact ⟨disjoint_le_essential l r T,(comparison l r ne card T _ (disjoint_spec l r T)).bound⟩

/-- A generic bound on each box suffices; there is no rational selection
assumption across boxes. The moving factors are linear in the parameters. -/
theorem fixed_of_generic_boxes [Infinite F] {σ : Type*} [Fintype σ]
    (l r : E → I) (ne : ∀ e, l e ≠ r e)
    (inj : Function.Injective (fun e => (l e,r e))) (T : σ → (I → X) → F) (n : ℕ)
    (h : BoxBound l r (fun x => algebraMap (MvPolynomial σ F) (RatFamily σ F)
      (pencil T x)) n) :
    Fixed l r T (2 * (linearLoss (Fintype.card I) * n)) := by
  have card := Fintype.card_le_of_injective _ inj
  rw [Fintype.card_prod] at card
  let φ := (algebraMap (MvPolynomial σ F) (RatFamily σ F)).comp MvPolynomial.C
  let : Infinite (RatFamily σ F) := Infinite.of_injective φ φ.injective
  exact fixed_of_generic_completion T (comparison l r ne card _ n h)

end PartitionRank
end
