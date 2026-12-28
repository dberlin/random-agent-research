module

public import PowerColourRestore

/-! Termination by an external dyadic bound: a recursive call can change all
alphabets, but neither the axes nor the graph. -/
@[expose] public section
noncomputable section
namespace SliceCore.TensorTransport.Power
open Classical Finset

variable {I K L F : Type} {X : I → Type}

def Valid (R : I → I → Prop) (label : ∀ i, X i → L) (x : ∀ i, X i) : Prop :=
  ∀ i j, R i j → label i (x i) ≠ label j (x j)

variable [Fintype I] [Nonempty I] [Field F] [∀ i, Fintype (X i)]

theorem zero_rank : Rect.rank (0 : (∀ i, X i) → F) = 0 := by
  apply Nat.eq_zero_of_le_zero
  exact (Rect.has_rank _).2 0 ⟨⟨Fin.elim0, fun _ _ => 0, fun _ _ => 0,
    fun _ _ _ _ => rfl, fun x => by simp⟩⟩

variable [Fintype K] {R : I → I → Prop} {a : ℝ} {m Δ : ℕ}

private theorem dyadic (ha : 1 ≤ a) (symm : ∀ {i j}, R i j → R j i) (irr : ∀ i, ¬ R i i)
    (c : I → K) (proper : ∀ i j, R i j → c i ≠ c j)
    (edges : (∑ j, #{i | R i j}) = 2*m) (deg : ∀ j, #{i | R i j} ≤ Δ)
    (n : ℕ) (label : ∀ i, X i → L) (inj : ∀ i, Function.Injective (label i))
    (T : (∀ i, X i) → F)
    (small : (Fintype.card I : ℝ)^((1+1/a)-1)*testMaximum (1+1/a) R label T < 2^n) :
    ∃ W : (∀ i, X i) → F, (∀ x, Valid R label x → W x = T x) ∧
      (Rect.rank W : ℝ) ≤ 2*stepFactor a (Fintype.card I) (Fintype.card K) m Δ *
        testMaximum (1+1/a) R label T := by
  have hs : 1 < 1+1/a := lt_add_of_pos_right _ (one_div_pos.mpr (by linarith))
  induction n generalizing X with
  | zero =>
    rw [pow_zero] at small
    have hz := le_antisymm (le_of_not_gt fun hp => small.not_ge (maximum_floor hs T hp))
      (maximum_nonneg hs R label T)
    refine ⟨0,fun x hx => (maximum_zero_agree hs T hz x hx).symm,?_⟩
    rw [zero_rank,hz,mul_zero,Nat.cast_zero]
  | succ n ih =>
    obtain ⟨N,U,half,restore⟩ := recursive_step (R:=R) ha symm irr c proper label inj edges deg T
    let nextLabel := fun i (x : N i) => label i x.val
    have nextInj : ∀ i, Function.Injective (nextLabel i) := fun i =>
      (inj i).comp Subtype.val_injective
    have bound : (Fintype.card I : ℝ)^((1+1/a)-1)*testMaximum (1+1/a) R nextLabel U < 2^n := by
      refine (mul_le_mul_of_nonneg_left half (by positivity)).trans_lt ?_
      rw [← mul_div_assoc,div_lt_iff₀ (by norm_num : (0 : ℝ) < 2),← pow_succ]
      exact small
    obtain ⟨V,agree,hV⟩ := ih nextLabel nextInj U bound
    obtain ⟨W,good,hW⟩ := restore (Valid R label) V agree
    have ht : 0 < threshold (1+1/a) (Fintype.card I) := div_pos (allowance_pos hs) (by positivity)
    have nn : 0 ≤ stepFactor a (Fintype.card I) (Fintype.card K) m Δ := by
      unfold stepFactor pivotFactor
      positivity
    have price := mul_le_mul_of_nonneg_left half (mul_nonneg zero_le_two nn)
    refine ⟨W,good,hW.trans ?_⟩
    linarith only [hV.trans price]

/-- One table realizes the agreement simultaneously on all valid tuples.
The rank charge includes the entire tail of the halving sequence. -/
theorem recursive_completion (ha : 1 ≤ a) (symm : ∀ {i j}, R i j → R j i) (irr : ∀ i, ¬ R i i)
    (c : I → K) (proper : ∀ i j, R i j → c i ≠ c j)
    (label : ∀ i, X i → L) (inj : ∀ i, Function.Injective (label i))
    (edges : (∑ j, #{i | R i j}) = 2*m) (deg : ∀ j, #{i | R i j} ≤ Δ)
    (T : (∀ i, X i) → F) :
    ∃ W : (∀ i, X i) → F, (∀ x, Valid R label x → W x = T x) ∧
      (Rect.rank W : ℝ) ≤ 2*stepFactor a (Fintype.card I) (Fintype.card K) m Δ *
        testMaximum (1+1/a) R label T := by
  obtain ⟨n,small⟩ := pow_unbounded_of_one_lt
    ((Fintype.card I : ℝ)^((1+1/a)-1)*testMaximum (1+1/a) R label T) (by norm_num : (1 : ℝ) < 2)
  exact dyadic (R:=R) ha symm irr c proper edges deg n label inj T small

#check zero_rank
#print axioms zero_rank
#check recursive_completion
#print axioms recursive_completion
end SliceCore.TensorTransport.Power
