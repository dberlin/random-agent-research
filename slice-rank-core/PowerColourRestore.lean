module

public import PowerColourStep

/-! A single recursive call suffices. The restoration estimate includes
both the correction slices and all missing positions. -/
@[expose] public section
noncomputable section
namespace SliceCore.TensorTransport.Power
open Classical Finset Module PivotSchedule

variable {I K L F : Type} [Fintype I] [Nonempty I] [Fintype K] [Field F] {X : I → Type}
  [∀ i, Fintype (X i)] {R : I → I → Prop} {a : ℝ} {m Δ : ℕ}

def stepFactor (a : ℝ) (d χ m Δ : ℕ) :=
  2*(m : ℝ)*(8*a^2*(2*d : ℝ)^(1+1/a)*χ) + (Δ+1 : ℝ)*pivotFactor (1+1/a) d

private theorem charge {A : ℝ} {d χ n : ℕ} (hA : 0 ≤ A)
    (hp : (n : ℝ) ≤ pivotFactor (1+1/a) d*A) :
    ((2*m*⌊8*a^2*(2*d : ℝ)^(1+1/a)*χ*A⌋₊+(Δ+1)*n : ℕ) : ℝ) ≤ stepFactor a d χ m Δ*A := by
  push_cast
  have bound := Nat.floor_le (by positivity : 0 ≤ 8*a^2*(2*d : ℝ)^(1+1/a)*χ*A)
  refine (add_le_add (mul_le_mul_of_nonneg_left bound (by positivity : 0 ≤ 2*(m : ℝ)))
    (mul_le_mul_of_nonneg_left hp (by positivity : 0 ≤ (Δ : ℝ)+1))).trans_eq ?_
  unfold stepFactor; ring

/-- The recursive table and the inclusions of its alphabets are chosen
before any recursive completion. The predicate is not tied to any one box. -/
theorem recursive_step (ha : 1 ≤ a) (symm : ∀ {i j}, R i j → R j i) (irr : ∀ i, ¬ R i i)
    (c : I → K) (proper : ∀ i j, R i j → c i ≠ c j)
    (label : ∀ i, X i → L) (inj : ∀ i, Function.Injective (label i))
    (edges : (∑ j, #{i | R i j}) = 2*m) (deg : ∀ j, #{i | R i j} ≤ Δ)
    (T : (∀ i, X i) → F) :
    let s := 1+1/a
    let A := testMaximum s R label T
    ∃ (N : ∀ i, Finset (X i)) (U : (∀ i, N i) → F),
      testMaximum s R (fun i (x : N i) => label i x.val) U ≤ A/2 ∧
      ∀ (valid : (∀ i, X i) → Prop) (V : (∀ i, N i) → F),
        (∀ x : ∀ i, N i, valid (fun i => (x i).val) → V x = U x) →
        ∃ W : (∀ i, X i) → F, (∀ x, valid x → W x = T x) ∧
          (Rect.rank W : ℝ) ≤ Rect.rank V + stepFactor a (Fintype.card I) (Fintype.card K) m Δ*A := by
  obtain ⟨C,H,p,_,small,hp,half⟩ := colour_step (R:=R) ha symm irr c proper label T
  refine ⟨p.finalSide,p.residual T,half,fun valid V agree => ?_⟩
  obtain ⟨W,good,cost⟩ := p.complete inj edges deg small T valid V agree
  have hs : 1 < 1+1/a := lt_add_of_pos_right _ (one_div_pos.mpr (by linarith))
  have price := charge (χ:=Fintype.card K) (m:=m) (Δ:=Δ) (maximum_nonneg hs R label T) hp
  refine ⟨W,good,(Nat.cast_le.mpr cost).trans ?_⟩
  rw [Nat.cast_add]
  exact add_le_add_right price _

theorem stepFactor_bound (ha : 1 ≤ a) {d χ : ℕ} (hd : 0 < d) (hc : 0 < χ) (m Δ : ℕ) :
    let s := 1+1/a
    2*stepFactor a d χ m Δ ≤ (32*a^2*(2*d : ℝ)^s*m + 2*(Δ+1 : ℝ)*(4*d : ℝ)^s)*χ := by
  have hs : 1 < 1+1/a := lt_add_of_pos_right _ (one_div_pos.mpr (by linarith))
  have hχ : 1 ≤ (χ : ℝ) := by exact_mod_cast (show 1 ≤ χ from hc)
  have le := (pivotFactor_le hs hd).trans (le_mul_of_one_le_right (by positivity) hχ)
  dsimp only [stepFactor]
  linarith only [mul_le_mul_of_nonneg_left le (by positivity : 0 ≤ (Δ : ℝ)+1)]

theorem stepFactor_quadratic (d χ m Δ : ℕ) :
    2*stepFactor 1 d χ m Δ = 128*(d : ℝ)^2*m*χ+4*(Δ+1 : ℝ)*d^2 := by
  rw [stepFactor,div_one,show (1 : ℝ)+1 = 2 by norm_num,Real.rpow_two,pivotFactor_two]
  ring

#check recursive_step
#print axioms recursive_step
#check stepFactor_bound
#print axioms stepFactor_bound
#check stepFactor_quadratic
#print axioms stepFactor_quadratic
end SliceCore.TensorTransport.Power
