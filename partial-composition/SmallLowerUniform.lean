module
public import SmallLowerScale
public import SmallEstimates

@[expose] public section
noncomputable section
namespace PartialComposition.SmallError
open Finset Spectral Round
open scoped Classical

variable {ι : Type} [Fintype ι] {J : ι → Type} [∀ i, Fintype (J i)]
  {g : (i : ι) → Promise (Cube (J i))} {f : Promise (Cube ι)}
  {r n D k j : ℕ} {ε : ℝ}

/-- Cost of keeping the exact legal error; fixed before the functions and ε. -/
def overhead (k : ℕ) := 6 * (16384 * 2^(3*k)) * 3^12

theorem at_precision (m : ℕ) (hε : 0 < ε) (he : ε ≤ 1/3)
    (fit : digits ε ≤ k * cost (ordinary ι) f ε) (inner : ∀ i, m ≤ bdeg (g i)) :
    cost (ordinary ι) f ε * m ≤ overhead k * cost (blocks J) (composition f g) ε := by
  by_cases zero : m = 0
  · simp [zero]
  let r := (m-1)/3^12 + 1
  have pos : 0 < r := by unfold r; omega
  have enabled : 3^12*(r-1) < m := by unfold r; norm_num; omega
  have hi : m ≤ r*3^12 := by unfold r; norm_num; omega
  let P : System g r := fun i => Classical.choice
    (Spectral.pair (ordinary _) (g i) pos (enabled.trans_le (inner i)))
  obtain ⟨p,hp⟩ := SmallError.optimal (blocks J) (composition f g) hε.le
  calc
    _ ≤ cost (ordinary ι) f ε * (r*3^12) := Nat.mul_le_mul_left _ hi
    _ = cost (ordinary ι) f ε * r * 3^12 := by rw [Nat.mul_assoc]
    _ ≤ _ := by
      unfold overhead
      rw [Nat.mul_right_comm (6 * (16384 * 2^(3*k))) (3^12)]
      exact Nat.mul_le_mul_right _ (all_scales P hp hε he fit)

lemma precision {A : ℝ} {d : ℕ} (hε : 0 < ε) (he : ε ≤ 1/3)
    (budget : Real.log (1/ε) ≤ A * d) : digits ε ≤ ⌈4*A⌉₊ * d := by
  have bound : (digits ε : ℝ) ≤ (⌈4*A⌉₊ : ℝ) * d := by
    calc
      _ ≤ 4 * Real.log (1/ε) := precision_price hε he
      _ ≤ 4 * (A*d) := mul_le_mul_of_nonneg_left budget (by norm_num)
      _ = (4*A)*d := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (Nat.le_ceil _) (Nat.cast_nonneg _)
  exact_mod_cast bound

/-- With arbitrary lower and upper bounds for the inner degrees. In particular
this statement also handles empty arity, where there is no minimum index. -/
theorem uniform_precision (K : ℕ) : ∃ C : ℕ, 0 < C ∧ ∀ (I : Type) [Fintype I] (J : I → Type)
    [∀ i,Fintype (J i)] (f : Promise (Cube I)) (g : (i : I) → Promise (Cube (J i)))
    (ε : ℝ), 0 < ε → ε ≤ 1/3 → digits ε ≤ K * cost (ordinary I) f ε →
    ∀ m : ℕ, (∀ i, m ≤ bdeg (g i)) →
    cost (ordinary I) f ε * m ≤ C * cost (blocks J) (composition f g) ε ∧
    cost (ordinary I) f ε * m ≤ C * cost (blocks J) (wildcard f g) ε ∧
    cost (blocks J) (composition f g) ε ≤ C * cost (ordinary I) f ε * univ.sup (fun i => bdeg (g i)) := by
  obtain ⟨B,hB,upper⟩ := small_composition
  let C := overhead K + B*(1+K)
  refine ⟨C,by unfold C overhead; positivity,?_⟩
  intro I inst J fin F G δ hd he hfit m inner
  have lo := (at_precision m hd he hfit inner).trans
    (Nat.mul_le_mul_right _ (show overhead K ≤ C from Nat.le_add_right _ _))
  refine ⟨lo,lo.trans (Nat.mul_le_mul_left _ (extends_le hd.le (composition_le_wildcard F G))),?_⟩
  apply (upper I J F G δ hd he).trans
  apply Nat.mul_le_mul_right
  calc
    _ ≤ B * (cost (ordinary I) F δ + K * cost (ordinary I) F δ) :=
      Nat.mul_le_mul_left _ (Nat.add_le_add_left hfit _)
    _ = B*(1+K) * cost (ordinary I) F δ := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.le_add_left _ _)

end PartialComposition.SmallError
