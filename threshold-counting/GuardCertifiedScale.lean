module
public import GuardCertifiedWidth

@[expose] public section
namespace ThresholdCounting.Gcost.CertifiedRows
open Finset ProjectionGuard ProjectionGuard.GuardPanel ProductPanel
open scoped Classical
noncomputable section

variable {I J K : Type} (L E : I → J → ℚ) (θ : I → ℚ) (β : K → I → ℚ) (τ : K → ℚ)
    (M U : I → ℕ) (N V : K → ℕ)

/-- Row multipliers preserve the entire independent-set system, not just
    the rank. This matters for the finer base involving A and B-star. -/
lemma independent (h : ∀ i, 0 < M i) (s : Finset I) :
    LinearIndependent ℝ (fun i : s => realRows (scale L M) i) ↔
      LinearIndependent ℝ (fun i : s => realRows L i) := by
  let w : s → ℝˣ := fun i => Units.mk0 (M i : ℝ) (by exact_mod_cast (h i).ne')
  have eq : (fun i : s => realRows (scale L M) i) = w • (fun i : s => realRows L i) := by
    funext i j
    change ((↑(M i) * L i j : ℚ) : ℝ) = (M i : ℝ) * ↑(L i j)
    simp
  rw [eq]
  exact LinearIndependent.units_smul_iff _ w

def termEquiv (h : ∀ i, 0 < M i) : Term (realRows (scale L M)) ≃ Term (realRows L) where
  toFun z := ⟨⟨z.1.val,(independent L M h _).mp z.1.property⟩,z.2⟩
  invFun z := ⟨⟨z.1.val,(independent L M h _).mpr z.1.property⟩,z.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

variable [Fintype J]

lemma sparse {d : ℕ} (hd : ∀ i, (rowSupport (realRows E) i).card ≤ d) (i : I) :
    (rowSupport (realRows (scale E M)) i).card ≤ d := by
  refine (card_le_card ?_).trans (hd i)
  intro j hj
  simp only [rowSupport,mem_filter,mem_univ,true_and] at hj ⊢
  intro hz
  apply hj
  simp only [realRows,scale,Rat.cast_mul]
  exact mul_eq_zero_of_right _ hz

lemma scale_test (h : ∀ i, 0 < M i) : test (scale L M) (offset θ M) = test L θ := by
  funext x i
  simp only [test,originalAnswer,ite_true]
  apply decide_eq_decide.mpr
  have pos : 0 < (M i : ℝ) := by exact_mod_cast h i
  have eq : realRows (scale L M) i ⬝ᵥ bitVector x = (M i : ℝ) * (realRows L i ⬝ᵥ bitVector x) := by
    simp only [dotProduct,realRows,scale,Rat.cast_mul,Rat.cast_natCast,mul_sum,mul_assoc]
  rw [eq]
  change ((↑(M i) * θ i : ℚ) : ℝ) ≤ _ ↔ _
  rw [Rat.cast_mul,Rat.cast_natCast,mul_le_mul_iff_right₀ pos]
  rfl

variable [Fintype I] [Fintype K]

omit [Fintype K] [Fintype J] in
lemma terms (h : ∀ i, 0 < M i) : termsA (scale L M) = termsA L :=
  Fintype.card_congr (termEquiv L M h)

abbrev certifiedStar := star (realRows L) (fun i => extraBits (U i)) (fun k => extraBits (V k))

lemma star_le (hb : Valid (L+E) θ M U) (ht : Valid β τ N V) :
    widthStar (scale L M) (scale E M) (offset θ M) (scale β N) (offset τ N) ≤
      certifiedStar L U V ^ 2 := by
  unfold widthStar certifiedStar GuardPanel.star
  rw [scale_add, mul_pow]
  refine Nat.mul_le_mul ?_ ?_
  · rw [← prod_pow]
    exact prod_le_prod fun k _ => width_square β τ N V ht k
  · refine Finset.sup_le fun s _ => ?_
    let t : IndependentSet (realRows L) := ⟨s.val,(independent L M hb.pos s.val).mp s.property⟩
    have le := le_sup (f:=fun z : IndependentSet (realRows L) =>
      ∏ i ∈ z.val, (extraBits (U i)+2)) (mem_univ t)
    refine le_trans ?_ (Nat.pow_le_pow_left le 2)
    rw [← prod_pow]
    exact prod_le_prod fun i _ => width_square (L+E) θ M U hb i

end
end ThresholdCounting.Gcost.CertifiedRows
