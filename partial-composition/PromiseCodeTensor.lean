module

public import PromiseCodeGram
public import PromiseCodeComposition

@[expose] public section
noncomputable section
namespace PartialComposition.Unbounded.PromiseCode
open Finset
open scoped Classical

variable {A I : Type} [Fintype A] [Fintype I] [Nonempty I]

def power (r : ℕ) (u : I → ℝ) (x : Fin r → I) := ∏ i, u (x i)

omit [Nonempty I] in
theorem power_corr (r : ℕ) (u v : I → ℝ) :
    corr (power r u) (power r v) = corr u v ^ r := by
  unfold corr power
  simp only [← prod_mul_distrib]
  rw [← Fintype.prod_sum (κ:=fun _ : Fin r => I) (fun _ i => u i * v i)]
  simp [div_pow]

lemma unit_square (t : I → ℝ) (unit : ∀ i, |t i| ≤ 1) : corr t t ≤ 1 := by
  rw [corr,div_le_iff₀ (by positivity),one_mul]
  calc
    _ ≤ ∑ _i : I, (1:ℝ) := by
      apply sum_le_sum
      intro i _
      rw [← sq,← sq_abs]
      exact pow_le_one₀ (abs_nonneg _) (unit i)
    _ = _ := by simp

/-- Small correlations become a row-sum bound after tensoring. Nothing
about independence of the legal blocks is assumed. -/
theorem tensor (c : A → Cube I) {δ : ℝ} {r : ℕ} (dn : 0 ≤ δ)
    (coh : ∀ a b, a ≠ b → |corr (word c a) (word c b)| ≤ δ)
    (paid : Fintype.card A * δ^r ≤ 1) (t : I → ℝ) (unit : ∀ i, |t i| ≤ 1) :
    ∑ a, |corr (word c a) t|^(2*r) ≤ 2 := by
  let V := fun a => power r (word c a)
  have norm : corr (power r t) (power r t) ≤ 1 := by
    rw [power_corr]
    apply pow_le_one₀ _ (unit_square t unit)
    exact div_nonneg (sum_nonneg fun i _ => mul_self_nonneg _) (Nat.cast_nonneg _)
  have row (a : A) : ∑ b, |corr (V a) (V b)| ≤ 2 := by
    unfold V
    rw [← sum_erase_add _ _ (mem_univ a),power_corr,diagonal,one_pow,abs_one]
    have rest : ∑ b ∈ univ.erase a, |corr (power r (word c a)) (power r (word c b))| ≤ 1 := by
      calc
        _ ≤ ∑ _b ∈ univ.erase a, δ^r := by
          apply sum_le_sum
          intro b hb
          rw [power_corr,abs_pow]
          exact pow_le_pow_left₀ (abs_nonneg _) (coh a b (Ne.symm (mem_erase.mp hb).1)) _
        _ ≤ ∑ _b : A, δ^r := sum_le_univ_sum_of_nonneg fun _ => pow_nonneg dn _
        _ ≤ _ := by simpa only [sum_const,card_univ,nsmul_eq_mul] using paid
    linarith only [rest]
  apply le_trans _ (bessel V (power r t) norm row)
  apply sum_le_sum
  intro a _
  unfold V
  rw [power_corr,pow_mul,sq_abs,← pow_mul,← pow_mul,Nat.mul_comm r 2]

theorem code_bound (c : A → Cube I) (label : A → Bool) {γ K δ : ℝ} {r L : ℕ} (G : Gate γ r L K)
    (coh : ∀ a b, a ≠ b → |corr (word c a) (word c b)| ≤ δ)
    (dn : 0 ≤ δ) (small : δ*K*2 ≤ 1/6) (paid : Fintype.card A * δ^r ≤ 1)
    {B : Type} [Fintype B] {g : Promise (Cube B)} (t : Score g γ) :
    udeg (blocks fun _ : I => B) (composition (outer c label) (fun _ => g)) (1/3) ≤
      Fintype.card B + L :=
  compose c label G coh dn small (tensor c dn coh paid) t

end PartialComposition.Unbounded.PromiseCode
