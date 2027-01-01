module

public import PromiseCodeHints

@[expose] public section
noncomputable section
namespace PartialComposition.Unbounded.PromiseCode
open Finset Polynomial
open scoped Classical

variable {B : Type} {g : Promise (Cube B)} {m k q r : ℕ} {η : ℝ}

variable {A I : Type} [Fintype A] [Fintype I] [Nonempty I]

/-- Suppress the false candidates by one exact score factor and by tensor
moments of the genuine inner statistic, never of the uncontrolled hints. -/
theorem decoded (H : Hints g m k q η) (c : A → Cube I) (l : A → Bool) (R : ℝ[X])
    (good : ∀ t u : ℝ, 1/(m:ℝ) ≤ t → t ≤ 1 → |u-t| ≤ η → |t^(2*r)*R.eval u-1| ≤ 1/6)
    {δ K : ℝ} (dn : 0 ≤ δ) (kn : 0 ≤ K) (small : δ*K*2 ≤ 1/6)
    (coh : ∀ a b, a ≠ b → |corr (word c a) (word c b)| ≤ δ)
    (paid : Fintype.card A * δ^r ≤ 1)
    (cap : ∀ x a, |R.eval (useHint H c x a)| ≤ K) :
    udeg (blocks fun _ : I => B) (composition (outer c l) (fun _ => g)) (1/3) ≤
      q+(2*r*k+R.natDegree) := by
  apply udeg_le
  refine ⟨decode_degree H c l r R,?_⟩
  intro x b leg
  unfold composition at leg
  split at leg
  · rename_i full
    obtain ⟨a,code,hb⟩ := legal_outer leg
    have fibre (i : I) : g (x i) = some (c a i) := by rw [code]; exact full.choose_spec i
    have eq : (fun i => H.sign (x i)) = word c a := funext fun i => (H.legal _ _ (fibre i)).1
    let t := fun i => H.score (x i)
    let v := fun y => corr (word c y) t
    let u := fun y => sgn (l y) * (corr (word c y) (word c a) *
      (v y ^ (2*r) * R.eval (useHint H c x y)))
    have unit (i : I) : |t i| ≤ 1 := (H.legal _ _ (fibre i)).2.1
    have energy : ∑ y, |v y|^(2*r) ≤ 2 := tensor c dn coh paid t unit
    have hit : |u a - sgn (l a)| ≤ 1/6 := by
      unfold u
      rw [diagonal,one_mul,← mul_sub_one,abs_mul,abs_sgn,one_mul]
      exact good _ _ (margin a (fun i => (H.legal _ _ (fibre i)).2.2.1))
        (le_trans (le_abs_self _) (range a unit)) (true_hint H c x a fibre)
    have rest : |∑ y ∈ univ.erase a, u y| ≤ 1/6 := by
      apply (abs_sum_le_sum_abs ..).trans
      calc
        _ ≤ ∑ y ∈ univ.erase a, δ*K * |v y|^(2*r) := by
          apply sum_le_sum
          intro y hy
          unfold u
          rw [abs_mul,abs_sgn,one_mul,abs_mul,abs_mul,abs_pow,mul_assoc δ,
            mul_comm K]
          exact mul_le_mul (coh y a (mem_erase.mp hy).1)
            (mul_le_mul_of_nonneg_left (cap x y) (by positivity)) (by positivity) dn
        _ ≤ ∑ y, δ*K * |v y|^(2*r) := sum_le_univ_sum_of_nonneg fun _ => by positivity
        _ ≤ _ := by
          rw [← mul_sum]
          exact (mul_le_mul_of_nonneg_left energy (mul_nonneg dn kn)).trans small
    rw [decode,eq,← hb]
    change |(∑ y, u y) - sgn (l a)| ≤ _
    rw [← sum_erase_add _ u (mem_univ a),add_sub_assoc]
    exact (abs_add_le ..).trans ((add_le_add rest hit).trans (by norm_num))
  contradiction

end PartialComposition.Unbounded.PromiseCode
