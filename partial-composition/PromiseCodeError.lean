module

public import PromiseCodeScores

@[expose] public section
noncomputable section
namespace PartialComposition.Unbounded.PromiseCode
open Finset
open scoped Classical

variable {A I : Type} [Fintype A] [Fintype I] [Nonempty I]

/-- The degree is a substitution cost. The growth constant K is not charged
as degree; the code is chosen only after this finite constant is known. -/
structure Gate (γ : ℝ) (r L : ℕ) (K : ℝ) where
  eval : ℝ → ℝ
  pos : 0 ≤ K
  degree : ∀ {J X : Type} {x : J → X → ℝ} {t : X → ℝ},
    Deg x 1 t → Deg x L (fun z => eval (t z))
  near : ∀ v, γ ≤ v → v ≤ 1 → |eval v - 1| ≤ 1/6
  decay : ∀ v, |v| ≤ 1 → |eval v| ≤ K * |v|^(2*r)

variable {γ K δ : ℝ} {r L : ℕ}

def test (c : A → Cube I) (label : A → Bool) (G : Gate γ r L K) (z t : I → ℝ) :=
  ∑ a, sgn (label a) * (corr (word c a) z * G.eval (corr (word c a) t))

/-- The exact block score costs its full degree even though only its value
on legal inputs is used. Off the outer promise there is no global bound. -/
theorem error {c : A → Cube I} (label : A → Bool) (G : Gate γ r L K)
    (coh : ∀ a b, a ≠ b → |corr (word c a) (word c b)| ≤ δ)
    (dn : 0 ≤ δ) (small : δ*K*2 ≤ 1/6) (a : A) (t : I → ℝ)
    (unit : ∀ i, |t i| ≤ 1) (align : ∀ i, γ ≤ word c a i * t i)
    (energy : ∑ b, |corr (word c b) t|^(2*r) ≤ 2) :
    |test c label G (word c a) t - sgn (label a)| ≤ 1/3 := by
  let u := fun b => sgn (label b) * (corr (word c b) (word c a) * G.eval (corr (word c b) t))
  have hit : |u a - sgn (label a)| ≤ 1/6 := by
    unfold u
    rw [diagonal,one_mul,← mul_sub_one,abs_mul,abs_sgn,one_mul]
    exact G.near _ (margin a align) (le_trans (le_abs_self _) (range a unit))
  have rest : |∑ b ∈ univ.erase a, u b| ≤ 1/6 := by
    apply (abs_sum_le_sum_abs ..).trans
    calc
      _ ≤ ∑ b ∈ univ.erase a, δ*K * |corr (word c b) t|^(2*r) := by
        apply sum_le_sum
        intro b hb
        unfold u
        rw [abs_mul,abs_sgn,one_mul,abs_mul,mul_assoc]
        exact mul_le_mul (coh b a (mem_erase.mp hb).1)
          (G.decay _ (range b unit)) (abs_nonneg _) dn
      _ ≤ ∑ b, δ*K * |corr (word c b) t|^(2*r) :=
        sum_le_univ_sum_of_nonneg fun _ => mul_nonneg (mul_nonneg dn G.pos) (by positivity)
      _ ≤ _ := by
        rw [← mul_sum]
        exact (mul_le_mul_of_nonneg_left energy (mul_nonneg dn G.pos)).trans small
  change |(∑ b, u b) - sgn (label a)| ≤ _
  rw [← sum_erase_add _ u (mem_univ a),add_sub_assoc]
  exact (abs_add_le ..).trans ((add_le_add rest hit).trans (by norm_num))

end PartialComposition.Unbounded.PromiseCode
