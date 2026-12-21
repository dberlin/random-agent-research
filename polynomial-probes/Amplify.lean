module

public import Wiring
public import Mathlib.Data.Nat.Log

@[expose] public section
namespace Probes
noncomputable section
open Finset
open scoped Classical BigOperators

namespace Pack
variable {X : Type} {A : Set (Table X)} {f g : Table X} {s t : ℕ}

theorem combine (h : Run A s f) (k : Run A t g) : Run A (s+t+4) (bx f g) := by
  have he : bx f g = fun x => (f x || g x) && !(f x && g x) := by
    funext x
    unfold bx
    cases f x <;> cases g x <;> rfl
  rw [he, Nat.add_assoc]
  apply h.bind
  apply (k.weaken (Set.subset_insert f A)).bind
  have hf : f ∈ insert g (insert f A) := Set.subset_insert _ _ (Set.mem_insert _ _)
  have hg : g ∈ insert g (insert f A) := Set.mem_insert _ _
  refine .step (.or hf hg) (.step (.and (Set.subset_insert _ _ hf) (Set.subset_insert _ _ hg)) ?_)
  exact .step (.not (Set.mem_insert _ _)) (.step
    (.and (Set.subset_insert _ _ (Set.subset_insert _ _ (Set.mem_insert _ _))) (Set.mem_insert _ _))
    (.output (Set.mem_insert _ _)))

private theorem walsh_bx (S : Finset X) (x y : Table X) :
    walsh S (bx x y) = walsh S x * walsh S y := by
  unfold walsh bx
  rw [← prod_mul_distrib]
  apply prod_congr rfl
  intro i _
  cases x i <;> cases y i <;> norm_num [sg]

/-- `A` contains the precomputed wires. No copy of the library is charged in a step. -/
theorem amplify {R : Type} [Fintype R] [Nonempty R] {F : R → Table X} {k : ℕ}
    (hF : ∀ r, Run A s (F r)) (hb : Biased F (1 / (2:ℝ)^k)) (hzero : (fun _ => false) ∈ A)
    (m : ℕ) : ∃ (U : Type) (_ : Fintype U) (_ : Nonempty U) (G : U → Table X),
      (∀ u, Run A ((s+4)*m) (G u)) ∧ Biased G (1 / (2:ℝ)^(k*m)) := by
  induction m with
  | zero =>
    refine ⟨Unit, inferInstance, inferInstance, fun _ _ => false, fun _ => .output hzero, ?_⟩
    intro S _
    simp [walsh, sg]
  | succ m ih =>
    obtain ⟨U, _, _, G, hg, hbg⟩ := ih
    refine ⟨R × U, inferInstance, inferInstance, fun p => bx (F p.1) (G p.2), ?_, ?_⟩
    · intro p
      exact (combine (hF p.1) (hg p.2)).mono (by rw [Nat.mul_succ]; omega)
    · intro S hS
      rw [← univ_product_univ, expect_product]
      simp only [walsh_bx]
      rw [← Fintype.expect_mul_expect, abs_mul, Nat.mul_succ k, Nat.add_comm (k*m), pow_add,
        ← one_mul (1:ℝ), ← div_mul_div_comm]
      exact mul_le_mul (hb S hS) (hbg S hS) (abs_nonneg _) (by positivity)

/-- The loss per degree step is absorbed by quadrupling the repetition budget. -/
theorem error_step {u : ℕ} (hu : 2 ≤ u) :
    (1 / (2:ℝ)^(4*u))^2 + 4 * (1 / (2:ℝ)^(4*u)) ≤ (1 / (2:ℝ)^u)^2 := by
  rw [pow_mul']
  have h : (4:ℝ) ≤ 2^u := by
    convert pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hu using 1
    norm_num
  have hp : (16:ℝ) ≤ (2^u : ℝ)^2 := by nlinarith
  have hq : (16:ℝ) ≤ (2^u : ℝ)^4 := by nlinarith [sq_nonneg ((2^u:ℝ)^2 - 4)]
  generalize (2:ℝ)^u = z at *
  field_simp
  nlinarith [mul_nonneg (sub_nonneg.mpr hp) (sub_nonneg.mpr hq)]

end Pack
end
end Probes
