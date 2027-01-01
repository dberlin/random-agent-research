module

public import PromiseSharpGram

@[expose] public section
noncomputable section
namespace PartialComposition.Sharp
open Finset Unbounded.PromiseCode
open scoped Classical
variable {G : ℕ} {X J : Type} [Fintype X] [Fintype J]

def mixed (α : Fin G → ℕ) (t : Fin G → J → ℝ) (u : ∀ i, Fin (α i) → J) :=
  ∏ i, power (α i) (t i) (u i)

lemma mixed_corr (α : Fin G → ℕ) (u v : Fin G → J → ℝ) :
    corr (mixed α u) (mixed α v) = ∏ i, corr (u i) (v i)^α i := by
  simp_rw [← power_corr]
  simp only [corr,mixed,← prod_mul_distrib]
  rw [← Fintype.prod_sum (κ:=fun i => Fin (α i) → J)
    (fun i j => power (α i) (u i) j * power (α i) (v i) j),prod_div_distrib]
  simp only [Fintype.card_pi,Nat.cast_prod]

lemma mixed_unit [Nonempty J] (α : Fin G → ℕ) (t : Fin G → J → ℝ) (unit : ∀ i j, |t i j| ≤ 1) :
    corr (mixed α t) (mixed α t) ≤ 1 := by
  apply unit_square
  intro u
  simp only [mixed,power,abs_prod]
  apply prod_le_one₀ (fun _ _ => prod_nonneg (fun _ _ => abs_nonneg _))
  intro i _
  exact prod_le_one₀ (fun _ _ => abs_nonneg _) (fun j _ => unit i (u i j))

variable (E : Concrete G)

def score (t : Fin G → Index (100*G) → ℝ) (x : Letters G) (i : Fin G) :=
  corr (signs E x i) (t i)

def monomial (α : Fin G → ℕ) (z : Fin G → ℝ) := ∏ i, z i ^ α i

/-- Uniform over arbitrary real-cube inputs and any selected collection
of distinct messages sharing an initial segment. -/
theorem suffix_bessel (c : X → Letters G) (inj : Function.Injective c) (r : ℕ)
    (common : ∀ x y (i : Fin G), i.val < r → c x i = c y i) (α : Fin G → ℕ)
    (orders : ∀ i : Fin G, r ≤ i.val → counts i ≤ ∑ j ∈ univ.filter (i ≤ ·), α j)
    (t : Fin G → Index (100*G) → ℝ) (unit : ∀ i j, |t i j| ≤ 1) :
    ∑ x, (monomial α (score E t (c x)))^2 ≤ 2 := by
  let _ : Nonempty (Index (100*G)) := ⟨⟨0,by positivity⟩⟩
  let V := fun x => mixed α (signs E (c x))
  have row (x) : ∑ y, |corr (V x) (V y)| ≤ 2 := by
    simp only [V,mixed_corr]
    exact gram E c inj r common α orders x
  simpa only [V,mixed_corr,monomial,score] using
    bessel V (mixed α t) (mixed_unit α t unit) row

/-- A fourth-moment estimate restricted to the candidate set. Prefix
variables have already been substituted, so their exponents are zero. -/
theorem suffix_fourth (c : X → Letters G) (inj : Function.Injective c) (r : ℕ)
    (common : ∀ x y (i : Fin G), i.val < r → c x i = c y i) (α : Fin G → ℕ)
    (orders : ∀ i : Fin G, r ≤ i.val → counts i ≤ ∑ j ∈ univ.filter (i ≤ ·), α j)
    (t : Fin G → Index (100*G) → ℝ) (unit : ∀ i j, |t i j| ≤ 1)
    {ρ : ℝ} (nn : 0 ≤ ρ) (small : ∀ x i, α i ≠ 0 → |score E t (c x) i| ≤ ρ) :
    ∑ x, (monomial α (score E t (c x)))^4 ≤ 2*(ρ^(∑ i, α i))^2 := by
  have cap (x) : |monomial α (score E t (c x))| ≤ ρ^(∑ i, α i) := by
    rw [monomial,abs_prod,← prod_pow_eq_pow_sum]
    apply prod_le_prod₀ (fun _ _ => abs_nonneg _)
    intro i _
    rw [abs_pow]
    by_cases z : α i = 0
    · simp [z]
    exact pow_le_pow_left₀ (abs_nonneg _) (small x i z) _
  apply le_trans _ (mul_le_mul_of_nonneg_right (suffix_bessel E c inj r common α orders t unit)
    (pow_nonneg (pow_nonneg nn (∑ i, α i)) 2))
  rw [sum_mul]
  apply sum_le_sum
  intro x _
  rw [show 4 = 2+2 by rfl,pow_add]
  have b := pow_le_pow_left₀ (abs_nonneg _) (cap x) 2
  rw [sq_abs] at b
  exact mul_le_mul_of_nonneg_left b (sq_nonneg _)

end PartialComposition.Sharp
