module

public import SignedDegree

@[expose] public section
noncomputable section
namespace PartialComposition.Unbounded.PromiseTaylor
open Finset Secret
open scoped Classical

variable {Ω : Type} [Fintype Ω] {h : ℝ}

/-- The new variable w=1+t/(2h) is zero at the signed law and one at
the probability obtained by normalizing its positive part. The entire
interval up to 1+1/(2h) consists of probabilities on the same fibre. -/
theorem direction (φ : Ω → ℝ) (total : ∑ x, φ x = 1)
    (cap : ∑ x, |φ x| ≤ 1 + 4*h) :
    ∃ v : Ω → ℝ, (∑ x, v x = 0) ∧ (∀ x, φ x = 0 → v x = 0) ∧
      ∀ w : ℝ, 1 ≤ w → 2*h*(w-1) ≤ 1 → ∀ x, 0 ≤ φ x + w*v x := by
  let m := ∑ x, |φ x|
  have hm : 1 ≤ m := by simpa only [total,abs_one] using abs_sum_le_sum_abs φ univ
  have pos : 0 < m+1 := by linarith
  let μ := fun x => (|φ x| + φ x)/(m+1)
  have mass : ∑ x, μ x = 1 := by
    unfold μ
    rw [← sum_div,sum_add_distrib,total]
    exact div_self pos.ne'
  refine ⟨fun x => μ x - φ x,by rw [sum_sub_distrib,mass,total,sub_self],?_,?_⟩
  · intro x zero
    simp [μ,zero]
  intro w hw hcap x
  have nn : 0 ≤ μ x := div_nonneg (by linarith [neg_le_abs (φ x)]) pos.le
  have paid : φ x ≤ (1+2*h)*μ x := by
    have prod : μ x * (m+1) = |φ x| + φ x := div_mul_cancel₀ _ pos.ne'
    change m ≤ 1+4*h at cap
    linarith only [prod,le_abs_self (φ x),mul_le_mul_of_nonneg_right cap nn]
  linarith only [mul_le_mul_of_nonneg_left paid (sub_nonneg.mpr hw),
    mul_le_mul_of_nonneg_right hcap nn]

/-- The moment equality is used only on the signed rows. No equality
of the two positive parts is needed. -/
structure Rows {B : Type} [Fintype B] (g : Promise (Cube B)) (h : ℝ) (b : ℕ) where
  φ : Bool → Cube B → ℝ
  v : Bool → Cube B → ℝ
  mass : ∀ s, ∑ y, φ s y = 1
  zero : ∀ s, ∑ y, v s y = 0
  same : ∀ m, Deg (ordinary B).coord (b-1) m →
    ∑ y, φ true y*m y = ∑ y, φ false y*m y
  supported : ∀ s y, φ s y ≠ 0 → g y = some s
  contained : ∀ s y, φ s y = 0 → v s y = 0
  positive : ∀ s (w : ℝ), 1 ≤ w → 2*h*(w-1) ≤ 1 → ∀ y, 0 ≤ φ s y + w*v s y

theorem rows {B : Type} [Fintype B] (g : Promise (Cube B)) {b : ℕ} (hb : 0 < b)
    (hp : 0 < h) (low : b ≤ udeg (ordinary B) g (1/(1+2*h))) : Nonempty (Rows g h b) := by
  have a : 0 < 1+2*h := by positivity
  have price : 2 ≤ 1/(1+2*h)*(1+4*h+1) := by
    rw [div_mul_eq_mul_div,le_div_iff₀ a]
    linarith
  obtain ⟨φ,mass,same,supp,cap⟩ := priced_halves g (b:=b-1) (δ:=1/(1+2*h))
    (L:=1+4*h) (by positivity) price (by omega)
  choose v zero contained positive using fun s => direction (φ s) (mass s) (cap s)
  exact ⟨⟨φ,v,mass,zero,same,supp,contained,positive⟩⟩

end PartialComposition.Unbounded.PromiseTaylor
