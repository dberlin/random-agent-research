import Useful
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! First-hit compression by two complementary projections. Each full input
    in a fibre is recoverable from a pair of projected strings. -/
namespace RestrictionEnvelope
open Finset
open scoped Classical
noncomputable section
variable {ι J : Type} [Fintype ι] [DecidableEq ι] [Fintype J] [LinearOrder J]

abbrev Word (ι : Type) := ι → Bool

private def flip : Word ι ≃ Word ι where
  toFun a i := !(a i)
  invFun a i := !(a i)
  left_inv a := by ext; simp
  right_inv a := by ext; simp

private def parts : Word ι × Word ι ≃ (ι → Bool × Bool) where
  toFun z i := (z.1 i, z.2 i)
  invFun r := (fun i => (r i).1, fun i => (r i).2)
  left_inv _ := rfl
  right_inv _ := rfl

private def joinBits (a x y : Word ι) : Word ι := fun i => if a i then x i else y i

variable (name : Word ι → J)

def hitCount (j : J) : ℕ := (univ.filter (fun x => name x = j)).card

private def project (a : Word ι) (j : J) : Finset (Word ι) :=
  univ.filter fun x => useful name (parts (a,x)) j

omit [Fintype J] in
/-- The second word carries the unused bits, so both fibres are counted with
    uniform multiplicity regardless of the size of the mask. -/
private theorem product_bound (a : Word ι) (j : J) :
    hitCount name j * Fintype.card (Word ι) ≤
      (project name a j).card * (project name (flip a) j).card := by
  let f := fun z : Word ι × Word ι => (joinBits a z.1 z.2, joinBits (flip a) z.1 z.2)
  have inj : Function.Injective f := by
    apply Function.LeftInverse.injective (g := f)
    intro z
    apply Prod.ext <;> funext i <;> cases h : a i <;> simp [f, joinBits, flip, h]
  unfold hitCount
  rw [← card_univ, ← card_product, ← card_product]
  apply card_le_card_of_injOn f _ inj.injOn
  intro z hz
  have h := (mem_filter.mp (mem_product.mp hz).1).2
  apply mem_product.mpr
  constructor
  · refine mem_filter.mpr ⟨mem_univ _, z.1, h, ?_⟩
    intro i hi
    change a i = true at hi
    simp [parts, f, joinBits, hi]
  · refine mem_filter.mpr ⟨mem_univ _, z.1, h, ?_⟩
    intro i hi
    change flip a i = true at hi
    change z.1 i = joinBits (flip a) z.1 z.2 i
    simp [joinBits, hi]

omit [Fintype J] in
private theorem projected_mass (j : J) :
    Real.sqrt (hitCount name j * (Fintype.card (Word ι) : ℝ)) * Fintype.card (Word ι) ≤
      ∑ a, ((project name a j).card : ℝ) := by
  let f := fun a => ((project name a j).card : ℝ)
  let t := Real.sqrt (hitCount name j * (Fintype.card (Word ι) : ℝ))
  have step (a : Word ι) : 2*t ≤ f a + f (flip a) := by
    have h : (hitCount name j : ℝ) * Fintype.card (Word ι) ≤ f a * f (flip a) := by
      unfold f
      exact_mod_cast product_bound name a j
    have hs : t^2 = (hitCount name j : ℝ) * Fintype.card (Word ι) := Real.sq_sqrt (by positivity)
    have hn (a : Word ι) : 0 ≤ f a := Nat.cast_nonneg _
    nlinarith only [hs,h,sq_nonneg (f a - f (flip a)),hn a,hn (flip a)]
  have h := sum_le_sum (s := univ) (fun a _ => step a)
  rw [sum_add_distrib, Equiv.sum_comp flip f, sum_const, card_univ, nsmul_eq_mul] at h
  change t * _ ≤ ∑ a, f a
  linarith only [h]

omit [LinearOrder J] in
private theorem total_projections :
    ∑ j, ∑ a, (project name a j).card =
      Fintype.card {z : (ι → Bool × Bool) × J // useful name z.1 z.2} := by
  rw [Fintype.card_subtype, Finset.card_filter]
  rw [Fintype.sum_prod_type, sum_comm (s := (univ : Finset (ι → Bool × Bool)))]
  apply sum_congr rfl
  intro j _
  rw [← Equiv.sum_comp parts, Fintype.sum_prod_type]
  simp only [project, Finset.card_filter]

/-- Square-root mass of the uniform first-hit distribution. This holds even
    when many terms have no first hit and when the list includes a default. -/
theorem first_hit_sqrt (S : J → Finset ι) (b : J → Word ι) {w : ℕ}
    (width : ∀ j, (S j).card ≤ w)
    (hit : ∀ x, ∀ k ∈ S (name x), x k = b (name x) k)
    (first : ∀ x j, (∀ k ∈ S j, x k = b j k) → name x ≤ j) :
    ∑ j, Real.sqrt ((hitCount name j : ℝ) * Fintype.card (Word ι)) ≤
      3^w * (Fintype.card (Word ι) : ℝ) := by
  have h := useful_bound name S b width hit first
  rw [← total_projections, ← Fintype.card_congr parts, Fintype.card_prod] at h
  apply le_of_mul_le_mul_right _ (show 0 < (Fintype.card (Word ι) : ℝ) by positivity)
  rw [sum_mul]
  apply (sum_le_sum (s := univ) (fun j _ => projected_mass name j)).trans
  rw [show (3:ℝ)^w * Fintype.card (Word ι) * Fintype.card (Word ι) =
      (Fintype.card (Word ι) : ℝ) * Fintype.card (Word ι) * 3^w by ring]
  exact_mod_cast h

/-- At most 2^(6w) first-hit indices are needed off a 2^(-w) fraction of the cube. -/
theorem first_hit_compression (S : J → Finset ι) (b : J → Word ι) {w : ℕ}
    (width : ∀ j, (S j).card ≤ w)
    (hit : ∀ x, ∀ k ∈ S (name x), x k = b (name x) k)
    (first : ∀ x j, (∀ k ∈ S j, x k = b j k) → name x ≤ j) :
    ∃ keep : Finset J, keep.card ≤ 2^(6*w) ∧
      (univ.filter (fun x => name x ∉ keep)).card * 2^w ≤ Fintype.card (Word ι) := by
  let n := Fintype.card (Word ι)
  let keep := univ.filter (fun j => n ≤ hitCount name j * 2^(6*w))
  have total : ∑ j, hitCount name j = n := by
    simpa [hitCount,n] using sum_fiberwise_eq_sum_filter univ univ name (fun _ => (1:ℕ))
  refine ⟨keep, ?_, ?_⟩
  · apply Nat.le_of_mul_le_mul_left _ (show 0 < n from Fintype.card_pos)
    calc
      n * keep.card = ∑ _j ∈ keep, n := by simp [Nat.mul_comm]
      _ ≤ ∑ j ∈ keep, hitCount name j * 2^(6*w) := sum_le_sum fun _ h => (mem_filter.mp h).2
      _ ≤ ∑ j, hitCount name j * 2^(6*w) := sum_le_sum_of_subset (subset_univ _)
      _ = _ := by rw [← sum_mul, total]
  · let bad := univ.filter (fun x => name x ∉ keep)
    have decomp : bad.card = ∑ j, if j ∈ keep then 0 else hitCount name j := by
      have h := sum_fiberwise_eq_sum_filter univ (univ.filter fun j => j ∉ keep)
        name (fun _ => (1:ℕ))
      simp only [sum_const, smul_eq_mul, mul_one, mem_filter, mem_univ, true_and] at h
      rw [sum_filter] at h
      simpa [bad, hitCount, ite_not] using h.symm
    have small (j : J) : ((if j ∈ keep then 0 else hitCount name j : ℕ) : ℝ) * 8^w ≤
        Real.sqrt ((hitCount name j : ℝ) * n) := by
      by_cases hj : j ∈ keep
      · rw [ite_eq_left hj, Nat.cast_zero, zero_mul]
        exact Real.sqrt_nonneg _
      rw [ite_eq_right hj]
      have h : (hitCount name j : ℝ) * 2^(6*w) ≤ n := by
        exact_mod_cast (lt_of_not_ge (fun h => hj (mem_filter.mpr ⟨mem_univ _,h⟩))).le
      apply Real.le_sqrt_of_sq_le
      rw [mul_pow, ← pow_mul, mul_comm w 2, pow_mul, show (8:ℝ)^2 = 2^6 by norm_num, ← pow_mul]
      nlinarith only [mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α := ℝ) (hitCount name j))]
    have tail := (sum_le_sum (s := univ) (fun j _ => small j)).trans
      (first_hit_sqrt name S b width hit first)
    rw [← sum_mul, ← Nat.cast_sum, ← decomp] at tail
    have key : bad.card * 8^w ≤ 3^w * n := by exact_mod_cast tail
    apply Nat.le_of_mul_le_mul_right _ (show 0 < 3^w by positivity)
    rw [mul_assoc, ← mul_pow, mul_comm (Fintype.card _)]
    exact (Nat.mul_le_mul_left bad.card (Nat.pow_le_pow_left (by decide : 2*3 ≤ 8) w)).trans key

#print axioms first_hit_sqrt
#print axioms first_hit_compression
end
end RestrictionEnvelope
