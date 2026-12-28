module

public import MaryInterpolation
public import MaryDirac

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace MarySensitivity

section OneCoordinate

variable {X : Type} [Fintype X] {n : ℕ} [NeZero n]

/-- A row of the Fourier matrix labels every letter except one. -/
def puncture (hn : n = Fintype.card X - 1) (a : X) : ZMod n ≃ ↥(univ.erase a) :=
  Fintype.equivOfCardEq (by rw [ZMod.card, Fintype.card_coe, card_erase_of_mem (mem_univ a),
    card_univ, hn])

lemma puncture_sum (hn : n = Fintype.card X - 1) (a : X) (F : X → ℝ) :
    (∑ r, F (puncture hn a r).val) = (∑ x, F x) - F a := by
  rw [Equiv.sum_comp (puncture hn a) (fun x => F x.val), sum_coe_sort, sum_erase_eq_sub (mem_univ a)]

/-- Inactive directions are fixed. In active directions the positive row omits
`b`, the negative row omits `a`. The two rows may coincide for `a = b`. -/
def letter (hn : n = Fintype.card X - 1) (k : Fin (Fintype.card X)) (b a : X)
    (v : Bool × ZMod n) : X :=
  if k.val ≠ 0 then (puncture hn (if v.1 then b else a) v.2).val else a

def mass (n : ℕ) [NeZero n] (t : X → ℝ) (k : Fin (Fintype.card X)) (a : X) : ℝ :=
  if k.val ≠ 0 then dual t k.val a else dual t k.val a / Fintype.card (Bool × ZMod n)

lemma letter_injective (hn : n = Fintype.card X - 1) (k : Fin (Fintype.card X)) (b a : X)
    (hk : k.val ≠ 0) (s : Bool) : Function.Injective fun r => letter hn k b a (s, r) := by
  intro r r' he
  simp only [letter, ite_eq_left hk] at he
  exact (puncture hn (if s then b else a)).injective (Subtype.ext he)

/-- Signed cancellation on the intermediate letters, followed by the dual
Lagrange sum, extracts exactly one univariate coefficient. -/
lemma local_extraction (hn : n = Fintype.card X - 1) (t : X → ℝ) (ht : Function.Injective t)
    (k : Fin (Fintype.card X)) (b : X) (F : X → ℝ) :
    (∑ a, mass n t k a * ∑ v : Bool × ZMod n,
      (if k.val ≠ 0 then mark v.1 else 1) * F (letter hn k b a v)) =
      ∑ a, dual t k.val a * F a := by
  by_cases hk : k.val ≠ 0
  · have he (a : X) : ∑ v : Bool × ZMod n, mark v.1 * F (letter hn k b a v) = F a - F b := by
      rw [Fintype.sum_prod_type, Fintype.sum_bool]
      simp only [letter, ite_eq_left hk, mark, ite_true, Bool.false_eq_true, ite_false, one_mul,
        neg_mul, sum_neg_distrib]
      change (∑ r, F (puncture hn b r).val) - (∑ r, F (puncture hn a r).val) = _
      rw [puncture_sum hn b F, puncture_sum hn a F]
      ring
    simp only [mass, ite_eq_left hk, he, mul_sub, sum_sub_distrib, ← sum_mul, sum_dual t ht k,
      ite_eq_right hk, zero_mul, sub_zero]
  · have hnz : (Fintype.card (Bool × ZMod n) : ℝ) ≠ 0 := by positivity
    simp only [mass, letter, ite_eq_right hk, one_mul, sum_const, card_univ, nsmul_eq_mul]
    apply sum_congr rfl
    intro a _
    rw [← mul_assoc, div_mul_cancel₀ _ hnz]

end OneCoordinate

variable {ι : Type} [Fintype ι] [DecidableEq ι] {A : ι → Type} [∀ i, Fintype (A i)]
  {q : ι → ℕ} [∀ i, NeZero (q i)]

def project (p : ∀ i, Bool × ZMod (q i) → A i) (v : Copies q) : ∀ i, A i :=
  fun i => p i (v i)

omit [DecidableEq ι] [∀ i, NeZero (q i)] in
/-- The product of signed rows is the global grading, not a restriction to a
binary subgrid. -/
lemma grade_active (μ : Exponent A) (v : Copies q) :
    grade (active μ) v = ∏ i, if (μ i).val ≠ 0 then mark (v i).1 else 1 := by
  rw [grade, active, prod_filter]

variable (hq : ∀ i, q i = Fintype.card (A i) - 1) (t : ∀ i, A i → ℝ)
  (ht : ∀ i, Function.Injective (t i)) (μ : Exponent A) (b : ∀ i, A i)

def labels (a : ∀ i, A i) (i : ι) := letter (hq i) (μ i) (b i) (a i)

include ht in
lemma tensor_extraction (F : ∀ i, A i → ℝ) :
    (∑ a : ∀ i, A i, (∏ i, mass (q i) (t i) (μ i) (a i)) *
      ∑ v : Copies q, grade (active μ) v * ∏ i, F i (labels hq μ b a i (v i))) =
      ∏ i, ∑ x, dual (t i) (μ i).val x * F i x := by
  have h (i : ι) := (local_extraction (hq i) (t i) (ht i) (μ i) (b i) (F i)).symm
  simp_rw [h]
  rw [Fintype.prod_sum]
  apply sum_congr rfl
  intro a _
  rw [prod_mul_distrib, Fintype.prod_sum]
  apply congrArg (_ * ·)
  apply sum_congr rfl
  intro v _
  rw [grade_active, prod_mul_distrib]
  rfl

include ht in
lemma signed_extraction (h : (∀ i, A i) → ℝ) :
    (∑ a : ∀ i, A i, (∏ i, mass (q i) (t i) (μ i) (a i)) *
      ∑ v : Copies q, grade (active μ) v * h (project (labels hq μ b a) v)) = coeff t h μ := by
  let f (y : ∀ i, A i) (i : ι) (x : A i) : ℝ := if x = y i then 1 else 0
  have he (x : ∀ i, A i) : h x = ∑ y, h y * ∏ i, f y i (x i) := by
    simp only [f, delta_prod]
    simp
  calc
    _ = ∑ y, h y * (∑ a : ∀ i, A i, (∏ i, mass (q i) (t i) (μ i) (a i)) *
          ∑ v : Copies q, grade (active μ) v * ∏ i, f y i (labels hq μ b a i (v i))) := by
      simp only [mul_sum]
      rw [sum_comm (s := (univ : Finset (∀ i, A i))) (t := (univ : Finset (∀ i, A i)))]
      apply sum_congr rfl
      intro a _
      rw [sum_comm (s := (univ : Finset (∀ i, A i)))]
      apply sum_congr rfl
      intro v _
      rw [he (project (labels hq μ b a) v), mul_sum, mul_sum]
      apply sum_congr rfl
      intro y _
      unfold project
      ring
    _ = _ := by
      simp_rw [tensor_extraction hq t ht μ b]
      simp [f, coeff]

include ht in
/-- Combined support restriction, mixed-difference witness and signed count.
The witness alphabet has `2(mᵢ - 1)` copies in every direction; the projection
is injective on each sign row in every active direction. -/
theorem signed_witness (h : (∀ i, A i) → ℝ) (hc : coeff t h μ ≠ 0)
    (hq' : ∀ i, q i = Fintype.card (A i) - 1) :
    ∃ p : ∀ i, Bool × ZMod (q i) → A i,
      (∀ i ∈ active μ, ∀ s, Function.Injective fun r => p i (s, r)) ∧
      (∑ v : Copies q, grade (active μ) v * h (project p v)) ≠ 0 := by
  let b' : ∀ i, A i := fun i => Classical.choice (Fintype.card_pos_iff.mp
    (lt_of_le_of_lt (Nat.zero_le _) (μ i).isLt))
  rw [← signed_extraction hq' t ht μ b'] at hc
  obtain ⟨a, _, ha⟩ := exists_ne_zero_of_sum_ne_zero hc
  refine ⟨labels hq' μ b' a, ?_, (mul_ne_zero_iff.mp ha).2⟩
  intro i hi s
  exact letter_injective (hq' i) (μ i) (b' i) (a i) (mem_filter.mp hi).2 s

end MarySensitivity
