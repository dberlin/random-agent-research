module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Expect
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section
namespace JumpCharge
open Finset
open scoped BigOperators

variable {I A E : Type*} [NormedAddCommGroup E]

/-- Squared relative distance. Real division gives zero at a common zero. -/
def D (a b : E) : ℝ := ‖a - b‖ ^ 2 / (‖a‖ ^ 2 + ‖b‖ ^ 2)

@[simp] theorem D_zero : D (0 : E) 0 = 0 := by simp [D]

theorem D_symm (a b : E) : D a b = D b a := by
  unfold D
  rw [norm_sub_rev, add_comm]

theorem D_nonneg (a b : E) : 0 ≤ D a b := by unfold D; positivity

theorem D_cancel (a b : E) : (‖a‖ ^ 2 + ‖b‖ ^ 2) * D a b = ‖a - b‖ ^ 2 := by
  by_cases h : ‖a‖ ^ 2 + ‖b‖ ^ 2 = 0
  · have ha : a = 0 := norm_eq_zero.mp (by nlinarith [sq_nonneg ‖b‖])
    have hb : b = 0 := norm_eq_zero.mp (by nlinarith [sq_nonneg ‖a‖])
    simp [ha, hb]
  exact mul_div_cancel₀ _ h

theorem D_le_two (a b : E) : D a b ≤ 2 := by
  by_cases h : ‖a‖ ^ 2 + ‖b‖ ^ 2 = 0
  · norm_num [D, h]
  apply (div_le_iff₀ (lt_of_le_of_ne (by positivity) (Ne.symm h))).mpr
  nlinarith [sq_nonneg (‖a‖ - ‖b‖),
    (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr (norm_sub_le a b)]

private theorem cauchy [Fintype A] (f g : A → ℝ) :
    (𝔼 x, f x * g x) ^ 2 ≤ (𝔼 x, f x ^ 2) * (𝔼 x, g x ^ 2) := by
  simp only [expect_eq_sum_div_card, div_mul_div_comm, sq]
  exact div_le_div_of_nonneg_right
    (by simpa only [sq] using sum_mul_sq_le_sq_mul_sq univ f g) (by positivity)

abbrev Cube (I : Type*) := I → Bool

def walsh (s : Finset I) (z : Cube I) : ℝ := ∏ i ∈ s, if z i then -1 else 1

variable {s : Finset I} {d : ℕ} {h u v : Cube I → E}

section
variable [InnerProductSpace ℝ E]

/-- Finite sums of vector-valued Walsh terms of degree at most `d` on `s`. -/
inductive Poly (s : Finset I) (d : ℕ) : (Cube I → E) → Prop where
  | term (t : Finset I) (ht : t ⊆ s) (hd : t.card ≤ d) (a : E) :
      Poly s d (fun z => walsh t z • a)
  | add {u v : Cube I → E} (hu : Poly s d u) (hv : Poly s d v) : Poly s d (fun z => u z + v z)

theorem Poly.const (s : Finset I) (d : ℕ) (a : E) : Poly s d (fun _ => a) := by
  simpa [walsh] using Poly.term (s := s) (d := d) ∅ (empty_subset s) (by simp) a

theorem Poly.mono (hh : Poly s d h) {e : ℕ} (he : d ≤ e) : Poly s e h := by
  induction hh with
  | term t ht hd a => exact .term t ht (hd.trans he) a
  | add _ _ hu hv => exact .add hu hv

private theorem Poly.constant (hh : Poly s d h) (hs : s = ∅ ∨ d = 0) :
    ∃ a, h = fun _ => a := by
  induction hh with
  | term t ht hd a =>
    have ht0 : t = ∅ := by
      rcases hs with hs | hd0
      · simpa [hs] using ht
      · exact card_eq_zero.mp (Nat.eq_zero_of_le_zero (hd.trans_eq hd0))
    exact ⟨a, by simp [ht0, walsh]⟩
  | add _ _ hu hv =>
    obtain ⟨a, rfl⟩ := hu
    obtain ⟨b, rfl⟩ := hv
    exact ⟨a + b, rfl⟩

end

variable [DecidableEq I] {j : I}

def toggle (j : I) (z : Cube I) : Cube I := fun i => if i = j then !z i else z i

@[simp] theorem toggle_toggle (j : I) (z : Cube I) : toggle j (toggle j z) = z := by
  funext i
  by_cases hi : i = j <;> simp [toggle, hi]

private theorem toggle_comm (i j : I) (z : Cube I) :
    toggle i (toggle j z) = toggle j (toggle i z) := by
  funext k
  unfold toggle
  split_ifs <;> rfl

section
variable [InnerProductSpace ℝ E]

private theorem Poly.invariant (hh : Poly s d h) (hj : j ∉ s) (z : Cube I) :
    h (toggle j z) = h z := by
  induction hh with
  | term t ht _ a =>
    apply congrArg (· • a)
    apply prod_congr rfl
    intro i hi
    have hij : i ≠ j := by rintro rfl; exact hj (ht hi)
    simp [toggle, hij]
  | add _ _ hu hv => simp only [hu, hv]

private def joinBit (j : I) (u v : Cube I → E) (z : Cube I) : E :=
  if z j then u z - v z else u z + v z

private theorem Poly.split (hh : Poly (insert j s) (d+1) h) :
    ∃ u v, Poly s (d+1) u ∧ Poly s d v ∧ h = joinBit j u v := by
  induction hh with
  | term t ht hd a =>
    have ht' := subset_insert_iff.mp ht
    by_cases hj : j ∈ t
    · have hd' := Nat.le_of_succ_le_succ ((card_erase_add_one hj).trans_le hd)
      refine ⟨_, _, .const _ _ 0, .term _ ht' hd' a, ?_⟩
      funext z
      unfold joinBit walsh
      rw [← mul_prod_erase _ _ hj]
      cases z j <;> simp
    · rw [erase_eq_of_notMem hj] at ht'
      refine ⟨_, _, .term t ht' hd a, .const _ _ 0, ?_⟩
      funext z
      simp [joinBit]
  | add _ _ ih₁ ih₂ =>
    obtain ⟨u, v, hu, hv, rfl⟩ := ih₁
    obtain ⟨a, b, ha, hb, rfl⟩ := ih₂
    refine ⟨_, _, .add hu ha, .add hv hb, ?_⟩
    funext z
    cases hbit : z j <;> simp [joinBit, hbit] <;> abel

end

variable [Fintype I]

theorem expect_toggle (j : I) (f : Cube I → ℝ) : (𝔼 z, f (toggle j z)) = 𝔼 z, f z := by
  simp only [expect_eq_sum_div_card]
  exact congrArg (· / _) (Equiv.sum_comp (Function.Involutive.toPerm (toggle j) (toggle_toggle j)) f)

/-- Relative change on one edge of the second cube. -/
def detector (h : Cube I → E) (j : I) (z : Cube I) : ℝ := D (h z) (h (toggle j z))

omit [Fintype I] in
@[simp] theorem detector_toggle (h : Cube I → E) (j : I) (z : Cube I) :
    detector h j (toggle j z) = detector h j z := by
  unfold detector
  rw [toggle_toggle, D_symm]

/-- The squared-value density pays exactly half of the squared edge length. -/
theorem weighted_identity (h : Cube I → E) (j : I) :
    2 * (𝔼 z, ‖h z‖ ^ 2 * detector h j z) = 𝔼 z, ‖h z - h (toggle j z)‖ ^ 2 := by
  rw [two_mul]
  have he := expect_toggle j (fun z => ‖h z‖ ^ 2 * detector h j z)
  conv_lhs => rhs; rw [← he]
  rw [← expect_add_distrib]
  apply expect_congr rfl
  intro z _
  rw [detector_toggle, ← add_mul]
  exact D_cancel _ _

private theorem pair_expect (hu : ∀ z, u (toggle j z) = u z)
    (hv : ∀ z, v (toggle j z) = v z) (f : E → ℝ) :
    2 * (𝔼 z, f (joinBit j u v z)) = 𝔼 z, (f (u z + v z) + f (u z - v z)) := by
  rw [two_mul]
  conv_lhs => rhs; rw [← expect_toggle j (fun z => f (joinBit j u v z))]
  rw [← expect_add_distrib]
  apply expect_congr rfl
  intro z _
  simp only [joinBit, hu z, hv z, show toggle j z j = !z j by simp [toggle]]
  cases z j <;> simp [add_comm]

variable [InnerProductSpace ℝ E]

private theorem join_second (hu : ∀ z, u (toggle j z) = u z)
    (hv : ∀ z, v (toggle j z) = v z) :
    (𝔼 z, ‖joinBit j u v z‖ ^ 2) = (𝔼 z, ‖u z‖ ^ 2) + 𝔼 z, ‖v z‖ ^ 2 := by
  have he := pair_expect hu hv (fun a => ‖a‖ ^ 2)
  simp only [parallelogram_law_with_norm ℝ, ← mul_expect, expect_add_distrib] at he
  linarith

omit [Fintype I] in
private theorem join_edge (hu : ∀ z, u (toggle j z) = u z)
    (hv : ∀ z, v (toggle j z) = v z) (z : Cube I) :
    ‖joinBit j u v z - joinBit j u v (toggle j z)‖ ^ 2 = 4 * ‖v z‖ ^ 2 := by
  simp only [joinBit, hu z, hv z, show toggle j z j = !z j by simp [toggle]]
  have hs : u z + v z - (u z - v z) = (2 : ℝ) • v z := by rw [two_smul]; abel
  cases z j
  · simp only [Bool.not_false, Bool.false_eq_true, ↓reduceIte, hs, norm_smul]
    norm_num
    ring
  · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    rw [norm_sub_rev, hs, norm_smul]
    norm_num
    ring

private theorem join_energy (hj : j ∉ s) (hu : Poly s (d+1) u) (hv : Poly s d v) :
    (∑ i ∈ insert j s, 𝔼 z, ‖joinBit j u v z - joinBit j u v (toggle i z)‖ ^ 2) =
    4 * (𝔼 z, ‖v z‖ ^ 2) + (∑ i ∈ s, 𝔼 z, ‖u z - u (toggle i z)‖ ^ 2) +
      ∑ i ∈ s, 𝔼 z, ‖v z - v (toggle i z)‖ ^ 2 := by
  rw [sum_insert hj, add_assoc, ← sum_add_distrib]
  simp only [join_edge (hu.invariant hj) (hv.invariant hj), ← mul_expect]
  congr 1
  apply sum_congr rfl
  intro i hi
  have hji : j ≠ i := by rintro rfl; exact hj hi
  let du := fun z => u z - u (toggle i z)
  let dv := fun z => v z - v (toggle i z)
  have he : ∀ z, joinBit j u v z - joinBit j u v (toggle i z) = joinBit j du dv z := by
    intro z
    have hi' : toggle i z j = z j := by simp [toggle, hji]
    cases hbit : z j <;> simp [joinBit, hi', hbit, du, dv] <;> abel
  simp only [he]
  exact join_second (u := du) (v := dv) (j := j)
    (fun z => by simp only [du, toggle_comm i j, hu.invariant hj])
    (fun z => by simp only [dv, toggle_comm i j, hv.invariant hj])

private theorem fourth_pair (a b : E) :
    ‖a + b‖ ^ 4 + ‖a - b‖ ^ 4 ≤ 2 * (‖a‖ ^ 4 + 6 * (‖a‖ ^ 2 * ‖b‖ ^ 2) + ‖b‖ ^ 4) := by
  have hinner := sq_le_sq.mpr ((abs_real_inner_le_norm a b).trans (le_abs_self _))
  rw [show ‖a + b‖ ^ 4 = (‖a + b‖ ^ 2) ^ 2 by ring,
    show ‖a - b‖ ^ 4 = (‖a - b‖ ^ 2) ^ 2 by ring, norm_add_sq_real, norm_sub_sq_real]
  linarith

private theorem join_fourth (hu : ∀ z, u (toggle j z) = u z)
    (hv : ∀ z, v (toggle j z) = v z)
    (h₁ : (𝔼 z, ‖u z‖ ^ 4) ≤ 25 ^ (d+1) * (𝔼 z, ‖u z‖ ^ 2) ^ 2)
    (h₂ : (𝔼 z, ‖v z‖ ^ 4) ≤ 25 ^ d * (𝔼 z, ‖v z‖ ^ 2) ^ 2) :
    (𝔼 z, ‖joinBit j u v z‖ ^ 4) ≤ 25 ^ (d+1) * (𝔼 z, ‖joinBit j u v z‖ ^ 2) ^ 2 := by
  have hx : 0 ≤ 𝔼 z, ‖u z‖ ^ 2 := expect_nonneg fun _ _ => sq_nonneg _
  have hy : 0 ≤ 𝔼 z, ‖v z‖ ^ 2 := expect_nonneg fun _ _ => sq_nonneg _
  have hc : (𝔼 z, ‖u z‖ ^ 2 * ‖v z‖ ^ 2) ≤
      5 * 25 ^ d * (𝔼 z, ‖u z‖ ^ 2) * (𝔼 z, ‖v z‖ ^ 2) := by
    apply le_of_sq_le_sq _ (by positivity)
    have hcs := cauchy (fun z => ‖u z‖ ^ 2) (fun z => ‖v z‖ ^ 2)
    simp only [← pow_mul, show 2 * 2 = 4 by rfl] at hcs
    refine (hcs.trans (mul_le_mul h₁ h₂ (expect_nonneg fun _ _ => by positivity)
      (by positivity))).trans_eq ?_
    rw [pow_succ]
    ring
  have he := (pair_expect hu hv (fun a => ‖a‖ ^ 4)).trans_le
    (expect_le_expect fun z _ => fourth_pair (u z) (v z))
  simp only [← mul_expect, expect_add_distrib] at he
  rw [join_second hu hv, pow_succ]
  rw [pow_succ] at h₁
  linarith only [he, h₁, h₂, hc,
    show 0 ≤ 25 ^ d * (𝔼 z, ‖v z‖ ^ 2) ^ 2 by positivity,
    show 0 ≤ 25 ^ d * (𝔼 z, ‖u z‖ ^ 2) * (𝔼 z, ‖v z‖ ^ 2) by positivity]

/-- Walsh splitting proves both the degree energy bound and the fair-bit fourth moment.
The odd part loses one degree, and its energy pays for the removed direction. -/
theorem Poly.estimates (hh : Poly s d h) :
    (∑ i ∈ s, 𝔼 z, ‖h z - h (toggle i z)‖ ^ 2) ≤ 4 * d * (𝔼 z, ‖h z‖ ^ 2) ∧
    (𝔼 z, ‖h z‖ ^ 4) ≤ 25 ^ d * (𝔼 z, ‖h z‖ ^ 2) ^ 2 := by
  induction s using Finset.induction_on generalizing d h with
  | empty =>
    obtain ⟨a, rfl⟩ := hh.constant (.inl rfl)
    simp only [sum_empty, expect_const univ_nonempty]
    refine ⟨by positivity, ?_⟩
    rw [← pow_mul]
    exact le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by norm_num))
  | @insert j s hj ih =>
    cases d with
    | zero =>
      obtain ⟨a, rfl⟩ := hh.constant (.inr rfl)
      simp [expect_const univ_nonempty, ← pow_mul]
    | succ d =>
      obtain ⟨u, v, hu, hv, rfl⟩ := hh.split
      obtain ⟨hu₂, hu₄⟩ := ih hu
      obtain ⟨hv₂, hv₄⟩ := ih hv
      refine ⟨?_, join_fourth (hu.invariant hj) (hv.invariant hj) hu₄ hv₄⟩
      rw [join_energy hj hu hv, join_second (hu.invariant hj) (hv.invariant hj)]
      push_cast at hu₂ ⊢
      linarith

theorem fourth_moment (hh : Poly univ d h) :
    (𝔼 z, ‖h z‖ ^ 4) ≤ 25 ^ d * (𝔼 z, ‖h z‖ ^ 2) ^ 2 := hh.estimates.2

theorem weighted_energy (hh : Poly univ d h) :
    (∑ j, 𝔼 z, ‖h z‖ ^ 2 * detector h j z) ≤ 2 * d * (𝔼 z, ‖h z‖ ^ 2) := by
  have he := hh.estimates.1
  simp only [← weighted_identity, ← mul_sum] at he
  linarith

/-- Cauchy applied directly to the weighted change avoids introducing a new
probability measure. An inexpensive index starting above `1/5` has a large
uniform mean square change. -/
private theorem charge_one {w f : Cube I → ℝ} {b : ℝ}
    (hw : ∀ z, 0 ≤ w z) (hf : ∀ z, 0 ≤ f z) (hm : 0 < 𝔼 z, w z)
    (h₄ : (𝔼 z, w z ^ 2) ≤ 25 ^ d * (𝔼 z, w z) ^ 2) :
    (if 1 / 5 ≤ b then (1 : ℝ) else 0) * (𝔼 z, w z) ≤
      20 * (𝔼 z, w z * f z) + 400 * 25 ^ d * (𝔼 z, (f z - b) ^ 2) * (𝔼 z, w z) := by
  have he : 0 ≤ 𝔼 z, (f z - b) ^ 2 := expect_nonneg fun _ _ => sq_nonneg _
  have hc : 0 ≤ 𝔼 z, w z * f z := expect_nonneg fun z _ => mul_nonneg (hw z) (hf z)
  split
  · rename_i hb
    rw [one_mul]
    by_cases hbig : (𝔼 z, w z) ≤ 20 * (𝔼 z, w z * f z)
    · exact hbig.trans (le_add_of_nonneg_right (by positivity))
    have hcs := cauchy w (fun z => f z - b)
    have hgap : (𝔼 z, w z) ≤ -20 * (𝔼 z, w z * (f z - b)) := by
      simp only [mul_sub, expect_sub_distrib, ← expect_mul]
      linarith [mul_le_mul_of_nonneg_left hb hm.le]
    have hsq := (sq_le_sq₀ hm.le (hm.le.trans hgap)).mpr hgap
    have hcs' := hcs.trans (mul_le_mul_of_nonneg_right h₄ he)
    have he' : 1 ≤ 400 * 25 ^ d * (𝔼 z, (f z - b) ^ 2) := by
      apply le_of_mul_le_mul_right _ (sq_pos_of_pos hm)
      linarith only [hsq, hcs']
    exact (le_mul_of_one_le_left hm.le he').trans (le_add_of_nonneg_left (by positivity))
  · rw [zero_mul]
    positivity

def origin : Cube I := fun _ => false

def jumps (h : Cube I → E) : Finset I := univ.filter fun j => 1 / 5 ≤ detector h j origin

/-- (7), including the identically zero polynomial. -/
theorem jump_count (hh : Poly univ d h) :
    ((jumps h).card : ℝ) ≤ 40 * d +
      400 * 25 ^ d * ∑ j, 𝔼 z, (detector h j z - detector h j origin) ^ 2 := by
  by_cases hz : ∀ z, h z = 0
  · have hj : jumps h = ∅ := by ext; norm_num [jumps, detector, hz]
    rw [hj, card_empty, Nat.cast_zero]
    exact add_nonneg (by positivity) (mul_nonneg (by positivity)
      (sum_nonneg fun _ _ => expect_nonneg fun _ _ => sq_nonneg _))
  push Not at hz
  obtain ⟨z, hz⟩ := hz
  have hm : 0 < 𝔼 y, ‖h y‖ ^ 2 :=
    expect_pos' (fun _ _ => sq_nonneg _) ⟨z, mem_univ _, sq_pos_of_pos (norm_pos_iff.mpr hz)⟩
  have h₄ : (𝔼 z, (‖h z‖ ^ 2) ^ 2) ≤ 25 ^ d * (𝔼 z, ‖h z‖ ^ 2) ^ 2 := by
    simpa only [← pow_mul, show 2 * 2 = 4 by rfl] using fourth_moment hh
  have hs := sum_le_sum (s := univ) fun j _ =>
    charge_one (b := detector h j origin) (w := fun z => ‖h z‖ ^ 2) (f := detector h j)
      (fun _ => sq_nonneg _) (fun _ => D_nonneg _ _) hm h₄
  rw [← sum_mul, sum_boole, sum_add_distrib, ← mul_sum, ← sum_mul, ← mul_sum] at hs
  apply le_of_mul_le_mul_right _ hm
  unfold jumps
  linarith only [hs, weighted_energy hh]

/-! A disjoint family of masks is represented by its partial label map:
`m i = some j` iff coordinate `i` belongs to `Aⱼ`. No label means no flip. -/

def shift (m : A → Option I) (x : Cube A) (z : Cube I) : Cube A := fun i =>
  match m i with
  | none => x i
  | some j => if z j then !x i else x i

def flipMask (m : A → Option I) (j : I) (x : Cube A) : Cube A := fun i =>
  if m i = some j then !x i else x i

def test (P : Cube A → E) (m : A → Option I) (j : I) (x : Cube A) : ℝ :=
  D (P x) (P (flipMask m j x))

omit [Fintype I] [DecidableEq I] in
@[simp] theorem shift_origin (m : A → Option I) (x : Cube A) : shift m x origin = x := by
  funext i
  cases hi : m i <;> simp [shift, hi, origin]

omit [Fintype I] in
theorem shift_toggle (m : A → Option I) (x : Cube A) (j : I) (z : Cube I) :
    shift m x (toggle j z) = flipMask m j (shift m x z) := by
  funext i
  cases hi : m i with
  | none => simp [shift, flipMask, hi]
  | some k =>
    by_cases hk : k = j
    · subst k
      cases hz : z j <;> simp [shift, toggle, flipMask, hi, hz]
    · simp [shift, toggle, flipMask, hi, hk]

omit [Fintype I] [InnerProductSpace ℝ E] in
theorem detector_shift (P : Cube A → E) (m : A → Option I) (j : I)
    (x : Cube A) (z : Cube I) :
    detector (fun y => P (shift m x y)) j z = test P m j (shift m x z) := by
  simp only [detector, test, shift_toggle]

omit [Fintype I] [InnerProductSpace ℝ E] in
/-- Deleting `j` from `z` preserves its own test. -/
theorem test_delete (P : Cube A → E) (m : A → Option I) (j : I)
    (x : Cube A) (z : Cube I) :
    test P m j (shift m x (fun i => if i = j then false else z i)) =
    test P m j (shift m x z) := by
  cases hz : z j
  · have he : (fun i => if i = j then false else z i) = z := by
      funext i
      by_cases hi : i = j <;> simp [hi, hz]
    rw [he]
  · have he : (fun i => if i = j then false else z i) = toggle j z := by
      funext i
      by_cases hi : i = j <;> simp [toggle, hi, hz]
    rw [he, ← detector_shift, detector_toggle, detector_shift]

omit [Fintype I] in
private theorem walsh_factor (s : Finset I) (j : I) :
    ∃ t : Finset I, t.card ≤ s.card + 1 ∧
      ∀ z : Cube I, walsh t z = (if z j then -1 else 1) * walsh s z := by
  by_cases hj : j ∈ s
  · refine ⟨s.erase j, (card_le_card (erase_subset _ _)).trans (Nat.le_succ _), ?_⟩
    intro z
    unfold walsh
    rw [← mul_prod_erase s _ hj]
    cases z j <;> simp
  · refine ⟨insert j s, (card_insert_of_notMem hj).le, ?_⟩
    intro z
    exact prod_insert hj

omit [Fintype I] in
private theorem walsh_shift (S : Finset A) (m : A → Option I) (x : Cube A) :
    ∃ t : Finset I, t.card ≤ S.card ∧
      ∀ z, walsh S (shift m x z) = walsh t z * walsh S x := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨∅, le_rfl, by simp [walsh]⟩
  | @insert i S hi ih =>
    obtain ⟨s, hs, he⟩ := ih
    have hins (y : Cube A) : walsh (insert i S) y = (if y i then -1 else 1) * walsh S y :=
      prod_insert hi
    rw [card_insert_of_notMem hi]
    cases hm : m i with
    | none =>
      refine ⟨s, hs.trans (Nat.le_succ _), ?_⟩
      intro z
      rw [hins, he, hins, show shift m x z i = x i by simp [shift, hm]]
      ring
    | some j =>
      obtain ⟨t, ht, ht'⟩ := walsh_factor s j
      refine ⟨t, ht.trans (Nat.succ_le_succ hs), ?_⟩
      intro z
      rw [hins, he, hins, ht']
      cases hz : z j <;> cases hx : x i <;> simp [shift, hm, hz, hx]

variable [Fintype A] [DecidableEq A] {P : Cube A → E}

omit [DecidableEq A] in
/-- Restriction to the second cube has degree at most the original degree,
even when many coordinates are assigned the same label. -/
theorem Poly.shift (hp : Poly univ d P) (m : A → Option I) (x : Cube A) :
    Poly univ d (fun z => P (JumpCharge.shift m x z)) := by
  induction hp with
  | term S _ hd a =>
    obtain ⟨t, ht, he⟩ := walsh_shift S m x
    simp only [he, mul_smul]
    exact .term t (subset_univ _) (ht.trans hd) (walsh S x • a)
  | add _ _ hu hv => exact .add hu hv

def localSum (P : Cube A → E) (x : Cube A) : ℝ := ∑ i, detector P i x

variable {Ω : Type*} [Fintype Ω]

omit [DecidableEq I] in
private theorem average_count (μ : Ω → ℝ) (hμ : ∀ ω, 0 ≤ μ ω) (h₁ : ∑ ω, μ ω = 1)
    (b e : Ω → I → ℝ) {ρ : ℝ}
    (hsize : 40 * (d : ℝ) ≤ ρ * Fintype.card I / 2)
    (hl : ∀ j, ρ ≤ ∑ ω, μ ω * (if 1 / 5 ≤ b ω j then 1 else 0))
    (hu : ∀ ω, (∑ j, if 1 / 5 ≤ b ω j then (1 : ℝ) else 0) ≤
      40 * (d : ℝ) + 400 * 25 ^ d * ∑ j, e ω j) :
    ρ * Fintype.card I / 2 ≤ 400 * 25 ^ d * ∑ j, ∑ ω, μ ω * e ω j := by
  have hlo := sum_le_sum (s := univ) fun j _ => hl j
  rw [sum_const, card_univ, nsmul_eq_mul, sum_comm] at hlo
  have hhi := sum_le_sum (s := univ) fun ω _ => mul_le_mul_of_nonneg_left (hu ω) (hμ ω)
  simp only [mul_add, mul_left_comm (μ _) (400 * 25 ^ d), ← mul_sum, sum_add_distrib,
    ← sum_mul, h₁, one_mul] at hhi
  simp only [← mul_sum] at hlo
  rw [sum_comm (s := (univ : Finset I))]
  simp only [← mul_sum]
  linarith only [hsize, hlo, hhi]

/-- (8) from (5). The mask sampler is an arbitrary finite probability space,
independent of the input `x`; no independence between its labels is used here. -/
theorem second_cube (hp : Poly univ d P)
    (m : Ω → A → Option I) (μ : Ω → ℝ) (hμ : ∀ ω, 0 ≤ μ ω) (h₁ : ∑ ω, μ ω = 1)
    {ρ K : ℝ} (hsize : 40 * (d : ℝ) ≤ ρ * Fintype.card I / 2)
    (hjump : ∀ x, K ≤ localSum P x → ∀ j,
      ρ ≤ ∑ ω, μ ω * (if 1 / 5 ≤ test P (m ω) j x then 1 else 0)) :
    ρ * Fintype.card I / 2 * (𝔼 x, if K ≤ localSum P x then (1 : ℝ) else 0) ≤
      400 * 25 ^ d * ∑ j, 𝔼 x, ∑ ω, μ ω *
        (𝔼 z, (test P (m ω) j (shift (m ω) x z) - test P (m ω) j x) ^ 2) := by
  rw [← expect_sum_comm, mul_expect, mul_expect]
  apply expect_le_expect
  intro x _
  split
  · rename_i hx
    rw [mul_one]
    refine average_count μ hμ h₁ (fun ω j => test P (m ω) j x) _ hsize (hjump x hx) ?_
    intro ω
    have hc := jump_count (hp.shift (m ω) x)
    unfold jumps at hc
    rw [← sum_boole] at hc
    simpa only [detector_shift, shift_origin] using hc
  · rw [mul_zero]
    exact mul_nonneg (by positivity) (sum_nonneg fun _ _ => sum_nonneg fun ω _ =>
      mul_nonneg (hμ ω) (expect_nonneg fun _ _ => sq_nonneg _))

end JumpCharge
