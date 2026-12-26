module

public import Mathlib

@[expose] public section

namespace SelectiveLookup

open Finset
open scoped Classical

noncomputable section

variable {I A : Type*} [Fintype I] [Fintype A]

/-- Mass of a tuple under the independent row laws. -/
def drawMass (p : I → A → ℝ) (x : I → A) : ℝ := ∏ i, p i (x i)

/-- Multiplicities on the as yet unpaired positions. -/
def labelCount (s : Finset I) (x : I → A) (a : A) : ℕ :=
  ∑ i ∈ s, if x i = a then 1 else 0

def evenIndicator (s : Finset I) (x : I → A) : ℝ :=
  if ∀ a, labelCount s x a % 2 = 0 then 1 else 0

def evenMass (p : I → A → ℝ) (s : Finset I) : ℝ :=
  ∑ x, drawMass p x * evenIndicator s x

theorem drawMass_sum (p : I → A → ℝ) (hp : ∀ i, ∑ a, p i a = 1) :
    ∑ x, drawMass p x = 1 := by
  unfold drawMass
  rw [← Fintype.prod_sum p]
  simp [hp]

private def swapDraw (i : I) : (I → A) × A ≃ (I → A) × A :=
  let f := fun z : (I → A) × A => (Function.update z.1 i z.2, z.1 i)
  have h : Function.Involutive f := by
    intro z
    simp [f, Function.update_idem]
  ⟨f, f, h, h⟩

/-- Resampling one position leaves a test of all other positions unchanged. -/
private theorem splitDraw (p : I → A → ℝ) (hp : ∀ i, ∑ a, p i a = 1)
    (i : I) (a : A) (g : (I → A) → ℝ)
    (hg : ∀ x b, g (Function.update x i b) = g x) :
    (∑ x, drawMass p x * (if x i = a then g x else 0)) =
      p i a * ∑ x, drawMass p x * g x := by
  let F := fun z : (I → A) × A =>
    drawMass p z.1 * p i z.2 * (if z.1 i = a then g z.1 else 0)
  have hw (x : I → A) (b : A) :
      drawMass p (Function.update x i b) * p i (x i) = drawMass p x * p i b := by
    unfold drawMass
    rw [← prod_erase_mul _ _ (mem_univ i), ← prod_erase_mul univ (fun j => p j (x j)) (mem_univ i)]
    have he : (∏ j ∈ univ.erase i, p j (Function.update x i b j)) =
        ∏ j ∈ univ.erase i, p j (x j) := by
      refine prod_congr rfl fun j hj => ?_
      rw [Function.update_of_ne (mem_erase.mp hj).1]
    rw [he, Function.update_self, mul_right_comm]
  calc
    _ = ∑ z, F z := by
      rw [Fintype.sum_prod_type]
      refine sum_congr rfl fun x _ => ?_
      simp only [F, ← sum_mul, ← mul_sum, hp, mul_one]
    _ = ∑ z, F (swapDraw i z) := ((swapDraw i).sum_comp F).symm
    _ = _ := by
      rw [Fintype.sum_prod_type, mul_sum]
      refine sum_congr rfl fun x _ => ?_
      change (∑ b, drawMass p (Function.update x i b) * p i (x i) *
        (if Function.update x i b i = a then g (Function.update x i b) else 0)) = _
      simp only [hw, Function.update_self, hg, mul_ite, mul_zero, sum_ite_eq', mem_univ, ite_true]
      ac_rfl

omit [Fintype I] in
private theorem evenIndicator_update (s : Finset I) (i : I) (hi : i ∉ s)
    (x : I → A) (b : A) : evenIndicator s (Function.update x i b) = evenIndicator s x := by
  have h (a : A) : labelCount s (Function.update x i b) a = labelCount s x a := by
    refine sum_congr rfl fun j hj => ?_
    rw [Function.update_of_ne (show j ≠ i from fun e => hi (e ▸ hj))]
  simp only [evenIndicator, h]

omit [Fintype I] in
private theorem evenIndicator_nonneg (s : Finset I) (x : I → A) : 0 ≤ evenIndicator s x := by
  unfold evenIndicator
  split <;> simp

/-- A fixed partner and a fixed common label factor out of the product law. -/
private theorem pairMass (p : I → A → ℝ) (hp : ∀ i, ∑ a, p i a = 1)
    (t : Finset I) (i : I) (hi : i ∉ t) (j : I) (hj : j ∈ t) (a : A) :
    (∑ x, drawMass p x * (if x i = a then
      if x j = a then evenIndicator (t.erase j) x else 0 else 0)) =
      p i a * (p j a * evenMass p (t.erase j)) := by
  rw [splitDraw p hp i a, splitDraw p hp j a]
  · rfl
  · exact evenIndicator_update _ _ (notMem_erase _ _)
  · intro x b
    rw [Function.update_of_ne (show j ≠ i from fun e => hi (e ▸ hj)),
      evenIndicator_update _ i (fun h => hi (mem_erase.mp h).2)]

omit [Fintype I] in
/-- An even tuple has a partner for `i`; deleting these two preserves evenness. -/
private theorem pairCover (s : Finset I) (i : I) (hi : i ∈ s) (x : I → A) :
    evenIndicator s x ≤ ∑ a : A, ∑ j ∈ s.erase i, if x i = a then
      if x j = a then evenIndicator ((s.erase i).erase j) x else 0 else 0 := by
  have hn (a : A) (j : I) : 0 ≤ (if x i = a then
      if x j = a then evenIndicator ((s.erase i).erase j) x else 0 else 0) := by
    split_ifs <;> first | exact le_rfl | exact evenIndicator_nonneg _ _
  by_cases h : ∀ a, labelCount s x a % 2 = 0
  · have hd (a : A) : labelCount s x a = (if x i = a then 1 else 0) +
        labelCount (s.erase i) x a := (add_sum_erase s _ hi).symm
    obtain ⟨j, hj, he⟩ : ∃ j ∈ s.erase i, x j = x i := by
      by_contra! hmiss
      have hz : labelCount (s.erase i) x (x i) = 0 :=
        sum_eq_zero fun l hl => ite_eq_right (hmiss l hl)
      simpa [hd, hz] using h (x i)
    have ht : ∀ a, labelCount ((s.erase i).erase j) x a % 2 = 0 := by
      intro a
      have ha := h a
      have hd' : labelCount (s.erase i) x a = (if x j = a then 1 else 0) +
          labelCount ((s.erase i).erase j) x a := (add_sum_erase _ _ hj).symm
      rw [hd, hd', he] at ha
      split at ha <;> omega
    refine le_trans ?_ (single_le_sum (f := fun a => ∑ j ∈ s.erase i, if x i = a then
      if x j = a then evenIndicator ((s.erase i).erase j) x else 0 else 0)
      (fun a _ => sum_nonneg fun l _ => hn a l) (mem_univ (x i)))
    refine le_trans ?_ (single_le_sum (fun l _ => hn (x i) l) hj)
    simp [evenIndicator, h, he, ht]
  · rw [evenIndicator, ite_eq_right h]
    exact sum_nonneg fun a _ => sum_nonneg fun j _ => hn a j

/-- Pair the first remaining position, summing over all possible partners.
The load bound is on the full set, so it remains valid at each recursive step. -/
theorem evenMass_le (p : I → A → ℝ) (hp : ∀ i a, 0 ≤ p i a)
    (hs : ∀ i, ∑ a, p i a = 1) {R : ℝ} (hR : 0 ≤ R)
    (hload : ∀ a, ∑ i, p i a ≤ R) (s : Finset I) (k : ℕ) (hc : s.card = 2 * k) :
    evenMass p s ≤ R ^ k := by
  induction k generalizing s with
  | zero =>
    have he : s = ∅ := card_eq_zero.mp (by simpa using hc)
    simp [he, evenMass, evenIndicator, labelCount, drawMass_sum p hs]
  | succ k ih =>
    obtain ⟨i, hi⟩ := card_pos.mp (show 0 < s.card by omega)
    let t := s.erase i
    have ht : t.card = s.card - 1 := card_erase_of_mem hi
    have hm (x : I → A) : 0 ≤ drawMass p x := prod_nonneg fun l _ => hp l _
    calc
      _ ≤ ∑ x, drawMass p x * ∑ a : A, ∑ j ∈ t, if x i = a then
          if x j = a then evenIndicator (t.erase j) x else 0 else 0 :=
        sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (pairCover s i hi x) (hm x)
      _ = ∑ a : A, ∑ j ∈ t, p i a * (p j a * evenMass p (t.erase j)) := by
        simp only [mul_sum]
        rw [sum_comm]
        refine sum_congr rfl fun a _ => ?_
        rw [sum_comm]
        exact sum_congr rfl fun j hj => pairMass p hs t i (notMem_erase _ _) j hj a
      _ ≤ ∑ a, p i a * (R * R ^ k) := by
        refine sum_le_sum fun a _ => ?_
        rw [← mul_sum]
        apply mul_le_mul_of_nonneg_left _ (hp i a)
        calc
          _ ≤ ∑ j ∈ t, p j a * R ^ k := by
            refine sum_le_sum fun j hj => mul_le_mul_of_nonneg_left (ih _ ?_) (hp j a)
            rw [card_erase_of_mem hj]
            omega
          _ ≤ _ := by
            rw [← sum_mul]
            exact mul_le_mul_of_nonneg_right ((sum_le_sum_of_subset_of_nonneg (subset_univ t)
              (fun j _ _ => hp j a)).trans (hload a)) (pow_nonneg hR k)
      _ = _ := by rw [← sum_mul, hs, one_mul, pow_succ']

/-- The parity vector indexes the set of labels of odd multiplicity. -/
def parityVector (x : I → A) (a : A) : ℕ := labelCount univ x a % 2

/-- Independent copies with the same (possibly inhomogeneous) row laws have
equal parity exactly when their concatenation has only even multiplicities. -/
theorem parityCollision_le (p : I → A → ℝ) (hp : ∀ i a, 0 ≤ p i a)
    (hs : ∀ i, ∑ a, p i a = 1) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hload : ∀ a, ∑ i, p i a ≤ ρ) :
    (∑ x, ∑ y, drawMass p x * drawMass p y *
      (if parityVector x = parityVector y then 1 else 0)) ≤
      (2 * ρ) ^ Fintype.card I := by
  let q : I ⊕ I → A → ℝ := Sum.elim p p
  have hq (i : I ⊕ I) (a : A) : 0 ≤ q i a := by cases i <;> apply hp
  have hqs (i : I ⊕ I) : ∑ a, q i a = 1 := by cases i <;> apply hs
  have hql (a : A) : ∑ i, q i a ≤ 2 * ρ := by
    rw [Fintype.sum_sum_type, two_mul]
    exact add_le_add (hload a) (hload a)
  refine le_trans (le_of_eq ?_) (evenMass_le q hq hqs (by positivity) hql univ
    (Fintype.card I) (by rw [card_univ, Fintype.card_sum, two_mul]))
  let e := Equiv.sumArrowEquivProdArrow I I A
  let _ : DecidableEq (I ⊕ I) := fun a b => Classical.propDecidable (a = b)
  unfold evenMass
  refine Eq.trans ?_ (e.symm.sum_comp (fun z => drawMass q z * evenIndicator univ z))
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  have hc (a : A) : labelCount univ (e.symm (x, y)) a =
      labelCount univ x a + labelCount univ y a := by
    unfold labelCount
    rw [Fintype.sum_sum_type]
    rfl
  have he : parityVector x = parityVector y ↔
      ∀ a, labelCount univ (e.symm (x, y)) a % 2 = 0 := by
    rw [funext_iff]
    apply forall_congr'
    intro a
    rw [hc]
    unfold parityVector
    omega
  have hm : drawMass q (e.symm (x, y)) = drawMass p x * drawMass p y := by
    unfold drawMass
    rw [Fintype.prod_sum_type]
    rfl
  simp only [hm, evenIndicator, he]

end

end SelectiveLookup
