module

public import Monomials
public import RationalQueries
public import SketchSearch

@[expose] public section

/-!
# The mass estimator of Theorem 4 through the Theorem 1 solver

For a level `j`, a label `u` and an integer `l`, one call of `ProductPanel.solve` is made on
`2n` fair bits (two words `a`, `b`; the second comparison reads `b` on the first `j` coordinates
and `a` on the others) with four comparisons: the original comparison twice, `H ≥ l` and
`H ≥ l + 1`, where `H = ∑_{i<j, u_i=1} (a_i + b_i)`.
-/

namespace ThresholdCounting.Sketch
open Finset ProductPanel

variable {n d : ℕ}

/-- Coordinates of the two words. -/
abbrev Pair (n : ℕ) := Fin n ⊕ Fin n

/-- The four comparisons of one call. -/
inductive Slot where
  | left | right | low | high
  deriving DecidableEq

instance : Fintype Slot :=
  ⟨{Slot.left, Slot.right, Slot.low, Slot.high}, fun s => by cases s <;> simp⟩

/-- Value of the polynomial given by an explicit monomial list. -/
def score (c : Cube) (P : List (Monomial (Fin n))) (x : Fin n → Bool) : ℚ :=
  ∑ m : Fin P.length, (P.get m).value c x

/-- The sign of the comparison `P(x) ≥ θ`, as a rational. -/
def signQ (c : Cube) (P : List (Monomial (Fin n))) (θ : ℚ) (x : Fin n → Bool) : ℚ :=
  if θ ≤ score c P x then 1 else -1

/-- The sign of the comparison `P(x) ≥ θ`. -/
def signOf (c : Cube) (P : List (Monomial (Fin n))) (θ : ℚ) (x : Fin n → Bool) : ℝ :=
  if θ ≤ score c P x then 1 else -1

lemma signOf_eq (c : Cube) (P : List (Monomial (Fin n))) (θ : ℚ) (x : Fin n → Bool) :
    signOf c P θ x = (signQ c P θ x : ℝ) := by
  unfold signOf signQ; split <;> simp

lemma signOf_cases (c : Cube) (P : List (Monomial (Fin n))) (θ : ℚ) (x : Fin n → Bool) :
    signOf c P θ x = 1 ∨ signOf c P θ x = -1 := by
  unfold signOf; split <;> simp

section Relabel
variable {I I' : Type}

/-- Rename the variables of a monomial. -/
def relabel (g : I → I') (m : Monomial I) : Monomial I' :=
  ⟨m.coeff, m.powers.map fun p => (g p.1, p.2)⟩

lemma relabel_value (c : Cube) (g : I → I') (m : Monomial I) (x : I' → Bool) :
    (relabel g m).value c x = m.value c (x ∘ g) := by
  simp [relabel, Monomial.value, List.map_map, Function.comp_def]

variable [DecidableEq I] [DecidableEq I']

lemma totalExponent_relabel {g : I → I'} (hg : Function.Injective g) (i : I) :
    ∀ l : List (I × ℕ), totalExponent (l.map fun p => (g p.1, p.2)) (g i) = totalExponent l i
  | [] => rfl
  | (k, e) :: l => by
    simp only [List.map_cons, totalExponent, totalExponent_relabel hg i l, hg.eq_iff]

omit [DecidableEq I] in
lemma totalExponent_relabel_none {g : I → I'} (i' : I') (h : ∀ i, g i ≠ i') :
    ∀ l : List (I × ℕ), totalExponent (l.map fun p => (g p.1, p.2)) i' = 0
  | [] => rfl
  | (k, e) :: l => by
    simp [totalExponent, totalExponent_relabel_none i' h l, Ne.symm (h k)]

variable [Fintype I] [Fintype I']

lemma relabel_support_card (c : Cube) {g : I → I'} (hg : Function.Injective g) (m : Monomial I) :
    ((relabel g m).support c).card ≤ (m.support c).card := by
  refine (card_le_card ?_).trans (card_image_le (f := g))
  intro i' hi'
  rw [Monomial.support, mem_filter] at hi'
  have hi2 : c.active (totalExponent (m.powers.map fun p => (g p.1, p.2)) i') = true := hi'.2
  by_cases h : ∃ i, g i = i'
  · obtain ⟨i, rfl⟩ := h
    rw [totalExponent_relabel hg] at hi2
    exact mem_image.mpr ⟨i, by simp [Monomial.support, hi2], rfl⟩
  · rw [not_exists] at h
    rw [totalExponent_relabel_none i' h] at hi2
    cases c <;> simp [Cube.active] at hi2

end Relabel

/-- The second copy reads the `b` word on the first `j` coordinates. -/
def mixMap (j : ℕ) (i : Fin n) : Pair n := if i.val < j then Sum.inr i else Sum.inl i

lemma mixMap_injective (j : ℕ) : Function.Injective (mixMap (n := n) j) := by
  intro i i' h
  unfold mixMap at h
  split_ifs at h <;> simp_all

lemma comp_mixMap (j : ℕ) (x : Pair n → Bool) :
    x ∘ mixMap j = mix (pre j) (x ∘ Sum.inl) (x ∘ Sum.inr) := by
  funext i
  by_cases h : i.val < j <;> simp [mixMap, mix, pre, h]

/-- The coordinates counted by `H`. -/
def onBit (j : ℕ) (u : Fin n → Bool) : Pair n → Bool :=
  Sum.elim (mask (pre j) u) (mask (pre j) u)

/-- `H`, as a natural number. -/
def Hn (j : ℕ) (u : Fin n → Bool) (x : Pair n → Bool) : ℕ :=
  ∑ k, if onBit j u k && x k then 1 else 0

/-- A summand that is identically zero. -/
def zeroFrac (d : ℕ) : LocalFraction (fun _ : Pair n => Bool) d :=
  ⟨⟨∅, by simp, fun _ => 0, fun _ _ _ => rfl⟩, 1, Nat.one_pos, 0, fun _ => by simp⟩

/-- One bit, switched on or off. -/
def bitFrac (d : ℕ) (hd : 1 ≤ d) (on : Bool) (k : Pair n) :
    LocalFraction (fun _ : Pair n => Bool) d :=
  ⟨⟨{k}, by simpa using hd, fun x => if on && x k then 1 else 0,
      fun x y h => by rw [h k (mem_singleton_self k)]⟩,
    1, Nat.one_pos, 1, fun x => by dsimp only; split <;> simp⟩

lemma zeroFrac_value (x : Pair n → Bool) : (zeroFrac (n := n) d).value x = 0 := by
  simp [zeroFrac, LocalFraction.value]

lemma bitFrac_value (hd : 1 ≤ d) (on : Bool) (k : Pair n) (x : Pair n → Bool) :
    (bitFrac d hd on k).value x = if on && x k then 1 else 0 := by
  simp only [bitFrac, LocalFraction.value]
  split <;> simp

variable (c : Cube) (P : List (Monomial (Fin n))) (θ : ℚ)
  (hd : ∀ m ∈ P, (m.support c).card ≤ d)

/-- The summands of the four scores. Scopes are at most `max 1 d`. -/
def terms (j : ℕ) (u : Fin n → Bool) :
    Slot → (Fin P.length ⊕ Pair n) → LocalFraction (fun _ : Pair n => Bool) (max 1 d)
  | .left, .inl m => (relabel Sum.inl (P.get m)).fraction c
      (((relabel_support_card c Sum.inl_injective _).trans (hd _ (List.get_mem P m))).trans
        (le_max_right 1 d))
  | .right, .inl m => (relabel (mixMap j) (P.get m)).fraction c
      (((relabel_support_card c (mixMap_injective j) _).trans (hd _ (List.get_mem P m))).trans
        (le_max_right 1 d))
  | .low, .inr k => bitFrac _ (le_max_left 1 d) (onBit j u k) k
  | .high, .inr k => bitFrac _ (le_max_left 1 d) (onBit j u k) k
  | .left, .inr _ => zeroFrac _
  | .right, .inr _ => zeroFrac _
  | .low, .inl _ => zeroFrac _
  | .high, .inl _ => zeroFrac _

/-- The four thresholds. -/
def thresholds (l : ℕ) : Slot → ℚ
  | .left => θ
  | .right => θ
  | .low => l
  | .high => l + 1

/-- The answers of the four comparisons on a pair of words. -/
def answers4 (j : ℕ) (u : Fin n → Bool) (l : ℕ) (x : Pair n → Bool) : Slot → Bool :=
  comparisons (J := fun _ : Slot => Fin P.length ⊕ Pair n) LocalFraction.value
    (terms c P hd j u) (thresholds θ l) x

lemma sum_terms_left (j : ℕ) (u : Fin n → Bool) (x : Pair n → Bool) :
    ∑ t, (terms c P hd j u .left t).value x = score c P (x ∘ Sum.inl) := by
  simp only [Fintype.sum_sum_type, terms, Monomial.fraction_value, relabel_value,
    zeroFrac_value, sum_const_zero, add_zero, score]

lemma sum_terms_right (j : ℕ) (u : Fin n → Bool) (x : Pair n → Bool) :
    ∑ t, (terms c P hd j u .right t).value x =
      score c P (mix (pre j) (x ∘ Sum.inl) (x ∘ Sum.inr)) := by
  simp only [Fintype.sum_sum_type, terms, Monomial.fraction_value, relabel_value,
    zeroFrac_value, sum_const_zero, add_zero, score, comp_mixMap]

lemma sum_bits (j : ℕ) (u : Fin n → Bool) (x : Pair n → Bool) :
    (∑ k, if onBit j u k && x k then (1 : ℚ) else 0) = (Hn j u x : ℚ) := by
  simp [Hn]

lemma sum_terms_low (j : ℕ) (u : Fin n → Bool) (x : Pair n → Bool) :
    ∑ t, (terms c P hd j u .low t).value x = (Hn j u x : ℚ) := by
  simp only [Fintype.sum_sum_type, terms, zeroFrac_value, sum_const_zero, zero_add,
    bitFrac_value]
  rw [← sum_bits, Fintype.sum_sum_type]

lemma sum_terms_high (j : ℕ) (u : Fin n → Bool) (x : Pair n → Bool) :
    ∑ t, (terms c P hd j u .high t).value x = (Hn j u x : ℚ) := by
  simp only [Fintype.sum_sum_type, terms, zeroFrac_value, sum_const_zero, zero_add,
    bitFrac_value]
  rw [← sum_bits, Fintype.sum_sum_type]

lemma answers4_left (j : ℕ) (u : Fin n → Bool) (l : ℕ) (x : Pair n → Bool) :
    answers4 c P θ hd j u l x .left = decide (θ ≤ score c P (x ∘ Sum.inl)) := by
  unfold answers4 comparisons
  apply decide_eq_decide.mpr
  rw [sum_terms_left]; rfl

lemma answers4_right (j : ℕ) (u : Fin n → Bool) (l : ℕ) (x : Pair n → Bool) :
    answers4 c P θ hd j u l x .right =
      decide (θ ≤ score c P (mix (pre j) (x ∘ Sum.inl) (x ∘ Sum.inr))) := by
  unfold answers4 comparisons
  apply decide_eq_decide.mpr
  rw [sum_terms_right]; rfl

lemma answers4_low (j : ℕ) (u : Fin n → Bool) (l : ℕ) (x : Pair n → Bool) :
    answers4 c P θ hd j u l x .low = decide (l ≤ Hn j u x) := by
  unfold answers4 comparisons
  apply decide_eq_decide.mpr
  rw [sum_terms_low]
  simp [thresholds]

lemma answers4_high (j : ℕ) (u : Fin n → Bool) (l : ℕ) (x : Pair n → Bool) :
    answers4 c P θ hd j u l x .high = decide (l + 1 ≤ Hn j u x) := by
  unfold answers4 comparisons
  apply decide_eq_decide.mpr
  rw [sum_terms_high]
  simp only [thresholds]
  norm_cast

/-- Explicit enumeration orders handed to the solver. -/
def ordFin (n : ℕ) : Order (Fin n) := ⟨List.finRange n, List.nodup_finRange n, List.mem_finRange⟩

def ordSum {α β : Type} (a : Order α) (b : Order β) : Order (α ⊕ β) where
  items := a.items.map Sum.inl ++ b.items.map Sum.inr
  unique := List.Nodup.append (a.unique.map Sum.inl_injective) (b.unique.map Sum.inr_injective)
    (by intro x hx hx'; simp only [List.mem_map] at hx hx'
        obtain ⟨_, _, rfl⟩ := hx; obtain ⟨_, _, h⟩ := hx'; exact Sum.inr_ne_inl h)
  all := by
    rintro (x | x)
    · simp [a.all x]
    · simp [b.all x]

def ordSlot : Order Slot :=
  ⟨[.left, .right, .low, .high], by decide, fun s => by cases s <;> simp⟩

def bools : Roster Bool := ⟨false, [true], by simp, fun b => by cases b <;> simp⟩

/-- **The single entry point to the Theorem 1 solver.** One call on `2n` fair bits with four
comparisons of scope at most `max 1 d`, at tolerance `ε`. -/
def solverCall (j : ℕ) (u : Fin n → Bool) (l : ℕ) (ε : ℚ) (he : 0 < ε) :=
  ProductPanel.solve (d := max 1 d) (fairLaw (I := Pair n)) (fun _ => bools)
    (ordSum (ordFin n) (ordFin n)) ordSlot
    (fun _ => ordSum (ordFin P.length) (ordSum (ordFin n) (ordFin n))) he
    (terms c P hd j u) (thresholds θ l)

/-- Certificate of one call: the certificate `ProductPanel.Accurate` of Theorem 1. -/
theorem solverCall_spec (j : ℕ) (u : Fin n → Bool) (l : ℕ) (ε : ℚ) (he : 0 < ε) (hr : ε ≤ 1) :
    Accurate (fairLaw (I := Pair n)) (answers4 c P θ hd j u l)
      (inputBits (withThreshold (terms c P hd j u) (thresholds θ l))) (max 1 d) ε
      (solverCall c P θ hd j u l ε he) :=
  solve_spec _ _ _ _ _ he hr _ _ (fun _ _ => by norm_num [fairLaw])
    (fun _ => by norm_num [fairLaw])

/-- Both product signs agree, on the slice `H = l`. -/
def plusEvent (a : Slot → Bool) : Bool := a .low && !a .high && (a .left == a .right)

/-- The product signs differ, on the slice `H = l`. -/
def minusEvent (a : Slot → Bool) : Bool := a .low && !a .high && (a .left != a .right)

/-- Difference of the two empirical frequencies on the list returned by one call. -/
def sliceEst (j : ℕ) (u : Fin n → Bool) (l : ℕ) (ε : ℚ) (he : 0 < ε) : ℚ :=
  eventFrequency (solverCall c P θ hd j u l ε he).1 (plusEvent ∘ answers4 c P θ hd j u l) -
    eventFrequency (solverCall c P θ hd j u l ε he).1 (minusEvent ∘ answers4 c P θ hd j u l)

/-- Tolerance of the calls at level `j`. -/
def tol (τ : ℚ) (j : ℕ) : ℚ := τ ^ 2 / (16 * (2 * j + 1))

lemma tol_pos {τ : ℚ} (hτ : 0 < τ) (j : ℕ) : 0 < tol τ j := by unfold tol; positivity

lemma tol_le_one {τ : ℚ} (hτ : 0 < τ) (hτ1 : τ ≤ 1) (j : ℕ) : tol τ j ≤ 1 := by
  unfold tol
  rw [div_le_one (by positivity)]
  have : (0 : ℚ) ≤ j := Nat.cast_nonneg j
  nlinarith

/-- The estimate of the mass above the `j`-prefix of `u`: one call for every `0 ≤ l ≤ 2j`. -/
def massEst (τ : ℚ) (hτ : 0 < τ) (j : ℕ) (u : Fin n → Bool) : ℚ :=
  ∑ l ∈ range (2 * j + 1), (-1) ^ l * sliceEst c P θ hd j u l (tol τ j) (tol_pos hτ j)

/-- Product of the two signs. -/
def corrQ (j : ℕ) (x : Pair n → Bool) : ℚ :=
  signQ c P θ (x ∘ Sum.inl) * signQ c P θ (mix (pre j) (x ∘ Sum.inl) (x ∘ Sum.inr))

lemma slice_true (j : ℕ) (u : Fin n → Bool) (l : ℕ) :
    eventMass (fairLaw (I := Pair n)) (plusEvent ∘ answers4 c P θ hd j u l) -
      eventMass (fairLaw (I := Pair n)) (minusEvent ∘ answers4 c P θ hd j u l) =
    ∑ x, wordMass (fairLaw (I := Pair n)) x * (if Hn j u x = l then corrQ c P θ j x else 0) := by
  unfold eventMass
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun x _ => ?_
  simp only [Function.comp, plusEvent, minusEvent, answers4_left, answers4_right, answers4_low,
    answers4_high, corrQ, signQ]
  rcases Nat.lt_trichotomy (Hn j u x) l with h | h | h
  · have h1 : ¬ l ≤ Hn j u x := by omega
    simp [h1, h.ne]
  · by_cases a1 : θ ≤ score c P (x ∘ Sum.inl) <;>
      by_cases a2 : θ ≤ score c P (mix (pre j) (x ∘ Sum.inl) (x ∘ Sum.inr)) <;>
      simp [h, a1, a2]
  · have h1 : l ≤ Hn j u x := by omega
    have h2 : l + 1 ≤ Hn j u x := by omega
    simp [h1, h2, h.ne']

lemma Hn_le (j : ℕ) (u : Fin n → Bool) (x : Pair n → Bool) : Hn j u x ≤ 2 * j := by
  unfold Hn
  rw [Fintype.sum_sum_type]
  have hcard : ((univ : Finset (Fin n)).filter fun i => i.val < j).card ≤ j := by
    have := card_le_card_of_injOn (s := (univ : Finset (Fin n)).filter fun i => i.val < j)
      (t := range j) Fin.val (fun i hi => by simpa using hi) (fun a _ b _ h => Fin.ext h)
    simpa using this
  have side (y : Fin n → Bool) :
      (∑ i, if mask (pre j) u i && y i then 1 else 0) ≤ j := by
    calc (∑ i, if mask (pre j) u i && y i then 1 else 0)
        ≤ ∑ i : Fin n, if i.val < j then 1 else 0 := sum_le_sum fun i _ => by
          by_cases h : i.val < j <;> simp [mask, pre, h]
          split <;> simp
      _ = ((univ : Finset (Fin n)).filter fun i => i.val < j).card := by simp
      _ ≤ j := hcard
  exact (add_le_add (side (x ∘ Sum.inl)) (side (x ∘ Sum.inr))).trans (by omega)

private lemma pow_ite_bit (b : Bool) :
    (-1 : ℝ) ^ (if b then 1 else 0 : ℕ) = if b then -1 else 1 := by
  cases b <;> simp

lemma sign_Hn (j : ℕ) (u : Fin n → Bool) (x : Pair n → Bool) :
    ((-1 : ℝ)) ^ Hn j u x =
      chi (mask (pre j) u) (x ∘ Sum.inl) * chi (mask (pre j) u) (x ∘ Sum.inr) := by
  unfold Hn chi
  rw [← prod_pow_eq_pow_sum, Fintype.prod_sum_type]
  congr 1 <;> exact prod_congr rfl fun i _ => pow_ite_bit _

/-- The exact quantity estimated at level `j`. -/
def trueQ (j : ℕ) (u : Fin n → Bool) : ℚ :=
  ∑ x, wordMass (fairLaw (I := Pair n)) x * corrQ c P θ j x * (-1) ^ Hn j u x

lemma sum_slices (j : ℕ) (u : Fin n → Bool) :
    ∑ l ∈ range (2 * j + 1), (-1 : ℚ) ^ l *
      (∑ x, wordMass (fairLaw (I := Pair n)) x * (if Hn j u x = l then corrQ c P θ j x else 0)) =
    trueQ c P θ j u := by
  unfold trueQ
  simp_rw [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_eq_single (Hn j u x)]
  · simp; ring
  · intro l _ hl
    simp [Ne.symm hl]
  · intro h
    exact absurd (mem_range.mpr (Nat.lt_succ_of_le (Hn_le j u x))) h

lemma wordMass_fair (x : Pair n → Bool) :
    ((wordMass (fairLaw (I := Pair n)) x : ℚ) : ℝ) = 1 / (cubeSize (Fin n) * cubeSize (Fin n)) := by
  simp only [wordMass, fairLaw, prod_const, card_univ, Fintype.card_sum, Fintype.card_fin,
    cubeSize]
  push_cast
  rw [pow_add, one_div_pow]
  field_simp

/-- **Finding large coefficients**: the estimated quantity is the prefix mass. -/
theorem trueQ_eq_mass (j : ℕ) (u : Fin n → Bool) :
    ((trueQ c P θ j u : ℚ) : ℝ) = mass (signOf c P θ) (pre j) u := by
  rw [mass_eq_correlation, trueQ, Rat.cast_sum, eq_div_iff
    (mul_pos cubeSize_pos cubeSize_pos).ne', sum_mul]
  have e := Fintype.sum_equiv (Equiv.sumArrowEquivProdArrow (Fin n) (Fin n) Bool)
    (fun x : Pair n → Bool => signOf c P θ (x ∘ Sum.inl) *
        signOf c P θ (mix (pre j) (x ∘ Sum.inl) (x ∘ Sum.inr)) *
      (chi (mask (pre j) u) (x ∘ Sum.inl) * chi (mask (pre j) u) (x ∘ Sum.inr)))
    (fun p : (Fin n → Bool) × (Fin n → Bool) => signOf c P θ p.1 *
        signOf c P θ (mix (pre j) p.1 p.2) *
      (chi (mask (pre j) u) p.1 * chi (mask (pre j) u) p.2))
    (fun x => rfl)
  rw [Fintype.sum_prod_type] at e
  rw [← e]
  refine sum_congr rfl fun x _ => ?_
  push_cast
  rw [wordMass_fair, sign_Hn, corrQ]
  push_cast
  rw [← signOf_eq, ← signOf_eq]
  have := (mul_pos (cubeSize_pos (I := Fin n)) (cubeSize_pos (I := Fin n))).ne'
  generalize cubeSize (Fin n) * cubeSize (Fin n) = N2 at this ⊢
  field_simp

/-- The estimator built from the Theorem 1 solver meets the accuracy needed by the search:
tolerance `τ²/(16(2j+1))` per call gives total error at most `τ²/4`. -/
theorem massEst_accurate {τ : ℚ} (hτ : 0 < τ) (hτ1 : τ ≤ 1) :
    EstimatorAccurate (massEst c P θ hd τ hτ) (signOf c P θ) τ := by
  intro j _ u
  rw [← trueQ_eq_mass, ← Rat.cast_sub, ← Rat.cast_abs]
  have goal : |massEst c P θ hd τ hτ j u - trueQ c P θ j u| ≤ τ ^ 2 / 4 := by
    rw [← sum_slices, massEst, ← sum_sub_distrib]
    have slice (l : ℕ) : |(-1 : ℚ) ^ l * sliceEst c P θ hd j u l (tol τ j) (tol_pos hτ j) -
        (-1) ^ l * (∑ x, wordMass (fairLaw (I := Pair n)) x *
          (if Hn j u x = l then corrQ c P θ j x else 0))| ≤ 3 * tol τ j / 2 := by
      rw [← mul_sub, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, ← slice_true c P θ hd,
        sliceEst]
      have h := (solverCall_spec c P θ hd j u l (tol τ j) (tol_pos hτ j)
        (tol_le_one hτ hτ1 j)).2.2.1
      have hp := abs_le.mp (h plusEvent).2
      have hm := abs_le.mp (h minusEvent).2
      rw [abs_le]
      constructor <;> linarith [hp.1, hp.2, hm.1, hm.2]
    calc |∑ l ∈ range (2 * j + 1), ((-1 : ℚ) ^ l *
            sliceEst c P θ hd j u l (tol τ j) (tol_pos hτ j) -
          (-1) ^ l * (∑ x, wordMass (fairLaw (I := Pair n)) x *
            (if Hn j u x = l then corrQ c P θ j x else 0)))|
        ≤ ∑ _l ∈ range (2 * j + 1), 3 * tol τ j / 2 :=
          (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun l _ => slice l)
      _ = (2 * j + 1) * (3 * tol τ j / 2) := by
          rw [sum_const, card_range, nsmul_eq_mul]; push_cast; ring
      _ = 3 * τ ^ 2 / 32 := by
          unfold tol
          have : (2 * (j : ℚ) + 1) ≠ 0 := by positivity
          field_simp
          ring
      _ ≤ τ ^ 2 / 4 := by nlinarith [sq_nonneg τ]
  have := (Rat.cast_le (K := ℝ)).mpr goal
  push_cast at this ⊢
  exact this

end ThresholdCounting.Sketch
