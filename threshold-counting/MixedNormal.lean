module

public import MixedHypothesis

@[expose] public section

/-!
# Input normalization of Theorem 6

Paper, Theorem 6: "Orient each comparison as a weak or strict lower bound, subtract its threshold
and clear denominators by a positive multiple. For a strict test subtract one *after* clearing.
Combine identical masks, using one coefficient vector across the comparisons and absorbing the
empty mask into the constants. The answers are then `S_i ≥ 0` for integer scores
`S_i(x) = Σ_j T_ij(x) + Σ_a c_ia χ_a(x)`. Use `U_i, b_i, B` as in Theorem 1 ... For a nonnegative
integer `q` exempt a mask from the read bound if `2 c_ia / 2^{b_i} ∈ 2^{-q} ℤ` for every `i`.
Suppose each bit occurs in at most `R` distinct nonexempt masks in the whole family."

`MixedInput` is the raw input: per comparison `i`, rational tables `tab i j` of scope at most `d`,
a list of parity terms `(mask, rational coefficient)` (masks may repeat or be empty), a rational
threshold and an orientation (`strict`). `answer` is the original comparison.

The normalized data: `den i` (product of all denominators of comparison `i`), the cleared table
scores `score i` (index `none` is the constant: minus the cleared threshold, plus the cleared
empty-mask coefficients, minus one for a strict test), the list of distinct nonempty masks
`maskList` (one index type `Mk` for the whole family), the integer coefficients `coef`, the bound
`bound i` (sum of the local absolute bounds), the code width `width i = extraBits (bound i)` (the
paper's `b_i` is `width i + 2`, as in `ClockTheorem1`), the exempt masks `exempt q` and the
read bound `ReadBound q R`.

Main statement: `answers_eq` — the normalized integer comparisons `S_i ≥ 0` (`mixedScore`) have
exactly the original answers, for every word.
-/


namespace ThresholdCounting.Mixed
open Finset ParityScope ProductPanel

/-- Raw input of Theorem 6 on bits indexed by `I`, with comparisons indexed by `K`. -/
structure MixedInput (I K : Type) (J : K → Type) (d : ℕ) where
  tab : ∀ i, J i → RationalTable (fun _ : I => Bool) d
  par : K → List (Finset I × ℚ)
  thr : K → ℚ
  strict : K → Bool

/-- `D * q` as an integer when `q.den ∣ D`. -/
def scale (q : ℚ) (D : ℕ) : ℤ := q.num * (D / q.den : ℕ)

lemma scale_cast {q : ℚ} {D : ℕ} (h : q.den ∣ D) : (scale q D : ℚ) = D * q := by
  unfold scale
  rw [Int.cast_mul, Int.cast_natCast, Nat.cast_div h (by exact_mod_cast q.den_pos.ne')]
  conv_rhs => rw [← Rat.num_div_den q]
  have : (q.den : ℚ) ≠ 0 := by exact_mod_cast q.den_pos.ne'
  field_simp

/-- Sum of rational multiples of parity signs. -/
def parSum {I : Type} (l : List (Finset I × ℚ)) (x : Bits I) : ℚ :=
  (l.map fun t => t.2 * (chi t.1 x : ℚ)).sum

namespace MixedInput
variable {I K : Type} [Fintype I] [DecidableEq I] [Fintype K] [DecidableEq K]
  {J : K → Type} [∀ i, Fintype (J i)] {d : ℕ} (P : MixedInput I K J d)

/-- The original sum of comparison `i`. -/
def total (x : Bits I) (i : K) : ℚ := (∑ j, (P.tab i j).value x) + parSum (P.par i) x

/-- The original answer: `thr < total` for a strict test, `thr ≤ total` otherwise. -/
def answer (x : Bits I) (i : K) : Bool :=
  if P.strict i then decide (P.thr i < P.total x i) else decide (P.thr i ≤ P.total x i)

/-- The positive multiple clearing all denominators of comparison `i`. -/
def den (i : K) : ℕ :=
  (∏ j, (P.tab i j).den) * (P.thr i).den * ((P.par i).map fun t => t.2.den).prod

omit [Fintype I] [Fintype K] [DecidableEq K] in
lemma den_pos (i : K) : 0 < P.den i := by
  unfold den
  refine Nat.mul_pos (Nat.mul_pos (prod_pos fun j _ => (P.tab i j).den_pos) (P.thr i).den_pos) ?_
  apply List.prod_pos
  intro n hn
  obtain ⟨t, _, rfl⟩ := List.mem_map.mp hn
  exact t.2.den_pos

omit [Fintype I] [Fintype K] [DecidableEq K] in
lemma tab_dvd (i : K) (j : J i) : (P.tab i j).den ∣ P.den i := by
  unfold den
  exact Dvd.dvd.mul_right (Dvd.dvd.mul_right (dvd_prod_of_mem (fun j => (P.tab i j).den) (mem_univ j)) _) _

omit [Fintype I] [Fintype K] [DecidableEq K] in
lemma thr_dvd (i : K) : (P.thr i).den ∣ P.den i := by
  unfold den
  exact Dvd.dvd.mul_right (Dvd.intro_left _ rfl) _

omit [Fintype I] [Fintype K] [DecidableEq K] in
lemma par_dvd (i : K) {t : Finset I × ℚ} (ht : t ∈ P.par i) : t.2.den ∣ P.den i := by
  unfold den
  exact Dvd.dvd.mul_left (List.dvd_prod (List.mem_map.mpr ⟨t, ht, rfl⟩)) _

/-- Cleared table summand `j` of comparison `i`. -/
def tabScore (i : K) (j : J i) : LocalScore (fun _ : I => Bool) d :=
  let t := (P.tab i j).fraction
  ⟨t.num.scope, t.num.size, fun x => t.num.value x * (P.den i / t.den : ℕ),
    fun x y h => by simp only [t.num.localValue x y h]⟩

omit [Fintype I] [Fintype K] [DecidableEq K] in
lemma tabScore_cast (i : K) (j : J i) (x : Bits I) :
    ((P.tabScore i j).value x : ℚ) = P.den i * (P.tab i j).value x := by
  have h := (P.tab i j).fraction_value x
  have hd : (P.tab i j).den ∣ P.den i := P.tab_dvd i j
  have hp : (0 : ℚ) < (P.tab i j).den := by exact_mod_cast (P.tab i j).den_pos
  have e : (P.tab i j).fraction.den = (P.tab i j).den := rfl
  simp only [tabScore, Int.cast_mul, Int.cast_natCast, e]
  rw [Nat.cast_div hd hp.ne', ← h]
  simp only [LocalFraction.value, e]
  field_simp

/-- The constant: minus the cleared threshold, plus the cleared empty-mask coefficients, minus
one for a strict test (subtracted after clearing). -/
def constant (i : K) : ℤ :=
  -scale (P.thr i) (P.den i) + (((P.par i).filter fun t => t.1 = ∅).map
    fun t => scale t.2 (P.den i)).sum - (if P.strict i then 1 else 0)

/-- Table summands of the normalized score; `none` is the constant. -/
def score (i : K) : Option (J i) → LocalScore (fun _ : I => Bool) d
  | none => ⟨∅, by simp, fun _ => P.constant i, fun _ _ _ => rfl⟩
  | some j => P.tabScore i j

section Masks
variable (ko : Order K)

/-- The distinct nonempty masks of the whole family, in input order. -/
def maskList : List (Finset I) :=
  ((ko.items.flatMap fun i => (P.par i).map Prod.fst).filter fun a => a ≠ ∅).dedup

/-- One index per distinct nonempty mask. -/
abbrev Mk := Fin (P.maskList ko).length

def mask (a : P.Mk ko) : Finset I := (P.maskList ko).get a

/-- The merged integer coefficient of mask `a` in comparison `i`. -/
def coef (i : K) (a : P.Mk ko) : ℤ :=
  (((P.par i).filter fun t => t.1 = P.mask ko a).map fun t => scale t.2 (P.den i)).sum

omit [Fintype I] [Fintype K] [DecidableEq K] [(i : K) → Fintype (J i)] in
lemma maskList_nodup : (P.maskList ko).Nodup := List.nodup_dedup _

omit [Fintype I] [Fintype K] [DecidableEq K] [(i : K) → Fintype (J i)] in
lemma mem_maskList (i : K) {t : Finset I × ℚ} (ht : t ∈ P.par i) (hne : t.1 ≠ ∅) :
    t.1 ∈ P.maskList ko := by
  unfold maskList
  rw [List.mem_dedup, List.mem_filter]
  refine ⟨List.mem_flatMap.mpr ⟨i, ko.all i, List.mem_map.mpr ⟨t, ht, rfl⟩⟩, by simpa using hne⟩

omit [Fintype I] [Fintype K] [DecidableEq K] [(i : K) → Fintype (J i)] in
/-- Regrouping a list of terms by the distinct masks. -/
lemma regroup {α : Type} [AddCommMonoid α] (l : List (Finset I × ℚ)) (h : Finset I × ℚ → α)
    (hl : ∀ t ∈ l, t.1 ≠ ∅ → t.1 ∈ P.maskList ko) :
    (l.map h).sum = ((l.filter fun t => t.1 = ∅).map h).sum +
      ∑ a : P.Mk ko, ((l.filter fun t => t.1 = P.mask ko a).map h).sum := by
  induction l with
  | nil => simp
  | cons t l ih =>
    have ih' := ih fun s hs => hl s (List.mem_cons_of_mem _ hs)
    by_cases he : t.1 = ∅
    · have hz (a : P.Mk ko) : ¬ (t.1 = P.mask ko a) := by
        intro e
        have hm : P.mask ko a ∈ P.maskList ko := List.get_mem _ _
        unfold maskList at hm
        rw [List.mem_dedup, List.mem_filter] at hm
        exact (by simpa using hm.2 : P.mask ko a ≠ ∅) (e ▸ he)
      have e1 (a : P.Mk ko) : ((t :: l).filter fun s => s.1 = P.mask ko a) =
          l.filter fun s => s.1 = P.mask ko a :=
        List.filter_cons_of_neg (by simpa using hz a)
      rw [List.filter_cons_of_pos (by simpa using he)]
      simp only [e1, List.map_cons, List.sum_cons, ih']
      abel
    · obtain ⟨a0, ha0⟩ := List.mem_iff_get.mp (hl t (by simp) he)
      have hiff (a : P.Mk ko) : t.1 = P.mask ko a ↔ a = a0 := by
        constructor
        · intro e
          exact (P.maskList_nodup ko).get_inj_iff.mp
            (show (P.maskList ko).get a = (P.maskList ko).get a0 from e.symm.trans ha0.symm)
        · rintro rfl; exact ha0.symm
      have e0 : ((t :: l).filter fun s => s.1 = ∅) = l.filter fun s => s.1 = ∅ :=
        List.filter_cons_of_neg (by simpa using he)
      have e1 (a : P.Mk ko) : (((t :: l).filter fun s => s.1 = P.mask ko a).map h).sum =
          (if a0 = a then h t else 0) + ((l.filter fun s => s.1 = P.mask ko a).map h).sum := by
        by_cases ha : a = a0
        · rw [List.filter_cons_of_pos (by simpa using (hiff a).mpr ha)]
          simp [ha]
        · rw [List.filter_cons_of_neg (by simpa using fun e => ha ((hiff a).mp e))]
          simp [Ne.symm ha]
      rw [e0]
      simp only [e1, sum_add_distrib, sum_ite_eq, mem_univ, ite_true, List.map_cons, List.sum_cons, ih']
      abel

end Masks

/-- The normalized integer score `S_i`. -/
def S (ko : Order K) (x : Bits I) (i : K) : ℤ := mixedScore P.score (P.mask ko) (P.coef ko) x i

omit [Fintype I] [Fintype K] [DecidableEq K] in
lemma S_cast (ko : Order K) (x : Bits I) (i : K) :
    (P.S ko x i : ℚ) = P.den i * (P.total x i - P.thr i) - (if P.strict i then 1 else 0) := by
  have hreg := P.regroup ko (P.par i) (fun t => (scale t.2 (P.den i) : ℚ) * chi t.1 x)
    (fun t ht hne => P.mem_maskList ko i ht hne)
  have hpar : (P.den i : ℚ) * parSum (P.par i) x =
      ((P.par i).map fun t => (scale t.2 (P.den i) : ℚ) * chi t.1 x).sum := by
    unfold parSum
    rw [← List.sum_map_mul_left]
    congr 1
    refine List.map_congr_left fun t ht => ?_
    rw [scale_cast (P.par_dvd i ht)]
    ring
  have hempty : (((P.par i).filter fun t => t.1 = ∅).map
      fun t => (scale t.2 (P.den i) : ℚ) * chi t.1 x).sum =
      ((((P.par i).filter fun t => t.1 = ∅).map fun t => scale t.2 (P.den i)).sum : ℤ) := by
    rw [Int.cast_list_sum, List.map_map]
    congr 1
    refine List.map_congr_left fun t ht => ?_
    have : t.1 = ∅ := by simpa using (List.mem_filter.mp ht).2
    simp [this, chi]
  have hmask (a : P.Mk ko) : (((P.par i).filter fun t => t.1 = P.mask ko a).map
      fun t => (scale t.2 (P.den i) : ℚ) * chi t.1 x).sum =
      (P.coef ko i a : ℚ) * chi (P.mask ko a) x := by
    unfold coef
    rw [Int.cast_list_sum, List.map_map, ← List.sum_map_mul_right]
    congr 1
    refine List.map_congr_left fun t ht => ?_
    have : t.1 = P.mask ko a := by simpa using (List.mem_filter.mp ht).2
    simp [this]
  rw [hempty] at hreg
  simp only [hmask] at hreg
  have hsc : (scale (P.thr i) (P.den i) : ℚ) = P.den i * P.thr i := scale_cast (P.thr_dvd i)
  simp only [S, mixedScore, scores, Fintype.sum_option, score, Int.cast_add, Int.cast_sum,
    Int.cast_mul, tabScore_cast, constant, Int.cast_sub, Int.cast_neg, hsc, total, mul_add,
    mul_sub, ← mul_sum]
  rw [hpar, hreg]
  split <;> simp <;> ring

omit [Fintype I] [Fintype K] [DecidableEq K] in
/-- **Normalization.** The integer comparisons `S_i ≥ 0` have exactly the original answers. -/
theorem answers_eq (ko : Order K) (x : Bits I) : answers (P.S ko x) = P.answer x := by
  funext i
  have h := P.S_cast ko x i
  have hp : (0 : ℚ) < P.den i := by exact_mod_cast P.den_pos i
  unfold answers answer
  by_cases hs : P.strict i
  · simp only [hs, ↓reduceIte] at h ⊢
    apply decide_eq_decide.mpr
    rw [← sub_pos, ← mul_pos_iff_of_pos_left hp]
    constructor
    · intro hz
      have : (0 : ℚ) ≤ P.S ko x i := by exact_mod_cast hz
      linarith
    · intro hz
      have h1 : (-1 : ℚ) < P.S ko x i := by linarith
      have h2 : (-1 : ℤ) < P.S ko x i := by exact_mod_cast h1
      omega
  · simp only [hs, Bool.false_eq_true, ↓reduceIte, sub_zero] at h ⊢
    apply decide_eq_decide.mpr
    have e : (0 ≤ P.S ko x i) ↔ (0 : ℚ) ≤ P.S ko x i := by exact_mod_cast Iff.rfl
    rw [e, h, mul_nonneg_iff_of_pos_left hp, sub_nonneg]

/-! ### Widths, exemption and read bound -/

section Widths
variable (ko : Order K)

/-- `U_i`: the sum of the local absolute bounds (constant, tables, merged parity coefficients). -/
def bound (i : K) : ℕ :=
  (P.constant i).natAbs + (∑ j, (P.tab i j).fraction.cap * (P.den i / (P.tab i j).den)) +
    ∑ a : P.Mk ko, (P.coef ko i a).natAbs

/-- Code width; the paper's `b_i` is `width i + 2`, i.e. the least `b ≥ 2` with `2^b > 2 U_i`. -/
def width (i : K) : ℕ := extraBits (P.bound ko i)

omit [Fintype I] [Fintype K] [DecidableEq K] in
lemma S_natAbs (x : Bits I) (i : K) : (P.S ko x i).natAbs ≤ P.bound ko i := by
  have hc (a : P.Mk ko) : (P.coef ko i a * chi (P.mask ko a) x).natAbs = (P.coef ko i a).natAbs := by
    rcases chi_sign (P.mask ko a) x with e | e <;> simp [e]
  have ht (j : J i) : ((P.tabScore i j).value x).natAbs ≤
      (P.tab i j).fraction.cap * (P.den i / (P.tab i j).den) := by
    simp only [tabScore, Int.natAbs_mul, Int.natAbs_natCast]
    exact Nat.mul_le_mul_right _ ((P.tab i j).fraction.bound x)
  unfold S mixedScore scores bound
  rw [Fintype.sum_option]
  refine (Int.natAbs_add_le _ _).trans (Nat.add_le_add ((Int.natAbs_add_le _ _).trans
    (Nat.add_le_add le_rfl ((Int.natAbs_sum_le _ _).trans (sum_le_sum fun j _ => ht j))))
    ((Int.natAbs_sum_le _ _).trans (sum_le_sum fun a _ => (hc a).le)))

omit [Fintype I] [Fintype K] [DecidableEq K] in
lemma S_lt (x : Bits I) (i : K) : |P.S ko x i| < half (P.width ko i) := by
  rw [← Int.natCast_natAbs, Nat.cast_lt]
  exact lt_of_le_of_lt (P.S_natAbs ko x i) (extraBits_half _)

/-- Exempt masks at grid depth `q`: `2 c_ia / 2^{b_i} ∈ 2^{-q} ℤ` for every comparison. -/
def exempt (q : ℕ) : Finset (P.Mk ko) :=
  univ.filter fun a => ∀ i, ((2 : ℚ) ^ q * (2 * (P.coef ko i a : ℚ) / (2 * half (P.width ko i)))).den = 1

/-- Each bit occurs in at most `R` distinct nonexempt masks of the whole family. -/
def ReadBound (q R : ℕ) : Prop :=
  ∀ y : I, #{a | a ∉ P.exempt ko q ∧ y ∈ P.mask ko a} ≤ R

lemma grid_of_den {q : ℕ} {u : ℚ} (h : ((2 : ℚ) ^ q * u).den = 1) : Grid q u :=
  ⟨((2 : ℚ) ^ q * u).num, ((Rat.den_eq_one_iff _).mp h).symm⟩

omit [Fintype I] [DecidableEq K] in
lemma exempt_grid {q : ℕ} {a : P.Mk ko} (ha : a ∈ P.exempt ko q) (i : K) :
    Grid q (2 * (P.coef ko i a : ℚ) / (2 * half (P.width ko i))) :=
  grid_of_den ((mem_filter.mp ha).2 i)

end Widths

end MixedInput
end ThresholdCounting.Mixed
