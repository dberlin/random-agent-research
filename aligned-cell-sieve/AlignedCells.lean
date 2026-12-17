import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Union
import Mathlib.Data.Int.Interval
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! An operator inequality for aligned binary cells. The input is an ordinary
weighted translation bound on the ambient interval, not a bound on cells.
The ternary tree has one independent real coefficient per signed digit word.
All statements use finite sums; negative shifts use integer indices. -/
namespace AlignedCells
open Finset
noncomputable section

abbrev Signal := ℤ → ℝ

def energy (H : Finset ℤ) (F : Signal) := ∑ x ∈ H, (F x)^2

def combine (d : ℤ) (a b c : ℝ) (F : Signal) : Signal :=
  fun x => a * F (x-d) + b * F x + c * F (x+d)

def plus (d : ℤ) := combine d (1/6) (2/3) (1/6)
def minus (d : ℤ) := combine d (-1/6) 0 (1/6)

def cells : List ℤ → Signal → Signal
  | [], F => F
  | d :: ds, F => fun x => (cells ds F x + cells ds F (x+d))/2

def extend (H : Finset ℤ) (d : ℤ) := H ∪ H.image (· + d)

/-- At each stride, the lower and upper halves are disjoint. At the end all
positions belong to the ambient summation domain. -/
def Aligned (N : Finset ℤ) : List ℤ → Finset ℤ → Prop
  | [], H => H ⊆ N
  | d :: ds, H => Disjoint H (H.image (· + d)) ∧ Aligned N ds (extend H d)

/-- Generates exactly the signed-digit weighted translates, recording the
sum of squares of the leaf weights (before possible shift collisions). -/
inductive Weighted (F : Signal) : List ℤ → Signal → ℝ → Prop where
  | leaf (a : ℝ) : Weighted F [] (fun x => a * F x) (a^2)
  | node {ds : List ℤ} (d : ℤ) {U V W : Signal} {u v w : ℝ} :
      Weighted F ds U u → Weighted F ds V v → Weighted F ds W w →
      Weighted F (d :: ds) (fun x => U (x-d) + V x + W (x+d)) (u+v+w)

def Ambient (N : Finset ℤ) (ds : List ℤ) (F : Signal) (K : ℝ) :=
  ∀ U w, Weighted F ds U w → energy N U ≤ K * w

variable {N H : Finset ℤ} {ds : List ℤ} {F U : Signal} {d : ℤ} {K w : ℝ}

/-- Tensoring with one more filter multiplies its coefficient energy. -/
theorem lift_weight {a b c : ℝ} (h : Weighted (combine d a b c F) ds U w) :
    Weighted F (ds ++ [d]) U ((a^2+b^2+c^2)*w) := by
  induction h with
  | leaf r =>
    have he : (fun x => r * combine d a b c F x) =
        (fun x => r*a*F (x-d) + r*b*F x + r*c*F (x+d)) := by
      funext x; unfold combine; ring
    rw [he, show (a^2+b^2+c^2)*r^2 = (r*a)^2+(r*b)^2+(r*c)^2 by ring]
    exact Weighted.node d (.leaf _) (.leaf _) (.leaf _)
  | node t _ _ _ hu hv hw =>
    rw [mul_add, mul_add]
    exact Weighted.node t hu hv hw

theorem ambient_filter (h : Ambient N (ds ++ [d]) F K) (a b c : ℝ) :
    Ambient N ds (combine d a b c F) (K * (a^2+b^2+c^2)) := by
  intro U w hw
  rw [mul_assoc]
  exact h _ _ (lift_weight hw)

theorem cells_filter (ds : List ℤ) (d : ℤ) (a b c : ℝ) (F : Signal) :
    cells ds (combine d a b c F) = combine d a b c (cells ds F) := by
  induction ds with
  | nil => rfl
  | cons t ts ih =>
    funext x
    simp only [cells, ih, combine]
    rw [show x+t-d = x-d+t by omega, show x+t+d = x+d+t by omega]
    ring

theorem filter_identity (d : ℤ) (F : Signal) (x : ℤ) :
    F x + F (x+d) = plus d F x + plus d F (x+d) + (minus d F x - minus d F (x+d)) := by
  simp only [plus, minus, combine, add_sub_cancel_right]
  ring

private theorem split_square (u v w z : ℝ) :
    ((u+v+(w-z))/2)^2 ≤ (2/3)*(u^2+v^2) + 2*(w^2+z^2) := by
  linarith [sq_nonneg (u-v), sq_nonneg (w+z), sq_nonneg (u+v-3*(w-z))]

theorem extend_energy (h : Disjoint H (H.image (· + d))) (F : Signal) :
    energy (extend H d) F = ∑ x ∈ H, ((F x)^2 + (F (x+d))^2) := by
  unfold energy extend
  rw [sum_union h, sum_image, sum_add_distrib]
  exact fun _ _ _ _ he => add_right_cancel he

/-- A single split, including the exact constants in the squared-norm form. -/
theorem split_energy (h : Disjoint H (H.image (· + d))) (ds : List ℤ) (F : Signal) :
    energy H (cells (d :: ds) F) ≤ (2/3) * energy (extend H d) (cells ds (plus d F)) +
      2 * energy (extend H d) (cells ds (minus d F)) := by
  rw [extend_energy h, extend_energy h, mul_sum, mul_sum, ← sum_add_distrib]
  unfold energy
  apply sum_le_sum
  intro x _
  simp only [cells, plus, minus, cells_filter]
  rw [filter_identity d (cells ds F) x]
  exact split_square _ _ _ _

/-- Squared cell averages, summed only over aligned anchors. -/
theorem aligned_energy (ha : Aligned N ds H) (h : Ambient N ds.reverse F K) :
    energy H (cells ds F) ≤ (4/9 : ℝ)^ds.length * K := by
  induction ds generalizing H F K with
  | nil =>
    have bound := h _ _ (Weighted.leaf 1)
    simp only [one_mul, one_pow, mul_one] at bound
    simp only [cells, List.length_nil, pow_zero, one_mul]
    exact (sum_le_sum_of_subset_of_nonneg ha (fun _ _ _ => sq_nonneg _)).trans bound
  | cons d ds ih =>
    rw [List.reverse_cons] at h
    obtain ⟨disj, rest⟩ := ha
    have hp := ih rest (ambient_filter h (1/6) (2/3) (1/6))
    have hm := ih rest (ambient_filter h (-1/6) 0 (1/6))
    apply (split_energy disj ds F).trans
    unfold plus minus
    rw [List.length_cons, pow_succ]
    linarith

/-- Mean-square estimate with denominators cleared. For a tiling, N has
2^s times as many points as H, and the normalized factor is (8/9)^s. -/
theorem aligned_mean (ha : Aligned N ds H) {C : ℝ}
    (tiling : N.card = 2^ds.length * H.card)
    (h : Ambient N ds.reverse F (C * N.card)) :
    energy H (cells ds F) ≤ (8/9 : ℝ)^ds.length * C * H.card := by
  apply (aligned_energy ha h).trans
  rw [tiling, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat,
    show (8/9 : ℝ) = (4/9)*2 by ring, mul_pow]
  exact le_of_eq (by ring)

/-- All tests pass simultaneously away from a small set of cells. -/
theorem bad_cells {ι : Type} (tests : Finset ι) (G : ι → Signal) (τ C : ℝ)
    (ha : Aligned N ds H) (tiling : N.card = 2^ds.length * H.card)
    (h : ∀ i ∈ tests, Ambient N ds.reverse (G i) (C * N.card)) :
    let bad := tests.biUnion fun i => H.filter fun x => τ^2 ≤ (cells ds (G i) x)^2
    (bad.card : ℝ) * τ^2 ≤ tests.card * ((8/9 : ℝ)^ds.length * C * H.card) := by
  classical
  let A (i : ι) := H.filter fun x => τ^2 ≤ (cells ds (G i) x)^2
  have single (i : ι) (hi : i ∈ tests) :
      (A i).card * τ^2 ≤ (8/9 : ℝ)^ds.length * C * H.card := by
    have aux (x : ℤ) (hx : x ∈ A i) : τ^2 ≤ (cells ds (G i) x)^2 := (mem_filter.mp hx).2
    have he := sum_le_sum aux
    rw [sum_const, nsmul_eq_mul] at he
    exact he.trans ((sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
      (fun _ _ _ => sq_nonneg _)).trans (aligned_mean ha tiling (h i hi)))
  have hi : ((tests.biUnion A).card : ℝ) ≤ ∑ i ∈ tests, ((A i).card : ℝ) := by
    exact_mod_cast (card_biUnion_le (s := tests) (t := A))
  have hu := mul_le_mul_of_nonneg_right hi (sq_nonneg τ)
  rw [sum_mul] at hu
  simpa only [sum_const, nsmul_eq_mul] using hu.trans (sum_le_sum single)

end
namespace Binary

def strides (n : ℕ) := (List.range n).map (fun i => (2 : ℤ)^i)

def expand (H : Finset ℤ) (ds : List ℤ) := ds.foldl extend H

theorem extend_commutes (H : Finset ℤ) (d e : ℤ) :
    extend (extend H d) e = extend (extend H e) d := by
  simp only [extend, image_union, image_image, Function.comp_def]
  have h (x : ℤ) : x+d+e = x+e+d := by omega
  simp_rw [h]
  ac_rfl

theorem permute {ds es : List ℤ} (h : ds.Perm es) (H : Finset ℤ) :
    expand H ds = expand H es := by
  induction h generalizing H with
  | nil => rfl
  | cons d _ ih => exact ih (extend H d)
  | swap d e l => simp only [expand, List.foldl_cons, extend_commutes H e d]
  | trans _ _ ih jh => exact (ih H).trans (jh H)

theorem full_cube (n : ℕ) : expand {0} (strides n) = Ico 0 (2^n) := by
  induction n with
  | zero =>
    ext x
    simp only [strides, List.range_zero, List.map_nil, expand, List.foldl_nil, mem_singleton,
      mem_Ico, pow_zero]
    omega
  | succ n ih =>
    have step : strides (n+1) = strides n ++ [(2:ℤ)^n] := by
      simp [strides, List.range_succ]
    rw [step, show expand {0} (strides n ++ [(2:ℤ)^n]) =
      extend (expand {0} (strides n)) (2^n) by simp [expand], ih]
    ext x
    simp only [extend, mem_union, mem_Ico, mem_image, pow_succ]
    have pos : 0 < (2 : ℤ)^n := by positivity
    constructor
    · rintro (hx | ⟨y, hy, hxy⟩) <;> omega
    · intro hx
      by_cases h : x < (2 : ℤ)^n
      · exact Or.inl ⟨hx.1, h⟩
      · exact Or.inr ⟨x-2^n, by omega, by omega⟩

theorem size_le (H : Finset ℤ) (ds : List ℤ) :
    (expand H ds).card ≤ 2^ds.length * H.card := by
  induction ds generalizing H with
  | nil => simp [expand]
  | cons d ds ih =>
    have step : (extend H d).card ≤ 2 * H.card := by
      rw [two_mul]
      exact (card_union_le _ _).trans (Nat.add_le_add_left card_image_le H.card)
    refine (ih (extend H d)).trans ?_
    rw [List.length_cons, pow_succ, mul_assoc]
    exact Nat.mul_le_mul_left _ step

theorem aligned_of_size (H : Finset ℤ) (ds : List ℤ)
    (h : (expand H ds).card = 2^ds.length * H.card) : Aligned (expand H ds) ds H := by
  induction ds generalizing H with
  | nil => exact fun _ hx => hx
  | cons d ds ih =>
    have step := size_le (extend H d) ds
    change (expand (extend H d) ds).card = _ at h
    rw [List.length_cons, pow_succ, mul_assoc] at h
    rw [h] at step
    have hc := le_of_mul_le_mul_left step (by positivity : 0 < (2:ℕ)^ds.length)
    have hi : (H.image (· + d)).card = H.card :=
      card_image_of_injective _ (fun _ _ he => add_right_cancel he)
    have eq : (extend H d).card = H.card + (H.image (· + d)).card := by
      apply le_antisymm (card_union_le _ _)
      rwa [hi, ← two_mul]
    refine ⟨card_union_eq_card_add_card.mp eq, ih _ ?_⟩
    rw [h, eq, hi, two_mul]

/-- Arbitrary positions may be free. The remaining strides build the set of
zero-filled anchors; no disjointness or tiling assumptions are imposed. -/
theorem tiling {fixed free : List ℤ} {n : ℕ}
    (hp : (fixed ++ free).Perm (strides n)) :
    let H := expand {0} fixed
    let N := Ico 0 ((2 : ℤ)^n)
    Aligned N free H ∧ N.card = 2^free.length * H.card := by
  let H := expand {0} fixed
  let N := Ico 0 ((2 : ℤ)^n)
  have full : expand H free = N := by
    have hf := (permute hp {0}).trans (full_cube n)
    simpa only [H, N, expand, List.foldl_append] using hf
  have len : fixed.length + free.length = n := by
    simpa [strides] using hp.length_eq
  have bound : H.card ≤ 2^fixed.length := by simpa using size_le {0} fixed
  have hc : (expand H free).card = 2^free.length * H.card := by
    apply le_antisymm (size_le _ _)
    apply (Nat.mul_le_mul_left (2^free.length) bound).trans
    rw [mul_comm, ← pow_add, len, full]
    simp [N, Int.card_Ico]
  have aligned := aligned_of_size H free hc
  rw [full] at hc aligned
  exact ⟨aligned, hc⟩

theorem binary_mean {fixed free : List ℤ} {n : ℕ} {C : ℝ}
    (hp : (fixed ++ free).Perm (strides n))
    (h : Ambient (Ico 0 ((2 : ℤ)^n)) free.reverse F (C * (Ico 0 ((2 : ℤ)^n)).card)) :
    energy (expand {0} fixed) (cells free F) ≤
      (8/9 : ℝ)^free.length * C * (expand {0} fixed).card :=
  aligned_mean (tiling hp).1 (tiling hp).2 h

end Binary

#print axioms Binary.tiling
#print axioms Binary.binary_mean
#print axioms filter_identity
#print axioms lift_weight
#print axioms aligned_energy
#print axioms aligned_mean
#print axioms bad_cells
end AlignedCells
