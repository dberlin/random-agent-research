module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.Tactic

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace MarySensitivity

variable {ι : Type} [Fintype ι] [DecidableEq ι] {A : ι → Type} [∀ i, Fintype (A i)]
  {B : Type} (f : (∀ i, A i) → B)

/-- A sensitive edge in direction `i`. The output change excludes loops. -/
def Edge (i : ι) (x y : ∀ i, A i) : Prop :=
  f y ≠ f x ∧ ∀ j, j ≠ i → y j = x j

/-- Count words, not directions: changing one coordinate can give many neighbors. -/
def neighbors (x : ∀ i, A i) : Finset (∀ i, A i) :=
  univ.filter fun y => ∃ i, Edge f i x y

def sensitivity : ℕ := univ.sup fun x => (neighbors f x).card

def directional (b : B) : ℕ := (univ.filter fun x => f x = b).sup fun x => (neighbors f x).card

lemma local_le (x : ∀ i, A i) : (neighbors f x).card ≤ sensitivity f :=
  le_sup (f := fun y => (neighbors f y).card) (mem_univ x)

lemma local_le_directional (x : ∀ i, A i) (b : B) (h : f x = b) :
    (neighbors f x).card ≤ directional f b :=
  le_sup (f := fun y => (neighbors f y).card) (mem_filter.mpr ⟨mem_univ x, h⟩)

lemma directional_le (b : B) : directional f b ≤ sensitivity f :=
  Finset.sup_le fun x _ => local_le f x

omit [Fintype ι] [DecidableEq ι] [∀ i, Fintype (A i)] in
lemma Edge.unique {x y : ∀ i, A i} {i j : ι} (hi : Edge f i x y) (hj : Edge f j x y) :
    i = j := by
  by_contra h
  apply hi.1
  congr 1
  funext k
  by_cases hk : k = i
  · exact hj.2 k (hk ▸ h)
  · exact hi.2 k hk

lemma mem_neighbors {x y : ∀ i, A i} : y ∈ neighbors f x ↔ ∃ i, Edge f i x y := by
  simp [neighbors]

lemma neighbors_symm {x y : ∀ i, A i} (h : y ∈ neighbors f x) : x ∈ neighbors f y := by
  obtain ⟨i, hi⟩ := (mem_neighbors f).mp h
  exact (mem_neighbors f).mpr ⟨i, hi.1.symm, fun j hj => (hi.2 j hj).symm⟩

/-- Weighted adjacency on the original product, before any duplication of letters. -/
def adjacency (c : ι → ℝ) : Matrix (∀ i, A i) (∀ i, A i) ℝ :=
  Matrix.of fun x y => ∑ i, if Edge f i x y then |c i| else 0

omit [DecidableEq ι] [∀ i, Fintype (A i)] in
lemma adjacency_nonneg (c : ι → ℝ) (x y : ∀ i, A i) : 0 ≤ adjacency f c x y := by
  apply sum_nonneg
  intro i _
  exact ite_nonneg (abs_nonneg _) le_rfl

omit [DecidableEq ι] [∀ i, Fintype (A i)] in
lemma adjacency_edge {x y : ∀ i, A i} {i : ι} (hi : Edge f i x y) (c : ι → ℝ) :
    adjacency f c x y = |c i| := by
  unfold adjacency
  rw [Matrix.of_apply, sum_eq_single i, ite_eq_left hi]
  · intro j _ hj
    exact ite_eq_right fun h => hj (Edge.unique f h hi)
  · simp

lemma adjacency_unit (x y : ∀ i, A i) :
    adjacency f (fun _ => 1) x y = if y ∈ neighbors f x then 1 else 0 := by
  split_ifs with h
  · obtain ⟨i, hi⟩ := (mem_neighbors f).mp h
    rw [adjacency_edge f hi, abs_one]
  · apply sum_eq_zero
    exact fun i _ => ite_eq_right fun hi => h ((mem_neighbors f).mpr ⟨i, hi⟩)

def graphMap (c : ι → ℝ) : EuclideanSpace ℝ (∀ i, A i) →L[ℝ] EuclideanSpace ℝ (∀ i, A i) :=
  (adjacency f c).toEuclideanLin.toContinuousLinearMap

/-- The real Euclidean operator norm, not the entrywise matrix norm. -/
def spectral (c : ι → ℝ) : ℝ := ‖graphMap f c‖

lemma graphMap_apply (c : ι → ℝ) (v : EuclideanSpace ℝ (∀ i, A i)) (x : ∀ i, A i) :
    graphMap f c v x = ∑ y, adjacency f c x y * v y := rfl

lemma graphMap_unit (v : EuclideanSpace ℝ (∀ i, A i)) (x : ∀ i, A i) :
    graphMap f (fun _ => 1) v x = ∑ y ∈ neighbors f x, v y := by
  simp only [graphMap_apply, adjacency_unit, ite_mul, one_mul, zero_mul, ← sum_filter]
  simp

/-- Schur estimate on the square of the adjacency. Its row sums are sums of
neighbor degrees, so the same argument gives the asymmetric Boolean bound. -/
lemma spectral_sq_le {K : ℝ} (hK : 0 ≤ K)
    (h : ∀ y, ∑ x ∈ neighbors f y, ((neighbors f x).card : ℝ) ≤ K) :
    spectral f (fun _ => 1) ^ 2 ≤ K := by
  have hop : spectral f (fun _ => 1) ≤ Real.sqrt K := by
    apply ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _)
    intro v
    rw [← sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)),
      mul_pow, Real.sq_sqrt hK, EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
    calc
      _ ≤ ∑ x, ∑ y, if y ∈ neighbors f x then (neighbors f x).card * (v y) ^ 2 else 0 := by
        apply sum_le_sum
        intro x _
        rw [graphMap_unit, ← sum_filter, filter_mem_eq_inter, univ_inter, ← mul_sum]
        exact sq_sum_le_card_mul_sum_sq
      _ = ∑ y, (∑ x ∈ neighbors f y, ((neighbors f x).card : ℝ)) * (v y) ^ 2 := by
        rw [sum_comm]
        apply sum_congr rfl
        intro y _
        rw [sum_mul, ← sum_filter]
        have he : (univ.filter fun x => y ∈ neighbors f x) = neighbors f y := by
          ext x
          rw [mem_filter, and_iff_right (mem_univ _)]
          exact ⟨neighbors_symm f, neighbors_symm f⟩
        rw [he]
      _ ≤ _ := by
        rw [mul_sum]
        exact sum_le_sum fun y _ => mul_le_mul_of_nonneg_right (h y) (sq_nonneg _)
  exact (Real.le_sqrt (norm_nonneg _) hK).mp hop

lemma spectral_le_sensitivity : spectral f (fun _ => 1) ≤ sensitivity f := by
  apply (sq_le_sq₀ (norm_nonneg _) (Nat.cast_nonneg _)).mp
  apply spectral_sq_le f (sq_nonneg _)
  intro y
  calc
    _ ≤ ∑ _x ∈ neighbors f y, (sensitivity f : ℝ) :=
      sum_le_sum fun x _ => Nat.cast_le.mpr (local_le f x)
    _ ≤ _ := by
      rw [sum_const, nsmul_eq_mul, sq]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (local_le f y)) (Nat.cast_nonneg _)

lemma spectral_sq_le_directional {b₀ b₁ : B} (hb : ∀ x, f x = b₀ ∨ f x = b₁) :
    spectral f (fun _ => 1) ^ 2 ≤ (directional f b₀ : ℝ) * directional f b₁ := by
  apply spectral_sq_le f (by positivity)
  intro y
  have bound (a b : B) (hy : f y = a) (hx : ∀ x, f x = a ∨ f x = b) :
      ∑ x ∈ neighbors f y, ((neighbors f x).card : ℝ) ≤ (directional f a : ℝ) * directional f b := by
    calc
      _ ≤ ∑ _x ∈ neighbors f y, (directional f b : ℝ) := by
        apply sum_le_sum
        intro x hxy
        obtain ⟨i, hi⟩ := (mem_neighbors f).mp hxy
        exact Nat.cast_le.mpr (local_le_directional f x b
          ((hx x).resolve_left fun ha => hi.1 (ha.trans hy.symm)))
      _ ≤ _ := by
        rw [sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (local_le_directional f y a hy))
          (Nat.cast_nonneg _)
  rcases hb y with hy | hy
  · exact bound _ _ hy hb
  · rw [mul_comm]
    exact bound _ _ hy fun x => (hb x).symm

end MarySensitivity
