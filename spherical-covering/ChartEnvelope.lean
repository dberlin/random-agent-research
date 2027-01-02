module

public import ChartLedger

@[expose] public section

namespace SphericalCovering.ChartGaussian

open Finset Module
open Inversion Graph TestData
open scoped Classical

noncomputable section

namespace Envelope

variable {k n : ℕ} {A : Fin n → Fin n → ℝ} {ε R m y : ℝ}

/-- The rows of (chart:cub) and Table (chart:graphs), in manuscript order. -/
inductive Row : ℕ → Type
  | c1 : Row 3 | c2 : Row 3 | c3 : Row 3 | c4 : Row 3 | c5 : Row 3
  | h1 : Row 4 | h2 : Row 4 | h3 : Row 4 | h4 : Row 4 | h5 : Row 4
  | h6 : Row 4 | h7 : Row 4 | h8 : Row 4 | h9 : Row 4 | h10 : Row 4
  | h11 : Row 4 | h12 : Row 4 | h13 : Row 4 | h14 : Row 4 | h15 : Row 4

abbrev Row.vertices : Row k → ℕ
  | .c1 | .h1 => 2
  | .c2 | .c4 | .h2 | .h3 | .h4 => 3
  | .c3 | .c5 | .h5 | .h6 | .h7 | .h8 | .h9 | .h13 => 4
  | .h10 | .h11 | .h12 | .h14 => 5
  | .h15 => 6

def Row.edges : (i : Row k) → Fin k → Fin i.vertices × Fin i.vertices
  | .c1 => ![(0,1), (0,1), (0,1)]
  | .c2 => ![(0,1), (0,1), (0,2)]
  | .c3 => ![(0,1), (0,2), (0,3)]
  | .c4 => ![(0,1), (0,2), (1,2)]
  | .c5 => ![(0,1), (0,2), (2,3)]
  | .h1 => ![(0,1), (0,1), (0,1), (0,1)]
  | .h2 => ![(0,1), (0,1), (0,1), (1,2)]
  | .h3 => ![(0,1), (0,1), (0,2), (0,2)]
  | .h4 => ![(0,1), (0,1), (0,2), (1,2)]
  | .h5 => ![(0,1), (0,1), (0,2), (2,3)]
  | .h6 => ![(0,1), (0,1), (0,2), (1,3)]
  | .h7 => ![(0,1), (0,1), (0,2), (0,3)]
  | .h8 => ![(0,2), (1,2), (0,3), (1,3)]
  | .h9 => ![(0,1), (0,2), (1,2), (0,3)]
  | .h10 => ![(0,1), (1,2), (0,3), (3,4)]
  | .h11 => ![(0,1), (0,2), (0,3), (0,4)]
  | .h12 => ![(0,1), (0,2), (0,3), (3,4)]
  | .h13 => ![(0,1), (0,1), (2,3), (2,3)]
  | .h14 => ![(0,1), (0,1), (2,3), (2,4)]
  | .h15 => ![(0,1), (0,2), (3,4), (3,5)]

def Row.cost (n : ℕ) (R m y : ℝ) : Row k → ℝ
  | .c1 => 2*m
  | .c2 => y * Real.sqrt ((1 - 4 / (n : ℝ)) * R^2 + m^2)
  | .c3 => R*y*y^2
  | .c4 => 2*Real.sqrt 2*R
  | .c5 => Real.sqrt 2*R*y^2
  | .h1 => 2*m^2
  | .h2 => Real.sqrt 2*m*R*y
  | .h3 => R^2 + m^2
  | .h4 => R^2
  | .h5 => 2*R^2*y
  | .h6 | .h7 => R^2*y^2
  | .h8 | .h13 => 4*R^2
  | .h9 => R^2*y
  | .h10 | .h14 => 2*R^2*y^2
  | .h11 | .h15 => R^2*(y^2)^2
  | .h12 => Real.sqrt 2*R^2*y*y^2

def Row.value (A : Fin n → Fin n → ℝ) (i : Row k) :=
  ∑ c : Fin i.vertices → Fin n, ∏ j, A (c (i.edges j).1) (c (i.edges j).2)

/-- Relabelling only: vertices, edge order, and the orientation of each edge. -/
def Matches (τ : Setoid (Slot k)) (i : Row k) : Prop :=
  ∃ (v : Quotient τ ≃ Fin i.vertices) (σ : Equiv.Perm (Fin k)), ∀ j,
    let p := v (Quotient.mk τ (j, false))
    let q := v (Quotient.mk τ (j, true))
    i.edges (σ j) = (p,q) ∨ i.edges (σ j) = (q,p)

theorem Matches.eq {τ : Setoid (Slot k)} {i : Row k} (h : Matches τ i)
    (hs : ∀ a b, A a b = A b a) : graph A τ = i.value A := by
  obtain ⟨v, σ, h⟩ := h
  unfold graph Row.value
  refine Fintype.sum_equiv (Equiv.arrowCongr v (Equiv.refl _)) _ _ fun c => ?_
  refine Fintype.prod_equiv σ _ _ fun j => ?_
  rcases h j with he | he
  · simp [he, Equiv.arrowCongr]
  · simp [he, Equiv.arrowCongr, hs]

private theorem splitSum {r : ℕ} (f : (Fin (r+1) → Fin n) → ℝ) :
    (∑ c, f c) = ∑ a, ∑ c : Fin r → Fin n, f (Fin.cons a c) := by
  rw [← Equiv.sum_comp (Fin.consEquiv (fun _ => Fin n)), Fintype.sum_prod_type]
  rfl

private theorem emptySum (f : (Fin 0 → Fin n) → ℝ) : (∑ c, f c) = f ![] := by
  exact Fintype.sum_unique _

private theorem cube_sum (f : Fin n → ℝ) :
    (∑ i, f i)^3 = ∑ i, ∑ j, ∑ k, f i * f j * f k := by
  simp only [← mul_sum, ← sum_mul]; ring

private theorem fourth_sum (f : Fin n → ℝ) :
    (∑ i, f i)^4 = ∑ i, ∑ j, ∑ k, ∑ l, f i * f j * f k * f l := by
  simp only [← mul_sum, ← sum_mul]; ring

private theorem value_cubic (h : CubicBounds A ε R m y) (i : Row 3) :
    ε * |i.value A| ≤ i.cost n R m y := by
  obtain ⟨h1,h2,h3,h4,h5⟩ := h
  cases i
  all_goals simp only [Row.value, Row.cost, Row.vertices, splitSum, emptySum, Fin.prod_univ_succ,
    Fin.prod_univ_zero, mul_one]
  · convert h1 using 3
    apply sum_congr rfl; intro i _
    apply sum_congr rfl; intro j _
    change A i j * (A i j * A i j) = _
    ring
  · convert h2 using 3
    change (∑ i, ∑ j, ∑ k, A i j * (A i j * A i k)) = _
    simp only [d, r, ← mul_sum, ← sum_mul, ← mul_assoc, sq]
  · convert h3 using 3
    change (∑ i, ∑ j, ∑ k, ∑ l, A i j * (A i k * A i l)) = _
    simp only [r, cube_sum, mul_assoc]
  · convert h4 using 3
    change (∑ i, ∑ j, ∑ k, A i j * (A i k * A j k)) = _
    simp only [cubeDiag, square, ← mul_sum]
  · convert h5 using 3
    change (∑ i, ∑ j, ∑ k, ∑ l, A i j * (A i k * A k l)) = _
    simp only [Zr, r, ← mul_sum, ← sum_mul]

private theorem pair_sum (f g : Fin n → ℝ) :
    (∑ i, f i) * (∑ j, g j) = ∑ i, ∑ j, f i * g j := by
  simp only [← sum_mul, ← mul_sum]

set_option maxHeartbeats 800000 in
private theorem value_quartic (hnorm : Normalized A) (h : QuarticBounds A ε R m y) (i : Row 4) :
    ε^2 * |i.value A| ≤ i.cost n R m y := by
  obtain ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15⟩ := h
  cases i
  all_goals simp only [Row.value, Row.cost, Row.vertices, splitSum, emptySum, Fin.prod_univ_succ,
    Fin.prod_univ_zero, mul_one]
  · convert h1 using 3
    change (∑ i, ∑ j, A i j * (A i j * (A i j * A i j))) = _
    simp only [P4, pow_succ, pow_zero, one_mul, mul_assoc]
  · convert h2 using 3
    change (∑ i, ∑ j, ∑ k, A i j * (A i j * (A i j * A j k))) = _
    simp only [H2, r, ← mul_sum, pow_succ, pow_zero, one_mul, mul_assoc]
  · convert h3 using 3
    change (∑ i, ∑ j, ∑ k, A i j * (A i j * (A i k * A i k))) = _
    simp only [D, d, sq, pair_sum, mul_assoc]
  · convert h4 using 3
    change (∑ i, ∑ j, ∑ k, A i j * (A i j * (A i k * A j k))) = _
    simp only [H4, square, sq, ← mul_sum, mul_assoc]
  · convert h5 using 3
    change (∑ i, ∑ j, ∑ k, ∑ l, A i j * (A i j * (A i k * A k l))) = _
    simp only [← mul_sum]
    simp only [H5, d, Zr, r, sq, ← mul_assoc, ← sum_mul]
  · convert h6 using 3
    change (∑ i, ∑ j, ∑ k, ∑ l, A i j * (A i j * (A i k * A j l))) = _
    simp only [H6, r, sq, ← mul_sum, ← sum_mul, mul_assoc]
  · convert h7 using 3
    change (∑ i, ∑ j, ∑ k, ∑ l, A i j * (A i j * (A i k * A i l))) = _
    simp only [← mul_sum, ← sum_mul]
    simp only [H7, d, r, sq, ← mul_assoc, ← sum_mul]
  · convert h8 using 3
    change (∑ i, ∑ j, ∑ k, ∑ l, A i k * (A j k * (A i l * A j l))) = _
    simp only [H8, square, sq, pair_sum, mul_assoc]
  · convert h9 using 3
    change (∑ i, ∑ j, ∑ k, ∑ l, A i j * (A i k * (A j k * A i l))) = _
    simp only [← mul_sum]
    simp only [H9, cubeDiag, square, r, ← mul_assoc, ← sum_mul]
  · convert h10 using 3
    change (∑ i, ∑ j, ∑ k, ∑ l, ∑ s, A i j * (A j k * (A i l * A l s))) = _
    simp only [H10, Zr, r, sq, mul_sum]
    simp only [sum_mul, mul_assoc]
    repeat' first | apply sum_congr rfl; intro _ _ | ring1
  · convert h11 using 3
    change (∑ i, ∑ j, ∑ k, ∑ l, ∑ s, A i j * (A i k * (A i l * A i s))) = _
    simp only [H11, r, fourth_sum, mul_assoc]
  · convert h12 using 3
    change (∑ i, ∑ j, ∑ k, ∑ l, ∑ s, A i j * (A i k * (A i l * A l s))) = _
    simp only [H12, Zr, r, sq, ← mul_sum, ← sum_mul, mul_assoc]
  · convert h13 using 2
    change |∑ i, ∑ j, ∑ k, ∑ l, A i j * (A i j * (A k l * A k l))| = _
    have he := hnorm.norm
    simp only [sq] at he
    simp only [← mul_sum, he]
    simp only [← mul_assoc, ← sum_mul, he]
    norm_num
  · convert h14 using 2
    change |∑ i, ∑ j, ∑ k, ∑ l, ∑ s, A i j * (A i j * (A k l * A k s))| = _
    have hr := rho_sq A
    simp only [sq, r] at hr
    simp only [← mul_sum, ← sum_mul, ← hr]
    simp only [← mul_assoc, ← sum_mul, hnorm.norm, ← sq]
    rw [abs_of_nonneg (by positivity)]
  · convert h15 using 2
    change |∑ i, ∑ j, ∑ k, ∑ l, ∑ s, ∑ t, A i j * (A i k * (A l s * A l t))| = _
    have hr := rho_sq A
    simp only [sq, r] at hr
    simp only [← mul_sum, ← sum_mul, ← hr]
    simp only [← mul_assoc, ← sum_mul, ← hr]
    rw [abs_of_nonneg (by have := rho_nonneg A; positivity)]
    ring

/-- A loop or a connected component consisting of one simple edge. -/
def Vanishes (τ : Setoid (Slot k)) : Prop :=
  ∃ i : Fin k, τ (i,false) (i,true) ∨ ∀ j, j ≠ i → ∀ s t, ¬τ (j,s) (i,t)

/-- Any matching row provides an upper bound; we need not postulate that
the table is complete or that a combinatorial classification is unique. -/
def price (n : ℕ) (R m y : ℝ) (j : ℕ) (τ : Setoid (Slot k)) : ℝ :=
  if Vanishes τ then 0 else
    sInf {c : ℝ | 0 ≤ c ∧ (c = R^j * (n : ℝ) ^ Fintype.card (Quotient τ) ∨
      ∃ i, Matches τ i ∧ c = i.cost n R m y)}

theorem price_le_of_matches {τ : Setoid (Slot k)} {i : Row k} (j : ℕ)
    (h : Matches τ i) (hc : 0 ≤ i.cost n R m y) :
    price n R m y j τ ≤ i.cost n R m y := by
  unfold price
  split
  · exact hc
  · exact csInf_le ⟨0, fun _ ha => ha.1⟩ ⟨hc, Or.inr ⟨i,h,rfl⟩⟩

theorem abs_graph_le (h : Normalized A) (τ : Setoid (Slot k)) :
    |graph A τ| ≤ (n : ℝ) ^ Fintype.card (Quotient τ) := by
  have entry (i j : Fin n) : |A i j| ≤ 1 := by
    apply le_of_sq_le_sq _ zero_le_one
    rw [sq_abs, one_pow]
    exact (single_le_sum (f := fun j => A i j ^ 2) (fun _ _ => sq_nonneg _) (mem_univ j)).trans
      (h.d_le_one i)
  unfold graph
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _ : Quotient τ → Fin n, (1 : ℝ) := by
      refine sum_le_sum fun c _ => ?_
      rw [weight, abs_prod]
      exact prod_le_one₀ (fun _ _ => abs_nonneg _) (fun _ _ => entry _ _)
    _ = _ := by simp

theorem graph_price (h : Normalized A) (hz : (∑ i, ∑ j, A i j) = 0)
    (he : 0 ≤ ε) (hR : ε ≤ R) {j : ℕ}
    (hb : ∀ i : Row k, ε^j * |i.value A| ≤ i.cost n R m y) (τ : Setoid (Slot k)) :
    ε^j * |graph A τ| ≤ price n R m y j τ := by
  unfold price
  split
  · next hv =>
    obtain ⟨i, hi⟩ := hv
    by_cases hloop : τ (i,false) (i,true)
    · simp [graph_loop h.diag i hloop]
    simp [graph_isolated hz i hloop (hi.resolve_left hloop)]
  have hr := he.trans hR
  apply le_csInf
  · exact ⟨_, by exact ⟨mul_nonneg (pow_nonneg hr j) (by positivity), Or.inl rfl⟩⟩
  rintro c ⟨_, rfl | ⟨i, hm, rfl⟩⟩
  · exact mul_le_mul (pow_le_pow_left₀ he hR j) (abs_graph_le h τ) (abs_nonneg _) (pow_nonneg hr j)
  · rw [hm.eq h.symm]
    exact hb i

/-- Endpoint arithmetic is applied to each *signed* Möbius term before
taking absolute values. In particular equal endpoints preserve cancellation. -/
def endpoint (I : Enclosure) (c : ℝ) : Enclosure :=
  ⟨min (I.lo * c) (I.hi * c), max (I.lo * c) (I.hi * c)⟩

theorem endpoint_mem {I : Enclosure} {x : ℝ} (h : I.Contains x) (c : ℝ) :
    (endpoint I c).Contains (x * c) := by
  rcases le_total 0 c with hc | hc
  · exact ⟨min_le_of_left_le (mul_le_mul_of_nonneg_right h.1 hc),
      le_max_of_le_right (mul_le_mul_of_nonneg_right h.2 hc)⟩
  · exact ⟨min_le_of_right_le (mul_le_mul_of_nonpos_right h.2 hc),
      le_max_of_le_left (mul_le_mul_of_nonpos_right h.1 hc)⟩

def coefficient (I : Setoid (Slot k) → Enclosure) (τ : Setoid (Slot k)) : Enclosure :=
  let f := fun π => endpoint (I π) (mobius π τ)
  ⟨∑ π, (f π).lo, ∑ π, (f π).hi⟩

theorem coefficient_mem {I : Setoid (Slot k) → Enclosure} {v : Setoid (Slot k) → ℝ}
    (h : ∀ π, (I π).Contains (v π)) (τ : Setoid (Slot k)) :
    (coefficient I τ).Contains (gamma v τ) :=
  ⟨sum_le_sum fun π _ => (endpoint_mem (h π) (mobius π τ)).1,
    sum_le_sum fun π _ => (endpoint_mem (h π) (mobius π τ)).2⟩

def magnitude (I : Enclosure) := max (-I.lo) I.hi

theorem magnitude_le {I : Enclosure} {x : ℝ} (h : I.Contains x) : |x| ≤ magnitude I :=
  abs_le.mpr ⟨neg_le.mp (le_max_left _ _) |>.trans h.1, h.2.trans (le_max_right _ _)⟩

def budget (n : ℕ) (R m y : ℝ) (j : ℕ) (I : Setoid (Slot k) → Enclosure) :=
  (∑ τ, magnitude (coefficient I τ) * price n R m y j τ) / 2 ^ k

theorem scaled_bound (h : Normalized A) (hz : (∑ i, ∑ j, A i j) = 0)
    (he : 0 ≤ ε) (hR : ε ≤ R) {j : ℕ}
    (hb : ∀ i : Row k, ε^j * |i.value A| ≤ i.cost n R m y)
    {I : Setoid (Slot k) → Enclosure} {v : Setoid (Slot k) → ℝ}
    (hv : ∀ π, (I π).Contains (v π)) :
    ε^j * |(∑ π, v π * contraction A π) / 2^k| ≤ budget n R m y j I := by
  have eq : (∑ π, v π * contraction A π) = ∑ τ, gamma v τ * graph A τ := by
    simp only [gamma_eq_product, contraction, sum_filter, sum_mul, mul_sum, ite_mul, mul_ite,
      zero_mul, mul_zero, mul_assoc]
    rw [sum_comm]
  rw [eq, abs_div, abs_of_pos (by positivity : (0:ℝ) < 2^k), ← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (by positivity)
  refine (mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) (pow_nonneg he j)).trans ?_
  rw [Finset.mul_sum]
  refine sum_le_sum fun τ _ => ?_
  rw [abs_mul, mul_left_comm]
  have hc := magnitude_le (coefficient_mem hv τ)
  exact mul_le_mul hc (graph_price h hz he hR hb τ)
    (mul_nonneg (pow_nonneg he j) (abs_nonneg _)) ((abs_nonneg _).trans hc)

theorem quartic_bound (h : Normalized A) (hz : (∑ i, ∑ j, A i j) = 0)
    (he : 0 ≤ ε) (hR : ε ≤ R) (hm : ∀ i j, ε * |A i j| ≤ m) (hy : rho A ≤ y)
    (P : Polynomial ℝ) (I : Setoid (Slot 4) → Enclosure)
    (hi : ∀ π, (I π).Contains (polyBlock n P π)) :
    ε^2 * |fourthSum A P| ≤ budget n R m y 2 I :=
  scaled_bound h hz he hR (value_quartic h (h.quartic_bounds he hR hm hy)) hi

def select (I : Enclosure) (x : ℝ) := if 0 ≤ x then I.lo else I.hi

theorem cubic_bound (h : Normalized A) (hn : 4 ≤ n) (hz : (∑ i, ∑ j, A i j) = 0)
    (he : 0 ≤ ε) (hR : ε ≤ R) (hm : ∀ i j, ε * |A i j| ≤ m) (hy : rho A ≤ y)
    (I : Setoid (Slot 3) → Enclosure) (hi : ∀ π, (I π).lo ≤ (I π).hi) :
    ε * |(∑ π, (I π).lower (contraction A π)) / 2^3| ≤ budget n R m y 1 I := by
  let v := fun π => select (I π) (contraction A π)
  have hv (π) : (I π).Contains (v π) := by
    unfold v select; split
    · exact ⟨le_rfl, hi π⟩
    · exact ⟨hi π, le_rfl⟩
  have hb := h.cubic_bounds hn hz he hR hm hy
  have H := scaled_bound h hz he hR (j := 1) (by
    intro i; rw [pow_one]; exact value_cubic hb i) hv
  simpa only [pow_one, v, select, ite_mul, Enclosure.lower] using H

/-- From enclosures for the coefficients in `v+1` to a monomial enclosure.
All factors are nonnegative exact rational numbers from the Dirichlet recurrence. -/
def factor (a : Label 4 n) (j : ℕ) :=
  (n : ℝ) ^ j * (Dirichlet.momentA (powers a) j : ℝ) / (n.ascFactorial (8 + 2*j) : ℝ)

def polyEndpoints (s : Finset ℕ) (C : ℕ → Enclosure) (a : Label 4 n) : Enclosure :=
  ⟨∑ j ∈ s, (C j).lo * factor a j, ∑ j ∈ s, (C j).hi * factor a j⟩

theorem poly_mem (s : Finset ℕ) (C : ℕ → Enclosure) (P : Polynomial ℝ)
    (hs : (P.comp (Polynomial.X - 1)).support ⊆ s)
    (hc : ∀ j ∈ s, (C j).Contains ((P.comp (Polynomial.X - 1)).coeff j))
    (a : Label 4 n) : (polyEndpoints s C a).Contains (polyValue P a) := by
  let Q := P.comp (Polynomial.X - 1)
  have eq : polyValue P a = ∑ j ∈ s, Q.coeff j * factor a j := by
    refine sum_subset hs fun j _ hj => ?_
    rw [show Q.coeff j = 0 from not_not.mp (mt Polynomial.mem_support_iff.mpr hj), zero_mul]
  rw [eq]
  have hf (j : ℕ) : 0 ≤ factor a j := by unfold factor; positivity
  exact ⟨sum_le_sum fun j hj => mul_le_mul_of_nonneg_right (hc j hj).1 (hf j),
    sum_le_sum fun j hj => mul_le_mul_of_nonneg_right (hc j hj).2 (hf j)⟩

def blockEndpoints (n : ℕ) (s : Finset ℕ) (C : ℕ → Enclosure)
    (π : Setoid (Slot 4)) : Enclosure :=
  if h : ∃ a : Label 4 n, Setoid.ker a = π then polyEndpoints s C h.choose else ⟨0,0⟩

theorem block_mem (s : Finset ℕ) (C : ℕ → Enclosure) (P : Polynomial ℝ)
    (hs : (P.comp (Polynomial.X - 1)).support ⊆ s)
    (hc : ∀ j ∈ s, (C j).Contains ((P.comp (Polynomial.X - 1)).coeff j))
    (π : Setoid (Slot 4)) : (blockEndpoints n s C π).Contains (polyBlock n P π) := by
  unfold blockEndpoints polyBlock
  split
  · exact poly_mem s C P hs hc _
  · exact ⟨le_rfl, le_rfl⟩

theorem quartic_of_endpoints (h : Normalized A) (hz : (∑ i, ∑ j, A i j) = 0)
    (he : 0 ≤ ε) (hR : ε ≤ R) (hm : ∀ i j, ε * |A i j| ≤ m) (hy : rho A ≤ y)
    (s : Finset ℕ) (C : ℕ → Enclosure) (P : Polynomial ℝ)
    (hs : (P.comp (Polynomial.X - 1)).support ⊆ s)
    (hc : ∀ j ∈ s, (C j).Contains ((P.comp (Polynomial.X - 1)).coeff j)) :
    ε^2 * |fourthSum A P| ≤ budget n R m y 2 (blockEndpoints n s C) :=
  quartic_bound h hz he hR hm hy P _ (block_mem s C P hs hc)

/-- Orthogonal projection onto the span of the stars, proved by the sum of
squares of `(n-2)Aᵢⱼ-rᵢ-rⱼ` off the diagonal. -/
theorem rho_sq_le (h : Normalized A) (hz : (∑ i, ∑ j, A i j) = 0) (hn : 2 < n) :
    rho A ^ 2 ≤ (n : ℝ) - 2 := by
  let c := (n : ℝ) - 2
  have hc : 0 < c := sub_pos.mpr (by exact_mod_cast hn)
  let S := ∑ i, r A i ^ 2
  have hr : (∑ i, r A i) = 0 := hz
  have hi : (∑ i, ∑ j, A i j * r A i) = S := by
    simp only [← sum_mul, S, r, sq]
  have hj : (∑ i, ∑ j, A i j * r A j) = S := by
    rw [sum_comm, ← hi]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [h.symm j i]
  have hdiag : 4 * S ≤ ∑ i, ∑ j, (c * A i j - r A i - r A j) ^ 2 := by
    unfold S; rw [mul_sum]
    refine sum_le_sum fun i _ => ?_
    refine le_trans ?_ (single_le_sum (f := fun j => (c * A i j - r A i - r A j) ^ 2)
      (fun _ _ => sq_nonneg _) (mem_univ i))
    rw [h.diag]; exact le_of_eq (by ring)
  have he (i j : Fin n) : (c * A i j - r A i - r A j) ^ 2 =
      c^2 * A i j ^ 2 - 2*c*(A i j*r A i) - 2*c*(A i j*r A j) +
        r A i ^ 2 + r A j ^ 2 + 2*(r A i * r A j) := by ring
  simp only [he, sum_add_distrib, sum_sub_distrib, ← mul_sum, hi, hj, hr, h.norm, mul_zero,
    sum_const_zero, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at hdiag
  rw [rho_sq]
  apply le_of_mul_le_mul_left _ hc
  unfold S c at hdiag
  unfold c
  linarith only [hdiag]

/-- All entries, including the strict inequality below, depend only on scalar
band data. The endpoints `a,b` bracket the fraction in the star subspace. -/
structure Band (n : ℕ) where
  input : TestData n
  R : ℝ
  m : ℝ
  y : ℝ
  a : ℝ
  b : ℝ
  degrees : Finset ℕ
  coeff : ℕ → Enclosure

namespace Band

variable (B : Band n)

def second (t : ℝ) := B.input.e.lo * (1 - t) + B.input.ell.lo * t

def cubic := budget n B.R B.m B.y 1 B.input.cubic

def quartic := budget n B.R B.m B.y 2 (blockEndpoints n B.degrees B.coeff)

/-- The uniform numerical test. It does not take a basis as an argument. -/
structure Scalar : Prop where
  ordered : B.input.l ≤ B.input.U
  below : B.input.U < n
  nonneg : 0 ≤ B.input.δ
  small : n * B.input.δ < B.input.l
  p : B.input.p ≤ tangentP B.input.tangent
  q : B.input.q = tangentQ B.input.tangent
  interpolation : B.input.Interpolates
  support : (B.input.poly.comp (Polynomial.X - 1)).support ⊆ B.degrees
  coefficients : ∀ j ∈ B.degrees,
    (B.coeff j).Contains ((B.input.poly.comp (Polynomial.X - 1)).coeff j)
  comparison : B.input.radialFactor * B.quartic + B.cubic < min (B.second B.a) (B.second B.b)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (b : Basis (Fin n) ℝ E)

/-- Selecting a band requires no graph contractions. -/
structure Covers (r : ℝ) : Prop where
  lower : B.input.l ≤ capParameter n r
  upper : parameter b ≤ B.input.U
  gap : parameter b ≤ capParameter n r + n * B.input.δ
  regular : Moments.Certified (fun f => Moments.RegularChecks f B.input (parameter b))
  radius : epsilon b (parameter b) ≤ B.R
  entry : ∀ i j, epsilon b (parameter b) * |Z b (parameter b) i j| ≤ B.m
  star : rho (Z b (parameter b)) ≤ B.y
  interval : chi b (parameter b) ^ 2 ∈ Set.Icc B.a B.b

theorem second_le (d : TestData n) {u l r : ℝ} (ht : chi b u ^ 2 ∈ Set.Icc l r)
    (h1 : chi b u ^ 2 ≤ 1) :
    min (d.e.lo * (1-l) + d.ell.lo * l) (d.e.lo * (1-r) + d.ell.lo * r) ≤
      d.secondLower b u := by
  rw [secondLower, Enclosure.lower, ite_eq_left (sub_nonneg.mpr h1), Enclosure.lower,
    ite_eq_left (sq_nonneg _)]
  rcases le_total d.e.lo d.ell.lo with h | h
  · apply min_le_of_left_le
    linarith only [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr ht.1)]
  · apply min_le_of_right_le
    linarith only [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr ht.2)]

theorem valid {r : ℝ} (hn : 41 ≤ n) (hb : ∀ i, ‖b i‖ = 1)
    (hsign : SignedCondition b r) (he : 0 < epsilon b (parameter b))
    (hs : B.Scalar) (hc : B.Covers b r) : B.input.Valid b r := by
  have hl := lt_of_le_of_lt (mul_nonneg (Nat.cast_nonneg n) hs.nonneg) hs.small
  have hu := (hl.trans_le hc.lower).trans_le (parameter_bounds b (by omega) hb hsign).1
  have reg := Moments.regularInputs (by omega) hu (hc.upper.trans_lt hs.below) hc.regular.sound
  refine ⟨hc.lower, hc.upper, hs.below, hs.nonneg, hs.small, hc.gap, hs.p, hs.q,
    reg, hs.interpolation, ?_⟩
  have hZ := Z_normalized b hb he
  have hz : (∑ i, ∑ j, Z b (parameter b) i j) = 0 := by
    simp only [Z, ← sum_div, Y_sum b (by omega) rfl, zero_div]
  have h2 : chi b (parameter b)^2 ≤ 1 := by
    have hn2 : 0 < (n : ℝ) - 2 := sub_pos.mpr (by exact_mod_cast (show 2 < n by omega))
    have hd := rho_sq_le hZ hz (by omega)
    rw [rho_sq] at hd
    rw [chi, Real.sq_sqrt (by positivity)]
    exact (div_le_one hn2).mpr hd
  have hr : 0 ≤ B.input.radialFactor := by
    have hd := sub_pos.mpr (hs.ordered.trans_lt hs.below)
    have hq := sub_pos.mpr ((div_lt_one hl).mpr hs.small)
    unfold radialFactor Dirichlet.risingEight
    positivity
  have h3 : epsilon b (parameter b) * |B.input.cubicLower b (parameter b)| ≤ B.cubic :=
    cubic_bound hZ (by omega) hz he.le hc.radius hc.entry hc.star _ fun π =>
      (reg.cubic π).1.trans (reg.cubic π).2
  have h4 : epsilon b (parameter b)^2 * |fourthSum (Z b (parameter b)) B.input.poly| ≤ B.quartic :=
    quartic_of_endpoints hZ hz he.le hc.radius hc.entry hc.star _ _ _ hs.support hs.coefficients
  have hu := mul_le_mul_of_nonneg_left
    ((mul_le_mul_of_nonneg_left (le_abs_self _) (sq_nonneg _)).trans h4) hr
  have hl := (mul_le_mul_of_nonneg_left (neg_le_abs _) he.le).trans h3
  have htest := hs.comparison.trans_le (second_le b B.input hc.interval h2)
  unfold Passes
  dsimp only
  linarith only [hu, hl, htest]

end Band

end Envelope

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {r : ℝ}

def EnvelopeTest (b : Basis (Fin n) ℝ E) (r : ℝ) : Prop :=
  0 < epsilon b (parameter b) → ∃ B : Envelope.Band n, B.Scalar ∧ B.Covers b r

theorem finiteTest_of_envelopeTest (b : Basis (Fin n) ℝ E) (hn : 41 ≤ n)
    (hb : ∀ i, ‖b i‖ = 1) (hsign : SignedCondition b r) (h : EnvelopeTest b r) : FiniteTest b r := by
  intro he
  obtain ⟨B, hs, hc⟩ := h he
  exact ⟨_, B.valid b hn hb hsign he hs hc⟩

end

end SphericalCovering.ChartGaussian
