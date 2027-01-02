module

public import ChartRaised
public import ChartEnvelope

@[expose] public section

noncomputable section
namespace SphericalCovering.ChartGaussian.Direct
open Module Finset Graph Inversion TestData Envelope
open scoped Classical

variable {n k : ℕ} {A : Fin n → Fin n → ℝ}

/-- Every surviving partition identifies a graph row by a relabelling.
This permits addition of signed coefficients *before* bounding the row. -/
structure Table (k : ℕ) where
  size : ℕ
  row : Fin size → Row k
  tag : Setoid (Slot k) → Option (Fin size)
  zero : ∀ τ, tag τ = none → Vanishes τ
  matchRow : ∀ τ i, tag τ = some i → Matches τ (row i)

namespace Table

variable (T : Table k)

def group (I : Setoid (Slot k) → Enclosure) (i : Fin T.size) : Enclosure :=
  ⟨∑ τ with T.tag τ = some i, (I τ).lo, ∑ τ with T.tag τ = some i, (I τ).hi⟩

def ceiling (I J : Enclosure) := max (endpoint I J.lo).hi (endpoint I J.hi).hi

theorem product_le {I J : Enclosure} {x y : ℝ} (hx : I.Contains x) (hy : J.Contains y) :
    x * y ≤ ceiling I J := by
  rcases le_total 0 x with h | h
  · exact (mul_le_mul_of_nonneg_left hy.2 h).trans (le_max_of_le_right (endpoint_mem hx J.hi).2)
  · exact (mul_le_mul_of_nonpos_left hy.1 h).trans (le_max_of_le_left (endpoint_mem hx J.lo).2)

def bound (I : Setoid (Slot k) → Enclosure) (J : Row k → Enclosure) :=
  (∑ i, ceiling (T.group I i) (J (T.row i))) / 2^k

theorem signed_bound (ha : Normalized A) (hz : (∑ i, ∑ j, A i j) = 0)
    {I : Setoid (Slot k) → Enclosure} {J : Row k → Enclosure}
    {v : Setoid (Slot k) → ℝ} (hi : ∀ τ, (I τ).Contains (v τ))
    (hj : ∀ r, (J r).Contains (r.value A)) :
    (∑ τ, v τ * graph A τ) / 2^k ≤ T.bound I J := by
  have e (τ) : v τ * graph A τ = ∑ i, if T.tag τ = some i then
      v τ * (T.row i).value A else 0 := by
    cases h : T.tag τ with
    | none =>
      obtain ⟨i, hi⟩ := T.zero τ h
      by_cases hl : τ (i,false) (i,true)
      · simp [graph_loop ha.diag i hl]
      simp [graph_isolated hz i hl (hi.resolve_left hl)]
    | some i => simp [(T.matchRow τ i h).eq ha.symm]
  unfold bound
  apply div_le_div_of_nonneg_right _ (by positivity)
  simp_rw [e]
  rw [sum_comm]
  refine sum_le_sum fun i _ => ?_
  rw [← sum_filter, ← sum_mul]
  exact product_le (I := T.group I i) ⟨sum_le_sum (fun τ _ => (hi τ).1),
    sum_le_sum (fun τ _ => (hi τ).2)⟩ (hj (T.row i))

def negative (I : Enclosure) : Enclosure := ⟨-I.hi,-I.lo⟩

theorem cubic (C : Table 3) (ha : Normalized A) (hz : (∑ i, ∑ j, A i j) = 0)
    (I : Setoid (Slot 3) → Enclosure) (hi : ∀ π, (I π).lo ≤ (I π).hi)
    {J : Row 3 → Enclosure} (hj : ∀ r, (J r).Contains (r.value A)) :
    -((∑ π, (I π).lower (contraction A π)) / 2^3) ≤
      C.bound (fun τ => negative (coefficient I τ)) J := by
  let v := fun π => select (I π) (contraction A π)
  have hv (π) : (I π).Contains (v π) := by
    unfold v select; split
    · exact ⟨le_rfl, hi π⟩
    · exact ⟨hi π, le_rfl⟩
  have hc (τ) : (negative (coefficient I τ)).Contains (-gamma v τ) :=
    ⟨neg_le_neg (coefficient_mem hv τ).2, neg_le_neg (coefficient_mem hv τ).1⟩
  have e : (∑ π, v π * contraction A π) = ∑ τ, gamma v τ * graph A τ := by
    simp only [gamma_eq_product, contraction, sum_filter, sum_mul, mul_sum, ite_mul, mul_ite,
      zero_mul, mul_zero, mul_assoc]
    rw [sum_comm]
  have h := C.signed_bound ha hz hc hj
  simp only [neg_mul, sum_neg_distrib, neg_div, ← e] at h
  simpa only [v, select, ite_mul, Enclosure.lower] using h

theorem quartic (Q : Table 4) (ha : Normalized A) (hz : (∑ i, ∑ j, A i j) = 0)
    (I : Setoid (Slot 4) → Enclosure) (hi : ∀ π, (I π).lo ≤ (I π).hi)
    {J : Row 4 → Enclosure} (hj : ∀ r, (J r).Contains (r.value A)) :
    -(∑ τ, (I τ).lower (-graph A τ)) / 2^4 ≤ Q.bound I J := by
  let v := fun τ => select (I τ) (-graph A τ)
  have hv (τ) : (I τ).Contains (v τ) := by
    unfold v select; split
    · exact ⟨le_rfl, hi τ⟩
    · exact ⟨hi τ, le_rfl⟩
  have he (τ) : (I τ).lower (-graph A τ) = -(v τ * graph A τ) := by
    unfold Enclosure.lower v select; split <;> rw [mul_neg]
  simp_rw [he, sum_neg_distrib, neg_neg]
  exact Q.signed_bound ha hz hv hj

end Table

/-- From the two graph enclosures and the upper cut on ε. Negative costs
are discarded separately, so this remains valid on cells meeting ε = 0. -/
structure Box (n : ℕ) where
  data : Inputs n
  cubic : Table 3
  quartic : Table 4
  c : Row 3 → Enclosure
  q : Row 4 → Enclosure
  R : ℝ
  left : ℝ
  right : ℝ

namespace Box
variable (D : Box n)

def second (x : ℝ) := D.data.data.e.lo * (1-x) + D.data.data.ell.lo * x

def loss := D.R * max 0 (D.cubic.bound (fun τ => Table.negative (coefficient D.data.data.cubic τ)) D.c) +
  D.R^2 * max 0 (D.quartic.bound D.data.fourth D.q)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (b : Basis (Fin n) ℝ E)

theorem valid (hn : 4 ≤ n) (hb : ∀ i, ‖b i‖ = 1) (he : 0 < epsilon b (parameter b))
    (hp : D.data.data.p ≤ tangentP D.data.data.tangent)
    (hq : D.data.data.q = tangentQ D.data.data.tangent)
    (hr : D.data.data.RegularInputs (parameter b))
    (hpos : Coercive D.data.grid n) (hmaj : Majorizes D.data.grid b (parameter b))
    (hblk : ∀ τ : Setoid (Slot 4), (D.data.fourth τ).Contains
      (gamma (blockMoment (raised (n := n) D.data.grid (parameter b))) τ))
    (hR : epsilon b (parameter b) ≤ D.R)
    (ht : chi b (parameter b)^2 ∈ Set.Icc D.left D.right)
    (hc : ∀ r, (D.c r).Contains (r.value (Z b (parameter b))))
    (hg : ∀ r, (D.q r).Contains (r.value (Z b (parameter b))))
    (htest : D.loss < min (D.second D.left) (D.second D.right)) :
    Valid b D.data (parameter b) := by
  refine ⟨hp, hq, hr, hpos, hmaj, hblk, ?_⟩
  have ha := Z_normalized b hb he
  have hz : (∑ i, ∑ j, Z b (parameter b) i j) = 0 := by
    simp only [Z, ← sum_div, Y_sum b (by omega) rfl, zero_div]
  have ht1 : chi b (parameter b)^2 ≤ 1 := by
    have h2 : 0 < (n:ℝ)-2 := sub_pos.mpr (by exact_mod_cast (show 2 < n by omega))
    have h := rho_sq_le ha hz (by omega)
    rw [rho_sq] at h
    rw [chi, Real.sq_sqrt (by positivity)]
    exact (div_le_one h2).mpr h
  have hs := Envelope.Band.second_le b D.data.data ht ht1
  have h₃ := D.cubic.cubic ha hz D.data.data.cubic
    (fun π => (hr.cubic π).1.trans (hr.cubic π).2) hc
  have h₄ := D.quartic.quartic ha hz D.data.fourth
    (fun π => (hblk π).1.trans (hblk π).2) hg
  have h₃' := (mul_le_mul_of_nonneg_left (h₃.trans (le_max_right 0 _)) he.le).trans
    (mul_le_mul_of_nonneg_right hR (le_max_left _ _))
  have h₄' := (mul_le_mul_of_nonneg_left (h₄.trans (le_max_right 0 _)) (sq_nonneg (epsilon b (parameter b)))).trans
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ he.le hR 2) (le_max_left _ _))
  have hh : D.loss < D.data.data.secondLower b (parameter b) := htest.trans_le hs
  unfold loss at hh
  unfold upper cubicLower
  linarith only [hh,h₃',h₄']

/-- The sole strict numerical comparison is on scalar endpoints, not on
a chamber integral or a signed sum of unknown graphs. -/
structure Passes : Prop where
  p : D.data.data.p ≤ tangentP D.data.data.tangent
  q : D.data.data.q = tangentQ D.data.data.tangent
  comparison : D.loss < min (D.second D.left) (D.second D.right)

structure Covers (r : ℝ) : Prop where
  regular : D.data.data.RegularInputs (parameter b)
  nodes : ∀ j ≤ 24, ScalarNode D.data.grid n (parameter b) r (epsilon b (parameter b))
    (Graph.rho (Z b (parameter b))) j
  block : ∀ τ : Setoid (Slot 4), (D.data.fourth τ).Contains
    (gamma (blockMoment (raised (n := n) D.data.grid (parameter b))) τ)
  radius : epsilon b (parameter b) ≤ D.R
  interval : chi b (parameter b)^2 ∈ Set.Icc D.left D.right
  cubic : ∀ r, (D.c r).Contains (r.value (Z b (parameter b)))
  quartic : ∀ r, (D.q r).Contains (r.value (Z b (parameter b)))

end Box

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def BoxTest (b : Basis (Fin n) ℝ E) (r : ℝ) :=
  0 < epsilon b (parameter b) → ∃ D : Box n, D.Passes ∧ D.Covers b r

theorem BoxTest.test {b : Basis (Fin n) ℝ E} {r : ℝ} (h : BoxTest b r)
    (hn : 4 ≤ n) (hb : ∀ i, ‖b i‖ = 1) (hs : SignedCondition b r) : Test b := by
  intro he
  obtain ⟨D,hD,hc⟩ := h he
  obtain ⟨hp,hm⟩ := of_scalarNodes D.data.grid b (by omega) hb hs he hc.nodes
  exact ⟨D.data,D.valid b hn hb he hD.p hD.q hc.regular hp hm hc.block hc.radius hc.interval
    hc.cubic hc.quartic hD.comparison⟩

end SphericalCovering.ChartGaussian.Direct
