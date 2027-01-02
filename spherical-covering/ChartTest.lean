module

public import ChartHermite
public import ChartMobius
public import ChartGraphs
public import ComparisonInputs

@[expose] public section

namespace SphericalCovering.ChartGaussian

open Module Finset Polynomial
open Inversion Dirichlet
open scoped Classical

noncomputable section

variable {n k : ℕ} {u r : ℝ}

namespace TestData

/-- Integer inclusion-exclusion applied to unrestricted graph sums. -/
def contraction (A : Fin n → Fin n → ℝ) (π : Setoid (Slot k)) :=
  ∑ τ : Setoid (Slot k) with π ≤ τ,
    (∏ D : Quotient τ, (-1 : ℝ) ^ (blockCount π τ D - 1) *
      (blockCount π τ D - 1).factorial) * graph A τ

private theorem contract_sum (A : Fin n → Fin n → ℝ) (m : Setoid (Slot k) → ℝ) :
    (∑ τ : Setoid (Slot k), gamma m τ * graph A τ) = ∑ π, m π * contraction A π := by
  simp only [gamma_eq_product, contraction, sum_filter, sum_mul, mul_sum, ite_mul, mul_ite,
    zero_mul, mul_zero, mul_assoc]
  rw [sum_comm]

/-- The coordinate powers in the product associated to one labelling of the slots. -/
def powers (a : Label k n) (i : Fin n) := (univ.filter (fun s => a s = i)).card

theorem powers_sum (a : Label k n) : (∑ i, powers a i) = 2 * k := by
  have h := sum_fiberwise univ a (fun _ => (1 : ℕ))
  simpa [powers, Slot, mul_comm] using h

theorem labelled_product (a : Label k n) (x : Vec n) :
    Inversion.monomial a x = Dirichlet.monomial (powers a) x := by
  have hp := prod_fiberwise' univ a x
  rw [Fintype.prod_prod_type] at hp
  simpa [Inversion.monomial, Dirichlet.monomial, powers, Fintype.prod_bool, mul_comm] using hp.symm

private theorem recurrence_perm (p q : Fin n → ℕ) (σ : Equiv.Perm (Fin n))
    (h : ∀ i, q (σ i) = p i) (j : ℕ) : momentA q j = momentA p j := by
  induction j generalizing p q with
  | zero =>
    rw [momentA, momentA, ← Equiv.prod_comp σ (fun i => (q i).factorial)]
    simp only [h]
  | succ j ih =>
    rw [momentA, momentA, ← Equiv.sum_comp σ (fun i => momentA (bump q i) j)]
    refine sum_congr rfl fun i _ => ih _ _ (fun t => ?_)
    simp [bump, h]

/-- Signed coefficient of a degree-eight monomial after translating the polynomial
from `v` to `v+1` and integrating term by term. -/
def polyValue (P : ℝ[X]) (a : Label 4 n) :=
  let Q := P.comp (X-1)
  ∑ j ∈ Q.support, Q.coeff j * ((n : ℝ) ^ j * (momentA (powers a) j : ℝ) /
    (n.ascFactorial (8 + 2 * j) : ℝ))

private theorem polyValue_congr (P : ℝ[X]) {a b : Label 4 n} (h : Setoid.ker a = Setoid.ker b) :
    polyValue P a = polyValue P b := by
  let π := Setoid.ker a
  have ha : Function.Injective (fun q : Quotient π => a q.out) := by
    intro i j e
    simpa only [Quotient.out_eq] using (Quotient.sound (s := π) e)
  have hb : Function.Injective (fun q : Quotient π => b q.out) := by
    intro i j e
    exact ha (Setoid.le_def.mp h.ge (show Setoid.ker b i.out j.out from e))
  obtain ⟨σ, hs⟩ := Equiv.Perm.exists_extending_pair _ _ ha hb
  have he (t : Slot 4) : σ (a t) = b t := by
    have e : a (Quotient.mk π t).out = a t := Quotient.mk_out t
    have e' : b (Quotient.mk π t).out = b t := Setoid.le_def.mp h.le (Quotient.mk_out t)
    simpa only [e, e'] using hs (Quotient.mk π t)
  have hp (i : Fin n) : powers b (σ i) = powers a i := by
    unfold powers
    congr 1
    ext s
    simp [← he]
  simp only [polyValue, recurrence_perm _ _ σ hp]

def polyBlock (n : ℕ) (P : ℝ[X]) (π : Setoid (Slot 4)) : ℝ :=
  if h : ∃ a : Label 4 n, Setoid.ker a = π then polyValue P h.choose else 0

private theorem polyBlock_ker (P : ℝ[X]) (a : Label 4 n) :
    polyBlock n P (Setoid.ker a) = polyValue P a := by
  have h : ∃ b : Label 4 n, Setoid.ker b = Setoid.ker a := ⟨a, rfl⟩
  rw [polyBlock, dite_eq_left h]
  exact polyValue_congr P h.choose_spec

/-- This expression is finite, and contains no Gaussian or simplex integrals. -/
def fourthSum (A : Fin n → Fin n → ℝ) (P : ℝ[X]) :=
  (∑ π : Setoid (Slot 4), polyBlock n P π * contraction A π) / 2 ^ 4

private theorem fourthSum_eq (A : Fin n → Fin n → ℝ) (P : ℝ[X]) :
    fourthSum A P = (∑ a : Label 4 n, weight A a * polyValue P a) / 2 ^ 4 := by
  rw [fourthSum, ← contract_sum]
  congr 1
  simp only [graph_eq, mul_sum, mul_ite, mul_zero]
  rw [sum_comm]
  refine sum_congr rfl fun a _ => ?_
  rw [← polyBlock_ker P a, ← gamma_sum (polyBlock n P) (Setoid.ker a), mul_comm, sum_mul]
  simp only [ite_mul, zero_mul]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  (b : Basis (Fin n) ℝ E)

theorem fourth_polynomial (hn : 0 < n) (u : ℝ) (P : ℝ[X]) :
    uniform (fun z => V b u z ^ 4 * P.eval (spread z)) = fourthSum (Z b u) P := by
  let f := fun (a : Label 4 n) (z : Vec n) => Dirichlet.monomial (powers a) z * P.eval (spread z)
  let c := fun a : Label 4 n => weight (Z b u) a / 2 ^ 4
  have he (z : Vec n) : V b u z ^ 4 * P.eval (spread z) = ∑ a, c a * f a z := by
    rw [V_pow, Finset.sum_div, sum_mul]
    refine sum_congr rfl fun a _ => ?_
    rw [labelled_product]; unfold c f; ring
  have hc (a : Label 4 n) : Continuous (fun z => c a * f a z) := by
    have hp : Continuous (fun v => P.eval v) := continuous_iff_continuousAt.mpr
      fun v => (P.hasDerivAt v).continuousAt
    have hP := hp.comp (show Continuous (spread (n := n)) by unfold spread; fun_prop)
    exact continuous_const.mul ((show Continuous (Dirichlet.monomial (powers a)) by
      unfold Dirichlet.monomial; fun_prop).mul hP)
  simp only [he]
  rw [uniform_sum hn univ (fun a z => c a * f a z) (fun a _ => hc a), fourthSum_eq, Finset.sum_div]
  refine sum_congr rfl fun a _ => ?_
  rw [uniform_const_mul]
  have h : uniform (f a) = polyValue P a := by
    unfold f polyValue
    rw [uniform_polynomial hn, powers_sum]
  rw [h]; unfold c; ring

/-- A certified enclosure for a regular moment combination. -/
structure Enclosure where
  lo : ℝ
  hi : ℝ

def Enclosure.Contains (I : Enclosure) (v : ℝ) := I.lo ≤ v ∧ v ≤ I.hi

def Enclosure.lower (I : Enclosure) (x : ℝ) := if 0 ≤ x then I.lo * x else I.hi * x

theorem Enclosure.lower_le {I : Enclosure} {v : ℝ} (h : I.Contains v) (x : ℝ) : I.lower x ≤ v * x := by
  unfold lower
  split
  · next hx => exact mul_le_mul_of_nonneg_right h.1 hx
  · next hx => exact mul_le_mul_of_nonpos_right h.2 (le_of_not_ge hx)

end TestData

/-- Numerical data for one chart test. The two orbit intervals and the cubic intervals
enclose linear combinations of moments of the two *regular* laws only. -/
structure TestData (n : ℕ) where
  l : ℝ
  U : ℝ
  δ : ℝ
  tangent : ℝ
  p : ℝ
  q : ℝ
  nodes : Finset ℝ
  poly : ℝ[X]
  sample : Fin 4 ↪ Fin n
  e : TestData.Enclosure
  ell : TestData.Enclosure
  cubic : Setoid (Slot 3) → TestData.Enclosure

namespace TestData

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  (d : TestData n) (b : Basis (Fin n) ℝ E)

/-- After substitution of the numerical inputs this is just a finite sum.
A negative contraction takes the upper endpoint, not the lower endpoint. -/
def secondLower (u : ℝ) :=
  d.e.lower (1 - chi b u ^ 2) + d.ell.lower (chi b u ^ 2)

def cubicLower (u : ℝ) :=
  (∑ π : Setoid (Slot 3), (d.cubic π).lower (contraction (Z b u) π)) / 2 ^ 3

def radialFactor :=
  risingEight n * ((n : ℝ) / d.l) ^ 4 *
    (1 + (n - d.l : ℝ) / ((n + 1 : ℝ) * d.l)) ^ ((n : ℝ) / 2) *
    (1 - n * d.δ / d.l) ^ (-((n : ℝ) / 2 + 4))

/-- The only strict comparison in the certificate. Neither side calls a moment
or an integral; in particular the simplex polynomial is evaluated by the recurrence. -/
def Passes : Prop :=
  let u := parameter b
  epsilon b u ^ 2 * d.radialFactor * fourthSum (Z b u) d.poly <
    d.secondLower b u + epsilon b u * d.cubicLower b u

/-- Bounds on the scalar regular moments, independent of the directions `Z`. -/
structure RegularInputs (u : ℝ) : Prop where
  e : d.e.Contains (d.p * orbitE (mean u (singleCone n)) d.sample -
    orbitE (mean u (positiveCone n)) d.sample / 2)
  ell : d.ell.Contains (d.p * orbitL (mean u (singleCone n)) d.sample -
    orbitL (mean u (positiveCone n)) d.sample / 2)
  cubic : ∀ π : Setoid (Slot 3), (d.cubic π).Contains
    (d.q * blockMoment (mean u (singleCone n)) π - blockMoment (mean u (positiveCone n)) π / 6)

/-- The low chart uses the twelve linear hat intervals. The high chart uses
the kernel and its first derivative directly. -/
structure Interpolates : Prop where
  pos : ∀ t ∈ d.nodes, 0 < t
  degree : d.poly.natDegree ≤ 2 * d.nodes.card
  low : 41 ≤ n → n ≤ 100 →
    hatJet n (shape n d.U) 0 0 = d.poly.eval 0 ∧
    (∀ t ∈ d.nodes, hatJet n (shape n d.U) 0 t = d.poly.eval t) ∧
    (∀ t ∈ d.nodes, hatJet n (shape n d.U) 1 t = d.poly.derivative.eval t)
  high : 101 ≤ n → n ≤ 365 →
    d.poly.eval 0 = 1 / 24 ∧
    (∀ t ∈ d.nodes, kernel n (shape n d.U * t) = d.poly.eval t) ∧
    (∀ t ∈ d.nodes, deriv (fun v => kernel n (shape n d.U * v)) t = d.poly.derivative.eval t)

structure Valid (r : ℝ) : Prop where
  lower : d.l ≤ capParameter n r
  upper : parameter b ≤ d.U
  below : d.U < n
  nonneg : 0 ≤ d.δ
  small : n * d.δ < d.l
  gap : parameter b ≤ capParameter n r + n * d.δ
  p : d.p ≤ tangentP d.tangent
  q : d.q = tangentQ d.tangent
  regular : d.RegularInputs (parameter b)
  interpolation : d.Interpolates
  test : d.Passes b

theorem secondLower_le (hd : d.RegularInputs u) (hb : ∀ i, ‖b i‖ = 1)
    (hp : u = parameter b) (hu : 1 ≤ u) (hun : u < n) (he : 0 < epsilon b u) :
    d.secondLower b u ≤ A b u d.p := by
  rw [secondLower, A, single_moment_two b d.sample hb hp hu hun he,
    positive_moment_two b d.sample hb hp hu hun he]
  linarith only [Enclosure.lower_le hd.e (1 - chi b u ^ 2),
    Enclosure.lower_le hd.ell (chi b u ^ 2)]

theorem cubicLower_le (hd : d.RegularInputs u) (hn : 1 < n) (hu : 1 ≤ u) (hun : u < n) :
    d.cubicLower b u ≤ B b u d.q := by
  rw [cubicLower, B, single_moment_expansion b hn hu hun,
    positive_moment_expansion b hn hu hun, contract_sum, contract_sum]
  rw [← mul_div_assoc, div_right_comm _ ((2 : ℝ) ^ 3) 6, ← sub_div,
    Finset.mul_sum, Finset.sum_div (s := univ) (a := (6 : ℝ)), ← sum_sub_distrib]
  apply div_le_div_of_nonneg_right _ (by norm_num)
  refine sum_le_sum fun π _ => ?_
  exact (Enclosure.lower_le (hd.cubic π) (contraction (Z b u) π)).trans (le_of_eq (by ring))

theorem Interpolates.uniform_le (h : d.Interpolates) (hn : 41 ≤ n) (hn' : n ≤ 365)
    (hγ : 0 ≤ shape n d.U) (u : ℝ) :
    uniform (fun z => V b u z ^ 4 * kernel n (shape n d.U * spread z)) ≤
      fourthSum (Z b u) d.poly := by
  rw [← fourth_polynomial b (by omega)]
  by_cases hlow : n ≤ 100
  · obtain ⟨h0, hv, hd⟩ := h.low hn hlow
    exact uniform_hat_le (by omega) hγ d.nodes h.pos d.poly h.degree h0 hv hd b u
  · obtain ⟨h0, hv, hd⟩ := h.high (by omega) hn'
    exact uniform_kernel_le (by omega) hγ d.nodes h.pos d.poly h.degree h0 hv hd b u

theorem Valid.minorant (h : d.Valid b r) (w : ℝ) :
    1 + w + d.p*w^2 + d.q*w^3 ≤ Real.exp w := by
  rw [h.q]
  linarith only [tangent_minorant d.tangent w, mul_le_mul_of_nonneg_right h.p (sq_nonneg w)]

theorem Valid.radialFactor_nonneg (h : d.Valid b r)
    (hb : ∀ i, ‖b i‖ = 1) (hs : SignedCondition b r) (hn : 1 < n) :
    0 ≤ d.radialFactor := by
  have hl : 0 < d.l := lt_of_le_of_lt (mul_nonneg (Nat.cast_nonneg _) h.nonneg) h.small
  have hlu := h.lower.trans (parameter_bounds b hn hb hs).1
  have hnl := sub_pos.mpr (hlu.trans_lt (h.upper.trans_lt h.below))
  have hq : 0 < 1 - n * d.δ / d.l := sub_pos.mpr ((div_lt_one hl).mpr h.small)
  unfold radialFactor risingEight
  positivity

variable [FiniteDimensional ℝ E]

theorem Valid.fourth_le (h : d.Valid b r) (hn : 41 ≤ n) (hn' : n ≤ 365)
    (hk : 1 < capParameter n r) (hb : ∀ i, ‖b i‖ = 1) (hs : SignedCondition b r)
    (he : 0 < epsilon b (parameter b)) :
    mean (parameter b) (positiveCone n) (fun x => remainder (W b (parameter b) x)) /
        epsilon b (parameter b) ^ 2 ≤
      epsilon b (parameter b) ^ 2 * d.radialFactor * fourthSum (Z b (parameter b)) d.poly := by
  have hn1 : 1 < n := by omega
  have hu := hk.trans_le (parameter_bounds b hn1 hb hs).1
  have hg := shape_pos hn1 (zero_lt_one.trans (hu.trans_le h.upper)) h.below
  have H := band_fourth_bound b hn1 hu.le rfl hb he hs h.lower h.upper h.below
    h.nonneg h.small h.gap
  apply H.trans
  have hl := Interpolates.uniform_le d b h.interpolation hn hn' hg.le (parameter b)
  have hm := mul_le_mul_of_nonneg_left hl (mul_nonneg (sq_nonneg (epsilon b (parameter b)))
    (Valid.radialFactor_nonneg d b h hb hs hn1))
  simpa only [radialFactor, mul_assoc] using hm

end TestData

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def FiniteTest (b : Basis (Fin n) ℝ E) (r : ℝ) : Prop :=
  0 < epsilon b (parameter b) → ∃ d : TestData n, d.Valid b r

theorem momentTest_of_finiteTest [FiniteDimensional ℝ E] (b : Basis (Fin n) ℝ E)
    (hn : 41 ≤ n) (hn' : n ≤ 365) (hk : 1 < capParameter n r)
    (hb : ∀ i, ‖b i‖ = 1) (hs : SignedCondition b r) (h : FiniteTest b r) : MomentTest b := by
  intro he
  obtain ⟨d, hd⟩ := h he
  have hn1 : 1 < n := by omega
  have hu := hk.le.trans (parameter_bounds b hn1 hb hs).1
  have hun := hd.upper.trans_lt hd.below
  refine ⟨d.p, d.q, TestData.Valid.minorant d b hd, ?_⟩
  exact ((TestData.Valid.fourth_le d b hd hn hn' hk hb hs he).trans_lt hd.test).trans_le
    (add_le_add (d.secondLower_le b hd.regular hb rfl hu hun he)
      (mul_le_mul_of_nonneg_left (d.cubicLower_le b hd.regular hn1 hu hun) he.le))

end

end SphericalCovering.ChartGaussian
