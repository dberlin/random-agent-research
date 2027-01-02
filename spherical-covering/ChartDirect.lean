module

public import ChartTest

@[expose] public section

namespace SphericalCovering.ChartGaussian

open MeasureTheory Module Finset Real Inversion
open scoped Classical
noncomputable section

/-! The direct chart uses a separate raised quadratic form at each knot.
The weights act on the whole fourth power, before any signed graph expansion. -/

namespace Direct

variable {n : ℕ} {u : ℝ}

def node (j : ℕ) : ℝ := if j ≤ 16 then j / 32 else ((j : ℝ)-8) / 16

lemma next {j : ℕ} : node j < node (j+1) := by
  unfold node
  push_cast
  split_ifs <;> first | linarith | omega | rw [show j = 16 by omega]; norm_num

/-- Antiderivative in the reversed variable `1-t` of the weighted chord. -/
def primitive (a b c d z : ℝ) :=
  (z^4*((b-1)*c+(1-a)*d)/24 + z^5*(c-d)/30)/(b-a)

def segment (a b c d : ℝ) := primitive a b c d (1-a) - primitive a b c d (1-b)

def chord (a b c d t : ℝ) := (1-t)^3/6 * (((b-t)/(b-a))*c + ((t-a)/(b-a))*d)

lemma segment_eq {a b : ℝ} (hab : a < b) (c d : ℝ) :
    segment a b c d = ∫ t in a..b, chord a b c d t := by
  let F := fun t => -primitive a b c d (1-t)
  have h (t : ℝ) : HasDerivAt F (chord a b c d t) t := by
    have e := (hasDerivAt_id' t).const_sub 1
    convert (((((e.pow 4).mul_const ((b-1)*c+(1-a)*d)).div_const 24).add
      (((e.pow 5).mul_const (c-d)).div_const 30)).div_const (b-a)).neg using 1
    · rfl
    · unfold chord
      have := sub_pos.mpr hab
      field_simp
      ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => h t)
    (Continuous.intervalIntegrable (by unfold chord; fun_prop) _ _)]
  unfold F segment
  ring

lemma chord_bound {a b c d p q : ℝ} (hab : a < b) (hb : b ≤ 1)
    (hc : exp (p+a*q) ≤ c) (hd : exp (p+b*q) ≤ d) :
    (∫ t in a..b, (1-t)^3/6 * exp (p+t*q)) ≤ segment a b c d := by
  rw [segment_eq hab]
  apply intervalIntegral.integral_mono_on hab.le (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by unfold chord; fun_prop) _ _)
  intro t ht
  have h := sub_pos.mpr hab
  have hl := div_nonneg (sub_nonneg.mpr ht.2) h.le
  have hr := div_nonneg (sub_nonneg.mpr ht.1) h.le
  have he : (b-t)/(b-a) + (t-a)/(b-a) = 1 := by field_simp; ring
  have hi := convexOn_exp.2 (Set.mem_univ (p+a*q)) (Set.mem_univ (p+b*q)) hl hr he
  simp only [smul_eq_mul] at hi
  rw [show (b-t)/(b-a)*(p+a*q)+(t-a)/(b-a)*(p+b*q) = p+t*q by field_simp; ring] at hi
  have ht1 := sub_nonneg.mpr (ht.2.trans hb)
  exact mul_le_mul_of_nonneg_left (hi.trans (add_le_add (mul_le_mul_of_nonneg_left hc hl)
    (mul_le_mul_of_nonneg_left hd hr))) (by positivity : 0 ≤ (1-t)^3/6)

structure Grid where
  m : ℕ → ℝ
  a : ℕ → ℝ

variable (g : Grid)

def form (j : ℕ) (x : Fin n → ℝ) := g.m j * (∑ i, x i^2) + g.a j * (∑ i, x i)^2

def mixed (x : Fin n → ℝ) := ∑ j ∈ range 24,
  segment (node j) (node (j+1)) (density (form g j) x) (density (form g (j+1)) x)

def mass (n : ℕ) (u : ℝ) := ∫ x in positiveCone n, density (regularForm n u) x

def raised (u : ℝ) : Law n := fun f => (∫ x in positiveCone n, f x * mixed g x) / mass n u

lemma symmetric (u : ℝ) : SymmetricLaw (raised (n := n) g u) := by
  intro σ f
  let T := MeasurableEquiv.piCongrLeft (fun _ => ℝ) σ.symm
  have ht (x : Fin n → ℝ) (r : Fin n) : T x r = x (σ r) := by
    simp [T, MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply]
  have he : T ⁻¹' positiveCone n = positiveCone n := by
    ext x
    rw [Set.mem_preimage, show T x = fun i => x (σ i) from funext (ht x)]
    exact positive_perm σ x
  have hq (x : Fin n → ℝ) : mixed g (T x) = mixed g x := by
    simp only [mixed, density, form, ht, Equiv.sum_comp σ (fun i => x i ^ 2), Equiv.sum_comp σ x]
  have hp : MeasurePreserving T volume volume := volume_measurePreserving_piCongrLeft (fun _ => ℝ) σ.symm
  unfold raised
  rw [← hp.setIntegral_preimage_emb T.measurableEmbedding (fun x => f x * mixed g x) _, he]
  simp only [hq]
  simp only [show ∀ x, T x = fun i => x (σ i) from fun x => funext (ht x)]

/-- A single strictly positive coercivity constant may be taken as the
minimum of the 25 constants, including the rank-one endpoint on the cone. -/
def Coercive (n : ℕ) := ∃ c : ℝ, 0 < c ∧ ∀ j ≤ 24, ∀ x ∈ positiveCone n,
  c * (∑ i, x i ^ 2) ≤ form g j x

lemma integrable (h : Coercive g n) (a : Label 4 n) :
    IntegrableOn (fun x => monomial a x * mixed g x) (positiveCone n) := by
  obtain ⟨c,hc,hg⟩ := h
  let S := fun x : Fin n → ℝ => ∑ i, x i^2
  have hi := power_integrable (Q := fun x => c * S x) (by unfold S; fun_prop) hc
    (fun _ => le_rfl) (f := S) (by unfold S; fun_prop) zero_le_one
    (fun x => by rw [one_mul, abs_of_nonneg (show 0 ≤ S x by unfold S; positivity)]) 4
  have hj (j : ℕ) (hj : j ≤ 24) : IntegrableOn (fun x => monomial a x * density (form g j) x)
      (positiveCone n) := by
    refine hi.integrableOn.mono' (Continuous.aestronglyMeasurable (by unfold monomial density form; fun_prop)) ?_
    filter_upwards [ae_restrict_mem open_positiveCone.measurableSet] with x hx
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (show 0 < density (form g j) x from exp_pos _)]
    apply mul_le_mul _ (exp_le_exp.mpr (by change -form g j x/2 ≤ -(c*S x)/2; linarith [hg j hj x hx]))
      (exp_pos _).le (by positivity)
    rw [monomial, abs_prod]
    calc
      _ ≤ ∏ _ : Fin 4, S x := prod_le_prod₀ (fun _ _ => abs_nonneg _) fun i _ =>
        pair_bound (a (i,false)) (a (i,true)) x
      _ = _ := by simp
  simp only [mixed, mul_sum]
  apply integrable_finsetSum
  intro j hmem
  have hj' := mem_range.mp hmem
  let a₀ := node j
  let b₀ := node (j+1)
  have hp (z : ℝ) : IntegrableOn (fun x => monomial a x * primitive a₀ b₀
      (density (form g j) x) (density (form g (j+1)) x) z) (positiveCone n) := by
    refine (((hj j (by omega)).const_mul (primitive a₀ b₀ 1 0 z)).add
      ((hj (j+1) (by omega)).const_mul (primitive a₀ b₀ 0 1 z))).congr ?_
    filter_upwards with x
    simp only [Pi.add_apply, primitive]
    ring
  exact (hp (1-a₀)).sub (hp (1-b₀)) |>.congr (Filter.Eventually.of_forall fun _ => (mul_sub _ _ _).symm)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (b : Basis (Fin n) ℝ E)

lemma expansion (h : Coercive g n) (u : ℝ) :
    IntegrableOn (fun x => V b u x ^ 4 * mixed g x) (positiveCone n) ∧
    raised g u (fun x => V b u x ^ 4) =
      (∑ τ : Setoid (Slot 4), gamma (blockMoment (raised (n := n) g u)) τ * graph (Z b u) τ) / 2^4 := by
  have hi (a : Label 4 n) (_ : a ∈ univ) := (integrable g h a).const_mul (weight (Z b u) a)
  have he (x : Fin n → ℝ) : V b u x ^ 4 * mixed g x =
      (∑ a : Label 4 n, weight (Z b u) a * (monomial a x * mixed g x)) / 2 ^ 4 := by
    rw [V_pow, div_mul_eq_mul_div, sum_mul]
    simp only [mul_assoc]
  constructor
  · simp_rw [he]
    exact (integrable_finsetSum _ hi).div_const _
  rw [← graph_expansion (symmetric (n := n) g u)]
  simp only [raised, he, integral_div, integral_finsetSum _ hi, integral_const_mul, ← mul_div_assoc,
    ← sum_div]
  ring

def Majorizes (u : ℝ) := ∀ j ≤ 24, ∀ x ∈ positiveCone n,
  form g j x ≤ (1-node j)*regularForm n u x + node j*basisForm b x

lemma pointwise (he : 0 < epsilon b u) (hg : Majorizes g b u) (x : Fin n → ℝ)
    (hx : x ∈ positiveCone n) :
    remainder (W b u x) * density (regularForm n u) x ≤ epsilon b u ^ 4 * (V b u x^4 * mixed g x) := by
  let p := -regularForm n u x / 2
  let q := W b u x
  have hq : q = (regularForm n u x - basisForm b x) / 2 := by
    unfold q W V; rw [form_difference]; field_simp
  have hnode (j : ℕ) (hj : j ≤ 24) : exp (p+node j*q) ≤ density (form g j) x := by
    rw [density, exp_le_exp, hq]; unfold p; linarith only [hg j hj x hx]
  let f := fun t : ℝ => (1-t)^3/6 * exp (p+t*q)
  have h : (∫ t in (0 : ℝ)..1, f t) ≤ mixed g x := by
    have e := intervalIntegral.sum_integral_adjacent_intervals (a := node) (n := 24)
      (f := f) (μ := volume) (fun _ _ => Continuous.intervalIntegrable (by unfold f; fun_prop) _ _)
    rw [show node 0 = 0 by norm_num [node], show node 24 = 1 by norm_num [node]] at e
    rw [← e]
    refine sum_le_sum fun j hj => ?_
    have hj' := mem_range.mp hj
    have hb : node (j+1) ≤ 1 := by
      have : (j : ℝ) ≤ 23 := by exact_mod_cast (show j ≤ 23 by omega)
      unfold node; split_ifs <;> push_cast <;> linarith
    exact chord_bound next hb (hnode _ (by omega)) (hnode _ (by omega))
  rw [remainder, mul_assoc, ← intervalIntegral.integral_mul_const, ← mul_assoc, ← mul_pow, ← W]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  simpa only [f, q, p, density, exp_add, mul_assoc, mul_comm, mul_left_comm] using h

/-- A mixed-moment certificate. Each interval may use a different cubic
minorant; integration and the 24 interpolation segments need no sampling. -/
structure Inputs (n : ℕ) where
  grid : Grid
  data : TestData n
  fourth : Setoid (Slot 4) → TestData.Enclosure

variable (d : Inputs n)

def upper (u : ℝ) :=
  -(∑ τ : Setoid (Slot 4), (d.fourth τ).lower (-graph (Z b u) τ)) / 2^4

structure Valid (u : ℝ) : Prop where
  p : d.data.p ≤ tangentP d.data.tangent
  q : d.data.q = tangentQ d.data.tangent
  regular : d.data.RegularInputs u
  pos : Coercive d.grid n
  major : Majorizes d.grid b u
  block : ∀ τ : Setoid (Slot 4), (d.fourth τ).Contains (gamma (blockMoment (raised (n := n) d.grid u)) τ)
  test : epsilon b u ^ 2 * upper b d u < d.data.secondLower b u + epsilon b u * d.data.cubicLower b u

def Test := 0 < epsilon b (parameter b) → ∃ d, Valid b d (parameter b)

theorem momentTest [FiniteDimensional ℝ E] {r : ℝ} (hn : 1 < n) (hk : 1 < capParameter n r)
    (hb : ∀ i, ‖b i‖ = 1) (hs : SignedCondition b r) (h : Test b) : MomentTest b := by
  intro he
  obtain ⟨d,hd⟩ := h he
  let u := parameter b
  obtain ⟨h₀,hun⟩ := parameter_bounds b hn hb hs
  have hu := hk.le.trans h₀
  have hm : 0 < mass n u := density_mass_pos (regular_integrable hn (zero_lt_one.trans_le hu) hun)
  obtain ⟨hi,hg⟩ := expansion d.grid b hd.pos u
  have hle : raised d.grid u (fun x => V b u x ^ 4) ≤ upper b d u := by
    rw [hg, upper, ← Finset.sum_neg_distrib]
    apply div_le_div_of_nonneg_right _ (by norm_num)
    refine sum_le_sum fun τ _ => ?_
    have ht := TestData.Enclosure.lower_le (hd.block τ) (-graph (Z b u) τ)
    rw [mul_neg] at ht
    exact le_neg.mpr ht
  have hraw := setIntegral_mono_on
    (remainder_integrable b hn hu hun rfl hb he).integrableOn (hi.const_mul (epsilon b u ^ 4))
    open_positiveCone.measurableSet (pointwise d.grid b he hd.major)
  rw [integral_const_mul] at hraw
  refine ⟨d.data.p, d.data.q, fun w => ?_, ?_⟩
  · rw [hd.q]
    linarith only [tangent_minorant d.data.tangent w, mul_le_mul_of_nonneg_right hd.p (sq_nonneg w)]
  refine lt_of_le_of_lt (b := epsilon b u ^ 2 * raised d.grid u (fun x => V b u x ^ 4)) ?_ ?_
  · rw [mean, div_right_comm, raised, ← mul_div_assoc]
    apply div_le_div_of_nonneg_right _ hm.le
    exact (div_le_iff₀ (pow_pos he 2)).mpr (by unfold u at *; linarith only [hraw])
  exact (mul_le_mul_of_nonneg_left hle (sq_nonneg _)).trans_lt (hd.test.trans_le
    (add_le_add (d.data.secondLower_le b hd.regular hb rfl hu hun he)
      (mul_le_mul_of_nonneg_left (d.data.cubicLower_le b hd.regular hn hu hun) he.le)))

end Direct
end
end SphericalCovering.ChartGaussian
