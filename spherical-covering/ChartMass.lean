module

public import ChartMoments
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.SpecialFunctions.Sqrt

@[expose] public section

namespace SphericalCovering.ChartGaussian.Moments

open MeasureTheory Finset Real Filter Dirichlet
open scoped Classical Topology
noncomputable section

namespace Mass

variable {n : ℕ} {a : ℝ}

def B (n : ℕ) (a : ℝ) := 1 + ((n : ℝ)-1)*a

def Valid (n : ℕ) (a : ℝ) := 0 < 1-a ∧ 0 < B n a

def rawMass (n : ℕ) (j : Bool) (a : ℝ) := mass (1-a) a n j

def link (n : ℕ) (j : Bool) (a : ℝ) :=
  rawMass n j a + if j then n * rawMass n false a else 0

def factor (n : ℕ) (a : ℝ) := (√(1-a))^n / (√(1-a) * (√(2*π))^n)

def X (n : ℕ) (j : Bool) (a : ℝ) := factor n a * link n j a

def Y (n : ℕ) (j : Bool) (a : ℝ) := √(B n a) * X n j a

theorem Valid.prev (h : Valid (n+1) a) : Valid n a := by
  refine ⟨h.1, ?_⟩
  have hb := h.2
  unfold B at *
  push_cast at hb
  rcases le_total 0 a with ha | ha
  · linarith only [h.1, mul_nonneg (Nat.cast_nonneg n) ha]
  · linarith

theorem Valid.pd (h : Valid n a) : 0 < 1-a+n*a := by
  rw [show 1-a+n*a = B n a by unfold B; ring]
  exact h.2

theorem Valid.decays (h : Valid n a) (j : Bool) : Decays j n (1-a) a := decays_of_pd h.1 h.pd j

private def S (x : Vec n) := ∑ i, x i ^ 2
private def T (x : Vec n) := ∑ i, x i
private def score (x : Vec n) := (S x - T x ^ 2) / 2

private theorem total_sq (x : Vec n) : T x ^ 2 ≤ n * S x := by
  simpa [T,S] using sum_mul_sq_le_sq_mul_sq univ (fun _ => (1 : ℝ)) x

private theorem form_lower {c : ℝ} (hc : c ≤ 1-a) (hb : c ≤ B n a) (x : Vec n) :
    c * S x ≤ Q (1-a) a x := by
  have hn : 0 ≤ S x := by unfold S; positivity
  change _ ≤ (1-a)*S x + a*T x ^ 2
  rcases le_total 0 a with ha | ha
  · exact (mul_le_mul_of_nonneg_right hc hn).trans (le_add_of_nonneg_right (mul_nonneg ha (sq_nonneg _)))
  unfold B at hb
  linarith only [mul_le_mul_of_nonneg_right hb hn, mul_le_mul_of_nonpos_left (total_sq x) ha]

private theorem mass_integrable (h : Valid n a) : Integrable (density (Q (n := n) (1-a) a)) :=
  density_integrable (by unfold Q; fun_prop) (lt_min h.1 h.2)
    (form_lower (min_le_left _ _) (min_le_right _ _))

/-- Differentiation on the full open positive-definiteness interval, not
just on `a ≥ 0`. A common Gaussian dominates an entire neighborhood. -/
private theorem raw_deriv (h : Valid n a) (j : Bool) :
    HasDerivAt (rawMass n j)
      (∫ x in cone n j, score x * density (Q (1-a) a) x) a := by
  let c := min (1-a) (B n a) / 2
  have hc : 0 < c := half_pos (lt_min h.1 h.2)
  have hc₁ := (half_lt_self (lt_min h.1 h.2)).trans_le (min_le_left _ _)
  have hc₂ := (half_lt_self (lt_min h.1 h.2)).trans_le (min_le_right _ _)
  let U := {t : ℝ | c < 1-t ∧ c < B n t}
  have hu : U ∈ 𝓝 a := by
    have ho : IsOpen U := (isOpen_lt continuous_const (continuous_const.sub continuous_id)).inter
      (isOpen_lt continuous_const (show Continuous (B n) by unfold B; fun_prop))
    exact ho.mem_nhds ⟨hc₁,hc₂⟩
  let G := fun x : Vec n => c * S x
  have hi := power_integrable (Q := G) (by unfold G S; fun_prop) hc (fun _ => le_rfl)
    (f := S) (by unfold S; fun_prop) zero_le_one
    (fun x => by rw [one_mul, abs_of_nonneg (show 0 ≤ S x by unfold S; positivity)]; exact le_rfl) 1
  let C := (1+n : ℝ)/2
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume.restrict (cone n j)) (F := fun t => density (Q (1-t) t))
    (F' := fun t x => score x * density (Q (1-t) t) x) hu
    (Eventually.of_forall fun _ => Continuous.aestronglyMeasurable (by unfold density Q; fun_prop))
    (mass_integrable h).integrableOn (Continuous.aestronglyMeasurable (by unfold score S T density Q; fun_prop))
    ?_ (hi.integrableOn.const_mul C) ?_).2
  · filter_upwards with x t ht
    have hs : 0 ≤ S x := by unfold S; positivity
    have hs' : |score x| ≤ C * S x := by
      unfold score C
      rw [abs_le]
      constructor <;> linarith only [hs, total_sq x, sq_nonneg (T x), mul_nonneg (Nat.cast_nonneg n) hs]
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (show 0 < density _ _ from exp_pos _), pow_one, ← mul_assoc]
    apply mul_le_mul hs' _ (exp_pos _).le ((abs_nonneg _).trans hs')
    exact exp_le_exp.mpr (by unfold G; linarith only [form_lower ht.1.le ht.2.le x])
  · filter_upwards with x t _
    have hd := hasDerivAt_id' t
    convert (((((hd.const_sub 1).mul_const (S x)).add (hd.mul_const (T x ^ 2))).neg.div_const 2).exp) using 1
    · rfl
    change score x * density (Q (1-t) t) x =
      exp (-((1-t)*S x + t*T x ^ 2)/2) * (-( -1*S x + 1*T x ^ 2)/2)
    unfold score density Q S T; ring

private theorem gaussian_product (s : Fin n → Set ℝ) :
    (∫ x in Set.univ.pi s, density (Q 1 0) x) = ∏ i, ∫ t in s i, exp (-(1/2:ℝ) * t^2) := by
  have e (x : Vec n) : density (Q 1 0) x = ∏ i, exp (-(1/2:ℝ) * x i ^ 2) := by
    rw [density, Q, ← exp_sum, ← mul_sum, zero_mul, add_zero, one_mul]
    congr 1; ring
  simp_rw [e]
  rw [volume_pi, Measure.restrict_pi_pi, integral_fintype_prod_eq_prod
    (fun _ (t : ℝ) => exp (-(1/2:ℝ) * t^2))]

private theorem pos_zero (n : ℕ) : rawMass n false 0 = (√(2*π)/2)^n := by
  have eq : cone n false = Set.univ.pi (fun _ => Set.Ioi (0 : ℝ)) := by
    ext x; simp [cone, positiveCone, Set.mem_pi]
  rw [rawMass, mass, sub_zero, eq, gaussian_product]
  simp only [integral_gaussian_Ioi, prod_const, card_univ, Fintype.card_fin]
  rw [show π / (1/2:ℝ) = 2*π by ring]

private theorem freed_zero (i : Fin n) :
    (∫ x in freedCone i, density (Q 1 0) x) = 2 * (√(2*π)/2)^n := by
  let s := fun k => if k = i then (Set.univ : Set ℝ) else Set.Ioi 0
  have e : freedCone i = Set.univ.pi s := by
    ext x; simp only [freedCone, Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ, forall_true_left]
    constructor
    · intro h k; by_cases hk : k = i
      · simp [s,hk]
      · simpa [s,hk] using h k hk
    · intro h k hk; simpa [s,hk] using h k
  have h (k) : (∫ t in s k, exp (-(1/2:ℝ) * t^2)) =
      (if k = i then 2 else 1) * (√(2*π)/2) := by
    have hπ : π / (1/2:ℝ) = 2*π := by ring
    by_cases hk : k = i
    · simp only [s, ite_eq_left hk, setIntegral_univ, integral_gaussian, hπ]; ring
    · simp only [s, ite_eq_right hk, integral_gaussian_Ioi, hπ, one_mul]
  rw [e, gaussian_product]
  simp only [h, prod_mul_distrib, prod_ite_eq', mem_univ, ite_true, prod_const, card_univ,
    Fintype.card_fin]

theorem link_zero (n : ℕ) (j : Bool) :
    link n j 0 = (if j then 2 * (n : ℝ) else 1) * (√(2*π)/2)^n := by
  cases j
  · simp [link, pos_zero]
  have hi : Integrable (density (Q (n := n) 1 0)) := by
    simpa using mass_integrable (show Valid n 0 by simp [Valid,B])
  have e := integral_freed_sum hi
  simp only [freed_zero, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at e
  simp only [link, rawMass, mass, cone, sub_zero, ite_true, Bool.false_eq_true, ite_false]
  linarith only [e]

theorem X_zero (n : ℕ) (j : Bool) :
    X n j 0 = (if j then 2 * (n : ℝ) else 1) / 2^n := by
  rw [X, link_zero, factor, sub_zero, sqrt_one, one_pow, one_mul, div_pow]
  field_simp

theorem Y_zero (n : ℕ) (j : Bool) :
    Y n j 0 = (if j then 2 * (n : ℝ) else 1) / 2^n := by
  simp [Y, B, X_zero]

private def shift (n : ℕ) (j : Bool) (a : ℝ) :=
  rawMass n j a - if j then 2 * rawMass n false a else 0

private theorem first (h : Valid (n+1) a) (j : Bool) (i : Fin (n+1)) :
    raw j (1-a) a (up 0 i) =
      (rawMass n j a - if j then rawMass n false a else 0) / B (n+1) a := by
  have he (k : Fin (n+1)) : source (1-a) a 0 k j =
      rawMass n j a - if j then rawMass n false a else 0 := by
    have e : omitAt 0 k = 0 := rfl
    simp only [source, Pi.zero_apply, ite_true, e, raw_zero, rawMass]
  have hb : 1-a+(n+1:ℝ)*a = B (n+1) a := by unfold B; push_cast; ring
  rw [recurrence _ _ _ _ (h.decays j) h.1.ne' (hb.symm ▸ h.2.ne'), hb]
  simp only [he, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_succ]
  have hb' := h.2
  have hm := h.1
  field_simp
  rw [← hb]; ring

private theorem source_eq (h : Valid (n+2) a) (j : Bool) (i k : Fin (n+2)) :
    source (1-a) a (up 0 i) k j =
      if k = i then rawMass (n+2) j a else shift n j a / B (n+1) a := by
  by_cases hk : k = i
  · subst k
    have e : down (up 0 i) i = 0 := by
      funext l
      by_cases hl : l = i <;> simp [down,up,hl]
    rw [source, e]
    simp [up, raw_zero, rawMass]
  · obtain ⟨r,hr⟩ := Fin.exists_succAbove_eq (Ne.symm hk)
    have e : omitAt (up 0 i) k = up 0 r := by
      funext l
      rw [omitAt, ← hr]
      by_cases hl : l = r
      · simp [hl,up]
      · simp [up,hl]
    rw [source, e, first h.prev, first h.prev]
    cases j <;> simp [hk, up, shift]
    ring

private theorem offdiag (h : Valid (n+2) a) (j : Bool) (i k : Fin (n+2)) (hk : k ≠ i) :
    raw j (1-a) a (up (up 0 i) k) =
      (shift n j a / B (n+1) a - a * rawMass (n+2) j a) / ((1-a)*B (n+2) a) := by
  have hb : 1-a+((n+1:ℕ)+1:ℝ)*a = B (n+2) a := by unfold B; push_cast; ring
  rw [recurrence _ _ _ _ (h.decays j) h.1.ne' (hb.symm ▸ h.2.ne'), hb]
  simp only [source_eq h, ite_eq_right hk]
  have e : (∑ l ∈ univ.erase i, if l = i then rawMass (n+2) j a else shift n j a / B (n+1) a) =
      ∑ _l ∈ univ.erase i, shift n j a / B (n+1) a :=
    sum_congr rfl fun _ hl => ite_eq_right (mem_erase.mp hl).1
  rw [← sum_erase_add _ _ (mem_univ i), ite_eq_left rfl, e, sum_const,
    card_erase_of_mem (mem_univ i), card_univ, Fintype.card_fin, nsmul_eq_mul,
    show n+2-1 = n+1 by omega]
  have hb' := h.2
  have hm := h.1
  field_simp
  unfold B; push_cast; ring

private theorem up_eq (p : Fin n → ℕ) (x : Vec n) (i : Fin n) :
    monomial (up p i) x = x i * monomial p x := by
  have e (k : Fin n) : x k ^ (up p i k) = (if k = i then x i else 1) * x k ^ p k := by
    by_cases hk : k = i
    · simp [hk, up, pow_succ']
    · simp [hk, up]
  simp only [monomial, e, prod_mul_distrib, prod_ite_eq', mem_univ, ite_true]

private theorem score_eq (x : Vec n) :
    score x * density (Q (1-a) a) x =
      (-1/2:ℝ) * ∑ i, ∑ k ∈ univ.erase i, F (1-a) a (up (up 0 i) k) x := by
  have e (i : Fin n) : (∑ k ∈ univ.erase i, x k) = T x - x i := by
    rw [T, ← sum_erase_add _ x (mem_univ i), add_sub_cancel_right]
  simp only [F, up_eq]
  simp only [monomial, Pi.zero_apply, pow_zero, prod_const_one, mul_one, ← sum_mul, e, sub_mul,
    sum_sub_distrib, ← mul_sum]
  simp only [score, S, T, sq]
  ring

private def rate (n : ℕ) (a z w : ℝ) :=
  ((n:ℝ)+2)*(n+1) * (a*z - w / B (n+1) a) / (2*(1-a)*B (n+2) a)

private theorem rawMass_deriv (h : Valid (n+2) a) (j : Bool) :
    HasDerivAt (rawMass (n+2) j) (rate n a (rawMass (n+2) j a) (shift n j a)) a := by
  convert raw_deriv h j using 1
  simp_rw [score_eq]
  let f := fun (i k : Fin (n+2)) => F (1-a) a (up (up 0 i) k)
  have hi (i k) : IntegrableOn (f i k) (cone _ j) := Moments.integrable (h.decays j) _
  rw [integral_const_mul, integral_finsetSum _
    (fun i _ => integrable_finsetSum _ (fun k _ => hi i k))]
  have e (i : Fin (n+2)) :
      (∫ x in cone (n+2) j, ∑ k ∈ univ.erase i, f i k x) =
      (n+1:ℝ) * ((shift n j a / B (n+1) a - a * rawMass (n+2) j a) / ((1-a)*B (n+2) a)) := by
    rw [integral_finsetSum _ (fun k _ => hi i k)]
    change (∑ k ∈ univ.erase i, raw j (1-a) a (up (up 0 i) k)) = _
    rw [sum_congr rfl (fun k hk => offdiag h j i k (mem_erase.mp hk).1), sum_const,
      card_erase_of_mem (mem_univ i), card_univ, Fintype.card_fin, nsmul_eq_mul,
      show n+2-1 = n+1 by omega, Nat.cast_succ]
  change _ = (-1/2:ℝ) * ∑ i, ∫ x in cone _ j, ∑ k ∈ univ.erase i, f i k x
  simp only [e, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add, Nat.cast_ofNat]
  unfold rate
  simp only [div_eq_mul_inv, mul_inv_rev]; ring

theorem link_deriv (h : Valid (n+2) a) (j : Bool) :
    HasDerivAt (link (n+2) j)
      (((n:ℝ)+2)*(n+1) * (a * link (n+2) j a - link n j a / B (n+1) a) /
        (2*(1-a)*B (n+2) a)) a := by
  cases j
  · unfold link
    simpa only [Bool.false_eq_true, ite_false, add_zero, shift, sub_zero, rate] using
      rawMass_deriv h false
  · convert (rawMass_deriv h true).add ((rawMass_deriv h false).const_mul ((n+2:ℕ):ℝ)) using 1
    · rfl
    simp only [link, shift, ite_true, Bool.false_eq_true, ite_false, sub_zero, rate,
      Nat.cast_add, Nat.cast_ofNat]
    ring

private theorem factor_pos (n : ℕ) (ha : 0 < 1-a) : 0 < factor n a := by
  unfold factor; positivity

private theorem factor_prev (n : ℕ) (ha : 0 < 1-a) :
    factor (n+2) a = (1-a)/(2*π) * factor n a := by
  unfold factor
  rw [pow_add, pow_add, sq_sqrt ha.le, sq_sqrt (by positivity : 0 ≤ 2*π)]
  ring

private theorem factor_deriv (n : ℕ) (ha : 0 < 1-a) :
    HasDerivAt (factor (n+2)) (-((n:ℝ)+1)/(2*(1-a)) * factor (n+2) a) a := by
  have hd := ((hasDerivAt_id' a).const_sub 1).sqrt ha.ne'
  convert (hd.pow (n+2)).div (hd.mul_const ((√(2*π))^(n+2))) (by change √(1-a) * _ ≠ 0; positivity)
    using 1
  · rfl
  simp only [factor, show n+2-1 = n+1 by omega, Nat.cast_add, Nat.cast_ofNat, pow_add,
    Pi.pow_apply, pow_one]
  field_simp
  rw [sq_sqrt ha.le]
  ring

/-- The rational triangular differential system, valid for both parities
and, with `j = true`, for the sum of the freed-coordinate masses. -/
theorem X_deriv (h : Valid (n+2) a) (j : Bool) :
    HasDerivAt (X (n+2) j)
      (-((n:ℝ)+1) * X (n+2) j a / (2 * B (n+2) a) -
       ((n:ℝ)+2)*(n+1) * X n j a / (4*π*B (n+2) a*B (n+1) a)) a := by
  convert (factor_deriv n h.1).mul (link_deriv h j) using 1
  · rfl
  unfold X
  rw [factor_prev n h.1]
  have hp := h.1
  have hb := h.2
  have hb' := h.prev.2
  field_simp
  unfold B; push_cast; ring

def kernel (n : ℕ) (a : ℝ) :=
  ((n:ℝ)+2)*(n+1) / (4*π*B (n+1) a*√(B (n+2) a)*√(B n a))

/-- The Schläfli derivative after multiplying by the square-root determinant. -/
theorem Y_deriv (h : Valid (n+2) a) (j : Bool) :
    HasDerivAt (Y (n+2) j) (-kernel n a * Y n j a) a := by
  have hd : HasDerivAt (B (n+2)) ((n:ℝ)+1) a := by
    convert ((hasDerivAt_id' a).const_mul (((n+2:ℕ):ℝ)-1)).const_add 1 using 1
    · rfl
    push_cast; ring
  convert (hd.sqrt h.2.ne').mul (X_deriv h j) using 1
  · rfl
  unfold kernel Y
  have hb := h.2
  have hb' := h.prev.2
  have hb'' := h.prev.prev.2
  field_simp
  rw [sq_sqrt hb.le]; ring

private theorem small_raw (hn : n ≤ 1) (j : Bool) :
    rawMass n j a = rawMass n j 0 := by
  have e : Q (n := n) (1-a) a = Q (1-0) 0 := by
    funext x
    interval_cases n <;> simp [Q]
    ring
  rw [rawMass, rawMass, mass, mass, e]

theorem Y_small (hn : n ≤ 1) (ha : 0 < 1-a) (j : Bool) :
    Y n j a = (if j then 2*(n:ℝ) else 1) / 2^n := by
  have hl : link n j a = link n j 0 := by simp only [link, small_raw hn (a := a)]
  rw [← Y_zero, Y, Y, X, X, hl]
  interval_cases n <;> simp only [B, factor, Nat.cast_zero, Nat.cast_one, zero_sub, neg_one_mul,
    sub_self, zero_mul, mul_zero, ← sub_eq_add_neg, add_zero, pow_zero, pow_one, sub_zero,
    sqrt_one] <;> field_simp

private theorem along (h : Valid n a) {t : ℝ} (ht : t ∈ Set.uIcc 0 a) : Valid n t := by
  have ham := h.1
  have hab := h.2
  unfold B at hab
  rw [Set.uIcc] at ht
  constructor
  · have := ht.2
    rcases le_total 0 a with ha|ha
    · rw [max_eq_right ha] at this; linarith
    · rw [max_eq_left ha] at this; linarith
  unfold B
  rcases le_total 0 a with ha | ha
  · rw [min_eq_left ha, max_eq_right ha] at ht
    rcases le_total 0 ((n:ℝ)-1) with hn|hn
    · linarith only [mul_nonneg hn ht.1]
    · linarith only [hab, mul_le_mul_of_nonpos_left ht.2 hn]
  · rw [min_eq_right ha, max_eq_left ha] at ht
    rcases le_total 0 ((n:ℝ)-1) with hn|hn
    · linarith only [hab, mul_le_mul_of_nonneg_left ht.1 hn]
    · linarith only [mul_nonneg_of_nonpos_of_nonpos hn ht.2]

private theorem Y_cont (h : Valid n a) (j : Bool) : ContinuousAt (Y n j) a := by
  have hl (b : Bool) := (raw_deriv h b).continuousAt
  have hp := h.1
  unfold Y X factor link
  cases j <;> simp only [ite_true, Bool.false_eq_true, ite_false, add_zero] <;>
    apply ContinuousAt.mul (by unfold B; fun_prop) <;>
    apply ContinuousAt.mul (by fun_prop (disch := positivity)) <;> fun_prop

theorem Y_integral (h : Valid (n+2) a) (j : Bool) :
    Y (n+2) j a = (if j then 2*((n+2:ℕ):ℝ) else 1) / 2^(n+2) -
      ∫ t in (0:ℝ)..a, kernel n t * Y n j t := by
  have hi : IntervalIntegrable (fun t => -kernel n t * Y n j t) volume 0 a := by
    apply ContinuousOn.intervalIntegrable
    intro t ht
    have hv := along h ht
    have hp := hv.2
    have hp' := hv.prev.2
    have hp'' := hv.prev.prev.2
    apply ContinuousAt.continuousWithinAt
    apply ContinuousAt.mul _ (Y_cont hv.prev.prev j)
    have hc (k : ℕ) : Continuous (B k) := by unfold B; fun_prop
    unfold kernel; fun_prop (disch := positivity)
  have e := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t ht => Y_deriv (along h ht) j) hi
  simp only [neg_mul, intervalIntegral.integral_neg, Y_zero] at e
  linarith only [e]

/-- A finite tower of one-dimensional definite integrals; the recursion
bottoms out at dimension zero or one. -/
def tower (j : Bool) : ℕ → ℝ → ℝ
  | 0, _ => if j then 0 else 1
  | 1, _ => if j then 1 else 1/2
  | n+2, a => (if j then 2*((n+2:ℕ):ℝ) else 1) / 2^(n+2) -
      ∫ t in (0:ℝ)..a, kernel n t * tower j n t

theorem Y_eq_tower (h : Valid n a) (j : Bool) : Y n j a = tower j n a := by
  induction n using Nat.twoStepInduction generalizing a with
  | zero => rw [Y_small (by decide) h.1, tower]; cases j <;> norm_num
  | one => rw [Y_small (by decide) h.1, tower]; cases j <;> norm_num
  | more n ih _ =>
    rw [Y_integral h, tower]
    congr 1
    exact intervalIntegral.integral_congr fun t ht => by rw [ih (along h ht).prev.prev]

theorem rawMass_eq_tower (h : Valid n a) (j : Bool) :
    rawMass n j a =
      (tower j n a - if j then n * tower false n a else 0) / (√(B n a)*factor n a) := by
  rw [← Y_eq_tower h j, ← Y_eq_tower h false]
  have hf := factor_pos n h.1
  have hb := h.2
  rw [eq_div_iff (by positivity)]
  cases j <;> simp only [Y, X, link, ite_true, Bool.false_eq_true, ite_false] <;> ring

/-- Base inputs for `Moments.evaluate`, also allowing non-unit diagonal. -/
theorem mass_eq_tower {m : ℝ} (hd : 0 < m+a) (hm : 0 < m) (hb : 0 < m+n*a) (j : Bool) :
    mass m a n j = let t := a/(m+a)
      (√(m+a)^n)⁻¹ * ((tower j n t - if j then n * tower false n t else 0) /
        (√(B n t)*factor n t)) := by
  have hv : Valid n (a/(m+a)) := by
    constructor
    · exact sub_pos.mpr ((div_lt_one hd).mpr (by linarith))
    unfold B
    field_simp; linarith
  rw [mass_scale _ _ hd]
  exact congrArg _ (rawMass_eq_tower hv j)

end Mass
end
end SphericalCovering.ChartGaussian.Moments
