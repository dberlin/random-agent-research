module

public import ChartDirichlet
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
public import Mathlib.Analysis.Calculus.LocalExtr.Rolle

@[expose] public section

namespace SphericalCovering.ChartGaussian.Dirichlet

open MeasureTheory Polynomial Finset Real
open scoped Classical Topology

noncomputable section

/-- Rolle supplies one new zero in each open gap between consecutive zeros. -/
private theorem rolle_gaps {f g : ℝ → ℝ} (hd : ∀ x, 0 ≤ x → HasDerivAt f (g x) x)
    (S : Finset ℝ) (hs : S.Nonempty) (hf : ∀ x ∈ S, 0 ≤ x ∧ f x = 0) :
    ∃ T : Finset ℝ, T.card + 1 = S.card ∧ Disjoint T S ∧ ∀ t ∈ T, 0 ≤ t ∧ g t = 0 := by
  let D := S.erase (S.max' hs)
  have step (x : D) : ∃ t, x.val < t ∧ g t = 0 ∧ ∀ y ∈ S, x.val < y → t < y := by
    obtain ⟨hx, hxS⟩ := mem_erase.mp x.property
    have hu : (S.filter (x.val < ·)).Nonempty :=
      ⟨S.max' hs, mem_filter.mpr ⟨max'_mem S hs, lt_of_le_of_ne (le_max' _ _ hxS) hx⟩⟩
    let y := (S.filter (x.val < ·)).min' hu
    obtain ⟨hyS, hxy⟩ := mem_filter.mp (min'_mem _ hu)
    have hc : ContinuousOn f (Set.Icc x.val y) := fun a ha =>
      (hd a ((hf x.val hxS).1.trans ha.1)).continuousAt.continuousWithinAt
    obtain ⟨t, ht, he⟩ := exists_hasDerivAt_eq_zero hxy hc ((hf _ hxS).2.trans (hf _ hyS).2.symm)
      (fun a ha => hd a ((hf x.val hxS).1.trans ha.1.le))
    exact ⟨t, ht.1, he, fun z hz hxz => ht.2.trans_le (min'_le _ _ (mem_filter.mpr ⟨hz, hxz⟩))⟩
  choose t ht using step
  have strict : StrictMono t := fun x y hxy =>
    ((ht x).2.2 _ (mem_erase.mp y.property).2 hxy).trans (ht y).1
  refine ⟨univ.image t, ?_, disjoint_left.mpr ?_, ?_⟩
  · rw [card_image_of_injective _ strict.injective, card_univ, Fintype.card_coe,
      show D.card = S.card - 1 from card_erase_of_mem (max'_mem S hs),
      Nat.sub_add_cancel (card_pos.mpr hs)]
  · intro y hy hyS
    obtain ⟨x, _, rfl⟩ := mem_image.mp hy
    exact (lt_irrefl _) ((ht x).2.2 _ hyS (ht x).1)
  · intro y hy
    obtain ⟨x, _, rfl⟩ := mem_image.mp hy
    exact ⟨(hf _ (mem_erase.mp x.property).2).1.trans (ht x).1.le, (ht x).2.1⟩

private theorem repeated_rolle (J : ℕ → ℝ → ℝ) (k : ℕ)
    (hd : ∀ j < k, ∀ x, 0 ≤ x → HasDerivAt (J j) (J (j+1) x) x)
    (S : Finset ℝ) (hc : k < S.card) (hf : ∀ x ∈ S, 0 ≤ x ∧ J 0 x = 0) :
    ∃ x, 0 ≤ x ∧ J k x = 0 := by
  induction k generalizing J S with
  | zero => exact (card_pos.mp hc).imp fun x hx => hf x hx
  | succ k ih =>
    obtain ⟨T, ht, _, hg⟩ := rolle_gaps (hd 0 (by omega)) S (card_pos.mp (by omega)) hf
    exact ih (fun j => J (j+1)) (fun j hj => hd _ (by omega)) T (by omega) hg

private def nodePoly (S : Finset ℝ) : ℝ[X] := X * (∏ t ∈ S, (X - C t)) ^ 2

private theorem node_deriv (S : Finset ℝ) (x : ℝ) :
    (derivative^[2 * S.card + 1] (nodePoly S)).eval x = ((2 * S.card + 1).factorial : ℝ) := by
  let p := ∏ t ∈ S, (X - C t)
  have hmono : p.Monic := monic_prod_of_monic _ _ fun _ _ => monic_X_sub_C _
  have hp : p.natDegree = S.card := by
    rw [show p = ∏ t ∈ S, (X - C t) from rfl,
      natDegree_prod_of_monic _ _ fun _ _ => monic_X_sub_C _]
    simp
  have hm : (nodePoly S).Monic := monic_X.mul (hmono.pow _)
  have hn : (nodePoly S).natDegree = 2 * S.card + 1 := by
    change (X * p ^ 2).natDegree = _
    rw [natDegree_mul X_ne_zero (pow_ne_zero _ hmono.ne_zero), natDegree_pow, hp, natDegree_X]
    omega
  have he := natDegree_iterate_derivative (nodePoly S) (2 * S.card + 1)
  rw [hn, Nat.sub_self] at he
  rw [eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero he), eval_C,
    coeff_iterate_derivative]
  simp [← hn, coeff_natDegree, hm.leadingCoeff, Nat.descFactorial_self]

/-- A polynomial of degree at most `2|S|` agreeing at zero and agreeing to first
order at every point of `S` majorizes `J 0` on the full nonnegative ray. -/
theorem hermite_upper (S : Finset ℝ) (hs : ∀ t ∈ S, 0 < t)
    (J : ℕ → ℝ → ℝ) (hd : ∀ j < 2 * S.card + 1, ∀ x, 0 ≤ x → HasDerivAt (J j) (J (j+1) x) x)
    (hsign : ∀ x, 0 ≤ x → J (2 * S.card + 1) x ≤ 0)
    (P : ℝ[X]) (hP : P.natDegree ≤ 2 * S.card) (h0 : J 0 0 = P.eval 0)
    (hval : ∀ t ∈ S, J 0 t = P.eval t) (hder : ∀ t ∈ S, J 1 t = P.derivative.eval t)
    {x : ℝ} (hx : 0 ≤ x) : J 0 x ≤ P.eval x := by
  by_contra! hbad
  have hx0 : x ≠ 0 := fun e => hbad.ne (e ▸ h0.symm)
  have hxS : x ∉ S := fun h => hbad.ne (hval x h).symm
  have hn : 0 ∉ S := fun h => (lt_irrefl _) (hs 0 h)
  let Q := nodePoly S
  have hQ : 0 < Q.eval x := by
    have he : (∏ t ∈ S, (x - t)) ≠ 0 := prod_ne_zero_iff.mpr fun t ht =>
      sub_ne_zero.mpr fun e => hxS (e.symm ▸ ht)
    simpa [Q, nodePoly, eval_prod] using mul_pos (lt_of_le_of_ne hx hx0.symm) (sq_pos_of_ne_zero he)
  let c := (J 0 x - P.eval x) / Q.eval x
  have hc : 0 < c := div_pos (sub_pos.mpr hbad) hQ
  let F := fun j y => J j y - (derivative^[j] P).eval y - c * (derivative^[j] Q).eval y
  have hF (j : ℕ) (hj : j < 2 * S.card + 1) (y : ℝ) (hy : 0 ≤ y) :
      HasDerivAt (F j) (F (j+1) y) y := by
    simp only [F, Function.iterate_succ_apply']
    exact ((hd j hj y hy).sub ((derivative^[j] P).hasDerivAt y)).sub
      (((derivative^[j] Q).hasDerivAt y).const_mul c)
  have hnodes (t : ℝ) (ht : t ∈ S) : F 0 t = 0 ∧ F 1 t = 0 := by
    have he : (∏ a ∈ S, (X - C a)).eval t = 0 := by
      rw [eval_prod]; exact prod_eq_zero ht (by simp)
    simp [F, Q, nodePoly, derivative_mul, derivative_pow, he, hval t ht, hder t ht]
  let A := insert x (insert 0 S)
  have hA (y : ℝ) (hy : y ∈ A) : 0 ≤ y ∧ F 0 y = 0 := by
    rcases mem_insert.mp hy with rfl | hy
    · exact ⟨hx, by simp [F, c, hQ.ne']⟩
    rcases mem_insert.mp hy with rfl | hy
    · simp [F, h0, Q, nodePoly]
    exact ⟨(hs y hy).le, (hnodes y hy).1⟩
  obtain ⟨T, ht, hdj, ht'⟩ := rolle_gaps (hF 0 (by omega)) A (insert_nonempty _ _) hA
  have hdis : Disjoint T S := hdj.mono_right (by intro t ht; simp [A, ht])
  have hcard : 2 * S.card < (T ∪ S).card := by
    have he : A.card = S.card + 2 := by simp [A, hx0, hxS, hn]
    rw [card_union_of_disjoint hdis]; omega
  obtain ⟨z, hz, he⟩ := repeated_rolle (fun j => F (j+1)) (2 * S.card)
    (fun j hj => hF _ (by omega)) (T ∪ S) hcard (by
      intro t ht
      rcases mem_union.mp ht with h | h
      · exact ht' _ h
      exact ⟨(hs t h).le, (hnodes t h).2⟩)
  simp only [F, iterate_derivative_eq_zero (show P.natDegree < 2 * S.card + 1 by omega),
    eval_zero, sub_zero, Q, node_deriv] at he
  exact (hsign z hz).not_gt (by rw [sub_eq_zero.mp he]; positivity)

variable {n : ℕ} {γ : ℝ}

/-- Positive coefficient of the `j`th derivative of the inverse power. -/
def rising (n : ℕ) : ℕ → ℝ
  | 0 => 1
  | j + 1 => rising n j * (n / 2 + 4 + j : ℝ)

theorem rising_pos (n j : ℕ) : 0 < rising n j := by
  induction j with
  | zero => simp [rising]
  | succ j ih => rw [rising]; positivity

def powerJet (n : ℕ) (a : ℝ) (j : ℕ) (x : ℝ) :=
  ((-a) ^ j * rising n j) * (1 + a * x) ^ (-((n : ℝ) / 2 + 4 + j))

theorem powerJet_deriv (n j : ℕ) {a x : ℝ} (h : 0 < 1 + a * x) :
    HasDerivAt (powerJet n a j) (powerJet n a (j+1) x) x := by
  unfold powerJet
  have hd : HasDerivAt (fun y : ℝ => 1 + a * y) a x := by
    simpa using ((hasDerivAt_id' x).const_mul a).const_add 1
  convert (hd.rpow_const (p := -((n : ℝ) / 2 + 4 + j)) (.inl h.ne')).const_mul
    ((-a) ^ j * rising n j) using 1
  rw [pow_succ, rising, Nat.cast_succ,
    show -((n : ℝ) / 2 + 4 + (j + 1 : ℝ)) = -((n : ℝ) / 2 + 4 + j) - 1 by ring]
  ring

private theorem powerJet_sign (n k : ℕ) {a x : ℝ} (ha : 0 ≤ a) (hx : 0 ≤ x) :
    powerJet n a (2 * k + 1) x ≤ 0 := by
  unfold powerJet
  rw [pow_succ, pow_mul]
  have := rising_pos n (2*k+1)
  exact mul_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos
      (by positivity) (neg_nonpos.mpr ha)) this.le) (by positivity)

/-- Derivatives with respect to `v` of the exact integral kernel `h_*`. -/
def kernelJet (n : ℕ) (γ : ℝ) (j : ℕ) (x : ℝ) :=
  ∫ t in (0 : ℝ)..1, t ^ 3 / 6 * powerJet n (t * γ) j x

theorem kernelJet_zero (n : ℕ) (γ x : ℝ) : kernelJet n γ 0 x = kernel n (γ * x) := by
  simp [kernelJet, kernel, powerJet, rising, mul_assoc]

theorem kernelJet_deriv (n j : ℕ) (hγ : 0 ≤ γ) {x : ℝ} (hx : 0 ≤ x) :
    HasDerivAt (kernelJet n γ j) (kernelJet n γ (j+1) x) x := by
  let I := Set.Icc (-(1 / (γ+1))) (x+1)
  have hI : I ∈ 𝓝 x := Icc_mem_nhds (lt_of_lt_of_le (by
    exact neg_neg_of_pos (by positivity : 0 < 1 / (γ + 1))) hx) (by linarith)
  let f := fun (k : ℕ) (v t : ℝ) => t ^ 3 / 6 * powerJet n (t * γ) k v
  have hp (v : ℝ) (hv : v ∈ I) (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
      0 < 1 + t * γ * v := by
    have hb : γ * v > -1 := by
      have h := mul_le_mul_of_nonneg_left hv.1 hγ
      have h' : γ * -(1 / (γ + 1)) > -1 := by field_simp; linarith
      exact h'.trans_le h
    rcases ht.1.eq_or_lt with e | h
    · simp [← e]
    linarith only [ht.2, mul_lt_mul_of_pos_left hb h]
  have hcont (k : ℕ) : ContinuousOn (Function.uncurry (f k)) (I ×ˢ Set.Icc (0 : ℝ) 1) := by
    unfold f Function.uncurry powerJet
    refine ContinuousOn.mul (by fun_prop) (ContinuousOn.mul (by fun_prop)
      (ContinuousOn.rpow_const (by fun_prop) ?_))
    exact fun y hy => Or.inl (hp y.1 hy.1 y.2 hy.2).ne'
  have hslice (k : ℕ) (v : ℝ) (hv : v ∈ I) : IntervalIntegrable (f k v) volume 0 1 := by
    apply ContinuousOn.intervalIntegrable_of_Icc zero_le_one
    exact (hcont k).comp (f := fun t => (v, t)) (by fun_prop) (fun t ht => ⟨hv, ht⟩)
  obtain ⟨B, hB⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn (hcont (j+1))
  refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume) (F := f j) (F' := f (j+1)) (bound := fun _ => B) hI ?_
    (hslice j x (mem_of_mem_nhds hI)) (by
      rw [Set.uIoc_of_le zero_le_one]
      exact (hslice _ x (mem_of_mem_nhds hI)).aestronglyMeasurable)
    ?_ intervalIntegrable_const ?_).2
  · rw [Set.uIoc_of_le zero_le_one]
    filter_upwards [hI] with v hv using (hslice j v hv).aestronglyMeasurable
  · rw [Set.uIoc_of_le zero_le_one]
    exact Filter.Eventually.of_forall fun t ht v hv => hB (v,t) ⟨hv, ht.1.le, ht.2⟩
  · rw [Set.uIoc_of_le zero_le_one]
    exact Filter.Eventually.of_forall fun t ht v hv =>
      (powerJet_deriv n j (hp v hv t ⟨ht.1.le, ht.2⟩)).const_mul _

theorem kernelJet_sign (n k : ℕ) (hγ : 0 ≤ γ) {x : ℝ} (hx : 0 ≤ x) :
    kernelJet n γ (2*k+1) x ≤ 0 := by
  unfold kernelJet
  rw [intervalIntegral.integral_of_le zero_le_one]
  apply integral_nonpos_of_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  exact mul_nonpos_of_nonneg_of_nonpos (div_nonneg (pow_nonneg ht.1.le _) (by norm_num))
    (powerJet_sign n k (mul_nonneg ht.1.le hγ) hx)

/-- In particular `|S| = 2` and `|S| = 4` give the fourth- and eighth-degree
upper interpolants with the fifth and ninth derivative signs, respectively. -/
theorem kernel_hermite_upper (n : ℕ) (hγ : 0 ≤ γ) (S : Finset ℝ) (hs : ∀ t ∈ S, 0 < t)
    (P : ℝ[X]) (hP : P.natDegree ≤ 2 * S.card) (h0 : kernel n 0 = P.eval 0)
    (hval : ∀ t ∈ S, kernel n (γ * t) = P.eval t)
    (hder : ∀ t ∈ S, deriv (fun v => kernel n (γ * v)) t = P.derivative.eval t)
    {x : ℝ} (hx : 0 ≤ x) : kernel n (γ * x) ≤ P.eval x := by
  rw [← kernelJet_zero]
  refine hermite_upper S hs (kernelJet n γ) (fun j _ _ hy => kernelJet_deriv n j hγ hy)
    (fun _ hy => kernelJet_sign n S.card hγ hy) P hP (by simpa [kernelJet_zero] using h0)
    (fun t ht => by rw [kernelJet_zero, hval t ht]) ?_ hx
  intro t ht
  have he : kernelJet n γ 0 = fun v => kernel n (γ * v) := funext (kernelJet_zero n γ)
  rw [← hder t ht, ← he, (kernelJet_deriv n 0 hγ (hs t ht).le).deriv]

private def integrand (F : Vec n → ℝ) (z : Dir n) :=
  if z.val ∈ positiveCone n then (total z.val ^ n)⁻¹ * F (simplex z.val) else 0

private theorem integrand_integrable (hn : 0 < n) {F : Vec n → ℝ} (hf : Continuous F) :
    Integrable (integrand F) (volume : Measure (Vec n)).toSphere := by
  let g := fun _ : Vec n => (1 : ℝ)
  have h1 : Integrable (integrand g) (volume : Measure (Vec n)).toSphere := by
    by_contra h
    exact one_ne_zero ((uniform_one hn).symm.trans (mul_eq_zero_of_right _ (integral_undef h)))
  obtain ⟨B,hB⟩ := (isCompact_Icc (a := (0 : Vec n)) (b := (1 : Vec n))).exists_bound_of_continuousOn
    hf.continuousOn
  have hm : Measurable (integrand F) := by
    apply Measurable.ite (measurable_subtype_coe open_positiveCone.measurableSet) _ measurable_const
    unfold simplex total
    have := hf.measurable
    fun_prop
  refine (h1.mul_const B).mono' hm.aestronglyMeasurable (Filter.Eventually.of_forall fun z => ?_)
  simp only [integrand, g]
  split
  · next hz =>
    have hp := total_pos hn hz
    have hc : simplex z.val ∈ Set.Icc (0 : Vec n) 1 := by
      have h (i : Fin n) : 0 < simplex z.val i := mul_pos (inv_pos.mpr hp) (hz i)
      refine ⟨fun i => (h i).le, fun i => ?_⟩
      exact (single_le_sum (f := simplex z.val) (fun i _ => (h i).le) (mem_univ i)).trans
        (simplex_total hn hz).le
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (total z.val ^ n)⁻¹),
      mul_one]
    exact mul_le_mul_of_nonneg_left (by simpa using hB _ hc) (by positivity)
  · simp

theorem uniform_sum {ι : Type} (hn : 0 < n) (s : Finset ι) (F : ι → Vec n → ℝ)
    (h : ∀ i ∈ s, Continuous (F i)) :
    uniform (fun z => ∑ i ∈ s, F i z) = ∑ i ∈ s, uniform (F i) := by
  have he : integrand (fun z => ∑ i ∈ s, F i z) = fun z => ∑ i ∈ s, integrand (F i) z := by
    funext z
    simp only [integrand]
    split <;> simp [Finset.mul_sum]
  unfold uniform
  rw [← Finset.mul_sum]
  congr 1
  change (∫ z, integrand (fun z => ∑ i ∈ s, F i z) z ∂(volume : Measure (Vec n)).toSphere) = _
  rw [he, integral_finsetSum _ (fun i hi => integrand_integrable hn (h i hi))]
  rfl

theorem uniform_const_mul (c : ℝ) (F : Vec n → ℝ) :
    uniform (fun z => c * F z) = c * uniform F := by
  rw [uniform, angular_mul, uniform, mul_left_comm]

/-- `p + 2eᵢ` includes coordinates where `p i` was zero. -/
def bump (p : Fin n → ℕ) (i j : Fin n) : ℕ := p j + if j = i then 2 else 0

def momentA (p : Fin n → ℕ) : ℕ → ℕ
  | 0 => ∏ i, (p i).factorial
  | j+1 => ∑ i, momentA (bump p i) j

def mixed (p : Fin n → ℕ) (j : ℕ) (z : Vec n) :=
  monomial p z * ((n : ℝ) * ∑ i, z i ^ 2) ^ j

theorem mixed_succ (p : Fin n → ℕ) (j : ℕ) :
    mixed p (j+1) = fun z => (n : ℝ) * ∑ i, mixed (bump p i) j z := by
  funext z
  have hm (i : Fin n) : monomial (bump p i) z = monomial p z * z i ^ 2 := by
    simp only [monomial, bump, pow_add, prod_mul_distrib]
    rw [prod_eq_single i (s := univ) (f := fun k => z k ^ (if k = i then 2 else 0))]
    · simp
    · intro k _ hk; simp [hk]
    · simp
  simp only [mixed, hm, ← Finset.sum_mul, ← Finset.mul_sum, pow_succ]
  ring

/-- Exact recurrence for arbitrary total degree, in particular the degree-eight
patterns of the quartic graph expansion. -/
theorem uniform_mixed (hn : 0 < n) (p : Fin n → ℕ) (j : ℕ) :
    uniform (mixed p j) = (n : ℝ) ^ j * (momentA p j : ℝ) /
      (n.ascFactorial ((∑ i, p i) + 2 * j) : ℝ) := by
  induction j generalizing p with
  | zero =>
    have he : (n-1 + ∑ i, p i).factorial = (n-1).factorial * n.ascFactorial (∑ i, p i) := by
      rw [Nat.factorial_mul_ascFactorial' _ _ hn, show n - 1 + ∑ i, p i = n + (∑ i, p i) - 1 by omega]
    have hmix : mixed p 0 = monomial p := by funext x; simp [mixed]
    rw [hmix, uniform_monomial hn, he]
    simp only [momentA, pow_zero, one_mul, mul_zero, add_zero, Nat.cast_prod, Nat.cast_mul]
    exact mul_div_mul_left _ _ (by positivity)
  | succ j ih =>
    rw [mixed_succ, uniform_const_mul, uniform_sum hn univ (fun i => mixed (bump p i) j)
      (by intro i _; unfold mixed monomial; fun_prop)]
    have hsum (i : Fin n) : (∑ k, bump p i k) + 2 * j = (∑ k, p k) + 2 * (j+1) := by
      simp only [bump, sum_add_distrib, sum_ite_eq', mem_univ, ite_true]; omega
    simp only [ih, hsum, momentA, Nat.cast_sum, ← sum_div, ← Finset.mul_sum]
    rw [pow_succ']; ring

theorem uniform_expansion (hn : 0 < n) (p : Fin n → ℕ) (c : ℕ → ℝ) (s : Finset ℕ) :
    uniform (fun z => monomial p z * ∑ j ∈ s, c j * (spread z + 1) ^ j) =
      ∑ j ∈ s, c j * ((n : ℝ) ^ j * (momentA p j : ℝ) /
        (n.ascFactorial ((∑ i, p i) + 2 * j) : ℝ)) := by
  have e (z : Vec n) : monomial p z * (∑ j ∈ s, c j * (spread z + 1) ^ j) =
      ∑ j ∈ s, c j * mixed p j z := by
    rw [Finset.mul_sum]
    exact sum_congr rfl fun j _ => by simp only [mixed, spread, sub_add_cancel]; ring
  simp only [e]
  rw [uniform_sum hn s (fun j z => c j * mixed p j z) (by
    intro j _
    unfold mixed monomial
    fun_prop)]
  simp only [uniform_const_mul, uniform_mixed hn]

/-- Translate the polynomial to powers of `v+1` before using the recurrence. -/
theorem uniform_polynomial (hn : 0 < n) (p : Fin n → ℕ) (P : ℝ[X]) :
    uniform (fun z => monomial p z * P.eval (spread z)) =
      let Q := P.comp (X - 1)
      ∑ j ∈ Q.support, Q.coeff j * ((n : ℝ) ^ j * (momentA p j : ℝ) /
        (n.ascFactorial ((∑ i, p i) + 2 * j) : ℝ)) := by
  let Q := P.comp (X - 1)
  have he (v : ℝ) : P.eval v = ∑ j ∈ Q.support, Q.coeff j * (v + 1) ^ j := by
    change _ = Q.sum (fun j c => c * (v + 1) ^ j)
    rw [← eval_eq_sum]
    simp [Q, eval_comp]
  simp_rw [he]
  exact uniform_expansion hn p Q.coeff Q.support

theorem kernel_zero (n : ℕ) : kernel n 0 = 1 / 24 := by
  simp only [kernel, mul_zero, add_zero, Real.one_rpow, mul_one]
  have h (x : ℝ) : HasDerivAt (fun t : ℝ => t ^ 4 / 24) (x ^ 3 / 6) x := by
    convert ((hasDerivAt_id' x).pow 4).div_const 24 using 1
    norm_num; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => h x)
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  norm_num

/-- Contribution of one side of the linear hat at `a`; `d` is `±1/12`.
These are the four binomial terms after integration. -/
def hat (a d : ℝ) := a^3 / 144 + 3 * a^2 * d / 432 + 3 * a * d^2 / 864 + d^3 / 1440

def chord (a c d t : ℝ) := t^3 / 6 * ((1 - 12 * (t-a)) * c + 12 * (t-a) * d)

theorem hat_integral (a c d : ℝ) :
    (∫ t in a..a + 1/12, chord a c d t) =
      hat a (1/12) * c + hat (a + 1/12) (-1/12) * d := by
  let F := fun t : ℝ => t^4 * (((1+12*a)*c - 12*a*d)/24) + t^5 * (2/5 * (d-c))
  have h (x : ℝ) : HasDerivAt F (chord a c d x) x := by
    convert (((hasDerivAt_id' x).pow 4).mul_const (((1+12*a)*c - 12*a*d)/24)).add
      (((hasDerivAt_id' x).pow 5).mul_const (2/5 * (d-c))) using 1
    unfold chord; norm_num; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => h x)
    (Continuous.intervalIntegrable (by unfold chord; fun_prop) _ _)]
  unfold F hat
  ring

theorem hat_nonneg {a : ℝ} (ha : 0 ≤ a) :
    0 ≤ hat a (1/12) ∧ 0 ≤ hat (a + 1/12) (-1/12) := by
  constructor
  · unfold hat; positivity
  have h : 0 ≤ ∫ t in a..a + 1/12, chord a 0 1 t := by
    apply intervalIntegral.integral_nonneg (by linarith)
    intro t ht
    have ht0 := ha.trans ht.1
    have ht1 := sub_nonneg.mpr ht.1
    simp only [chord, mul_zero, zero_add, mul_one]
    positivity
  rw [hat_integral] at h
  simpa using h

theorem invPower_chord {x y t p : ℝ} (hx : 0 < x) (hy : 0 < y)
    (ht : 0 ≤ t) (ht' : t ≤ 1) (hp : p ≤ 0) :
    ((1-t) * x + t * y) ^ p ≤ (1-t) * x ^ p + t * y ^ p := by
  let z := (1-t) * x + t * y
  have hz : 0 < z := by
    unfold z
    rcases ht.eq_or_lt with h | h
    · simp [← h, hx]
    exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr ht') hx.le) (mul_pos h hy)
  have h (v : ℝ) (hv : 0 < v) : z ^ p * (1 + p * (v / z - 1)) ≤ v ^ p := by
    rw [← le_div_iff₀' (Real.rpow_pos_of_pos hz p), ← div_rpow hv.le hz.le,
      Real.rpow_def_of_pos (div_pos hv hz)]
    apply le_trans _ (Real.add_one_le_exp _)
    linarith only [mul_le_mul_of_nonpos_left (Real.log_le_sub_one_of_pos (div_pos hv hz)) hp]
  apply le_trans _ (add_le_add (mul_le_mul_of_nonneg_left (h x hx) (sub_nonneg.mpr ht'))
    (mul_le_mul_of_nonneg_left (h y hy) ht))
  change z ^ p ≤ _
  apply le_of_eq
  field_simp
  unfold z
  ring

def hatJet (n : ℕ) (γ : ℝ) (j : ℕ) (v : ℝ) :=
  ∑ i ∈ range 12, let a := (i : ℝ) / 12
    hat a (1/12) * powerJet n (a * γ) j v +
      hat (a + 1/12) (-1/12) * powerJet n ((a + 1/12) * γ) j v

theorem kernel_le_hat (n : ℕ) (hγ : 0 ≤ γ) {v : ℝ} (hv : 0 ≤ v) :
    kernel n (γ * v) ≤ hatJet n γ 0 v := by
  let p := -((n : ℝ) / 2 + 4)
  let f := fun t : ℝ => t ^ 3 / 6 * (1 + t * (γ * v)) ^ p
  have hi (a : ℝ) (ha : 0 ≤ a) : IntervalIntegrable f volume a (a + 1/12) := by
    apply ContinuousOn.intervalIntegrable_of_Icc (by linarith)
    unfold f
    refine ContinuousOn.mul (by fun_prop) (ContinuousOn.rpow_const (by fun_prop) ?_)
    exact fun t ht => Or.inl (by have := ha.trans ht.1; positivity)
  have he := intervalIntegral.sum_integral_adjacent_intervals (a := fun i => (i : ℝ) / 12)
    (n := 12) (f := f) (μ := volume) (by
      intro i _
      rw [Nat.cast_succ, add_div]
      exact hi _ (by positivity))
  norm_num only [Nat.cast_zero, zero_div, Nat.cast_ofNat, div_self (by norm_num : (12 : ℝ) ≠ 0)] at he
  change (∫ t in (0 : ℝ)..1, f t) ≤ _
  rw [← he]
  refine sum_le_sum fun i _ => ?_
  rw [Nat.cast_succ, add_div]
  let a := (i : ℝ) / 12
  have ha : 0 ≤ a := by unfold a; positivity
  dsimp only
  rw [← hat_integral]
  apply intervalIntegral.integral_mono_on (by linarith) (hi a ha)
    (Continuous.intervalIntegrable (by unfold chord; fun_prop) _ _)
  intro t ht
  have ht0 := ha.trans ht.1
  have hp : p ≤ 0 := neg_nonpos.mpr (by positivity)
  have h := invPower_chord (x := 1 + a * γ * v) (y := 1 + (a + 1/12) * γ * v)
    (t := 12 * (t-a)) (by positivity) (by positivity) (by linarith [ht.1]) (by linarith [ht.2]) hp
  rw [show (1-12*(t-a)) * (1+a*γ*v) + 12*(t-a) * (1+(a+1/12)*γ*v) = 1 + t*(γ*v) by ring] at h
  simpa only [f, chord, powerJet, rising, pow_zero, one_mul, Nat.cast_zero, add_zero, p, a] using
    mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ t^3 / 6)

theorem hatJet_deriv (n j : ℕ) (hγ : 0 ≤ γ) {v : ℝ} (hv : 0 ≤ v) :
    HasDerivAt (hatJet n γ j) (hatJet n γ (j+1) v) v := by
  unfold hatJet
  apply HasDerivAt.fun_sum
  intro i _
  dsimp only
  exact ((powerJet_deriv n j (by positivity)).const_mul _).add
    ((powerJet_deriv n j (by positivity)).const_mul _)

theorem hatJet_sign (n k : ℕ) (hγ : 0 ≤ γ) {v : ℝ} (hv : 0 ≤ v) :
    hatJet n γ (2*k+1) v ≤ 0 := by
  refine sum_nonpos fun i _ => ?_
  obtain ⟨hl,hr⟩ := hat_nonneg (by positivity : 0 ≤ (i : ℝ) / 12)
  exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos hl (powerJet_sign n k (by positivity) hv))
    (mul_nonpos_of_nonneg_of_nonpos hr (powerJet_sign n k (by positivity) hv))

theorem hat_hermite_upper (n : ℕ) (hγ : 0 ≤ γ) (S : Finset ℝ) (hs : ∀ t ∈ S, 0 < t)
    (P : ℝ[X]) (hP : P.natDegree ≤ 2 * S.card) (h0 : hatJet n γ 0 0 = P.eval 0)
    (hval : ∀ t ∈ S, hatJet n γ 0 t = P.eval t)
    (hder : ∀ t ∈ S, hatJet n γ 1 t = P.derivative.eval t)
    {x : ℝ} (hx : 0 ≤ x) : kernel n (γ * x) ≤ P.eval x :=
  (kernel_le_hat n hγ hx).trans (hermite_upper S hs (hatJet n γ)
    (fun j _ _ hy => hatJet_deriv n j hγ hy) (fun _ hy => hatJet_sign n S.card hγ hy)
    P hP h0 hval hder hx)

/-- The pointwise comparison survives multiplication by the signed graph polynomial
`V⁴` before integration and expansion of its coefficients. -/
theorem uniform_kernel_of_le (hn : 0 < n) (hγ : 0 ≤ γ) (P : ℝ[X])
    (hle : ∀ x, 0 ≤ x → kernel n (γ * x) ≤ P.eval x)
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (b : Module.Basis (Fin n) ℝ E) (u : ℝ) :
    uniform (fun z => V b u z ^ 4 * kernel n (γ * spread z)) ≤
      uniform (fun z => V b u z ^ 4 * P.eval (spread z)) := by
  let f := fun z => V b u z ^ 4 * kernel n (γ * spread z)
  let g := fun z => V b u z ^ 4 * P.eval (spread z)
  have hg : Continuous g := by
    apply Continuous.mul
    · unfold V; fun_prop
    have hp : Continuous (fun v => P.eval v) := continuous_iff_continuousAt.mpr
      fun v => (P.hasDerivAt v).continuousAt
    exact hp.comp (show Continuous (spread (n := n)) by unfold spread; fun_prop)
  apply mul_le_mul_of_nonneg_left _ (by positivity : 0 ≤ ((n-1).factorial : ℝ))
  refine integral_mono_of_nonneg (f := integrand f) ?_ (integrand_integrable hn hg) ?_
  · refine Filter.Eventually.of_forall fun z => ?_
    dsimp only [integrand, f, Pi.zero_apply]
    split
    · next hz =>
      have hp := total_pos hn hz
      have hk := kernel_nonneg n (mul_nonneg hγ (spread_nonneg (simplex_total hn hz)))
      positivity
    exact le_rfl
  · refine Filter.Eventually.of_forall fun z => ?_
    dsimp only [integrand, f, g]
    split
    · next hz =>
      have hp := total_pos hn hz
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (hle _ (spread_nonneg (simplex_total hn hz))) (by positivity)) (by positivity)
    exact le_rfl

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem uniform_kernel_le (hn : 0 < n) (hγ : 0 ≤ γ) (S : Finset ℝ) (hs : ∀ t ∈ S, 0 < t)
    (P : ℝ[X]) (hP : P.natDegree ≤ 2 * S.card) (h0 : P.eval 0 = 1/24)
    (hval : ∀ t ∈ S, kernel n (γ * t) = P.eval t)
    (hder : ∀ t ∈ S, deriv (fun v => kernel n (γ * v)) t = P.derivative.eval t)
    (b : Module.Basis (Fin n) ℝ E) (u : ℝ) :
    uniform (fun z => V b u z ^ 4 * kernel n (γ * spread z)) ≤
      uniform (fun z => V b u z ^ 4 * P.eval (spread z)) :=
  uniform_kernel_of_le hn hγ P (fun _ => kernel_hermite_upper n hγ S hs P hP
    ((kernel_zero _).trans h0.symm) hval hder) b u

theorem uniform_hat_le (hn : 0 < n) (hγ : 0 ≤ γ) (S : Finset ℝ) (hs : ∀ t ∈ S, 0 < t)
    (P : ℝ[X]) (hP : P.natDegree ≤ 2 * S.card) (h0 : hatJet n γ 0 0 = P.eval 0)
    (hval : ∀ t ∈ S, hatJet n γ 0 t = P.eval t)
    (hder : ∀ t ∈ S, hatJet n γ 1 t = P.derivative.eval t)
    (b : Module.Basis (Fin n) ℝ E) (u : ℝ) :
    uniform (fun z => V b u z ^ 4 * kernel n (γ * spread z)) ≤
      uniform (fun z => V b u z ^ 4 * P.eval (spread z)) :=
  uniform_kernel_of_le hn hγ P (fun _ => hat_hermite_upper n hγ S hs P hP h0 hval hder) b u

end

end SphericalCovering.ChartGaussian.Dirichlet
