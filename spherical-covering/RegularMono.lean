module

public import OrthantPrice
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

@[expose] public section

noncomputable section
namespace SphericalCovering
namespace RegularMono
open MeasureTheory Real Set
open scoped Classical

/-! Integrating out one coordinate leaves a Gaussian tail of the sum of
positive variables. For positive off-diagonal entries, normalize this sum
so its Gaussian tilt no longer depends on the parameter. Half-Gaussian
convolution preserves likelihood-ratio order by its two-by-two minors. -/

private theorem cross {α : Type*} [MeasurableSpace α] {μ : Measure α} {A B C D : α → ℝ}
    (ha : Integrable A μ) (hb : Integrable B μ) (hc : Integrable C μ) (hd : Integrable D μ)
    (h : ∀ᵐ x ∂μ, ∀ᵐ y ∂μ, C x*B y+C y*B x ≤ A x*D y+A y*D x) :
    (∫ x, C x ∂μ)*(∫ x, B x ∂μ) ≤ (∫ x, A x ∂μ)*(∫ x, D x ∂μ) := by
  have hh : (∫ x, C x*(∫ y, B y ∂μ)+(∫ y, C y ∂μ)*B x ∂μ) ≤
      ∫ x, A x*(∫ y, D y ∂μ)+(∫ y, A y ∂μ)*D x ∂μ := by
    refine integral_mono_ae ((hc.mul_const _).add (hb.const_mul _))
      ((ha.mul_const _).add (hd.const_mul _)) ?_
    filter_upwards [h] with x hx
    have he := integral_mono_ae ((hb.const_mul (C x)).fun_add (hc.mul_const (B x)))
      ((hd.const_mul (A x)).fun_add (ha.mul_const (D x))) hx
    rwa [integral_add (hb.const_mul _) (hc.mul_const _), integral_add (hd.const_mul _) (ha.mul_const _),
      integral_const_mul, integral_mul_const, integral_const_mul, integral_mul_const] at he
  rw [integral_add (hc.mul_const _) (hb.const_mul _), integral_add (ha.mul_const _) (hd.const_mul _),
    integral_mul_const, integral_const_mul, integral_mul_const, integral_const_mul] at hh
  linarith only [hh]

private def bell (p x : ℝ) := exp (-(p/2)*x^2)
private def tail (t : ℝ) := ∫ x in Ioi t, bell 1 x

variable {p q s t x y : ℝ}

private theorem bell_int (hp : 0 < p) : Integrable (bell p) :=
  integrable_exp_neg_mul_sq (half_pos hp)

private theorem bell_cont (p : ℝ) : Continuous (bell p) := by unfold bell; fun_prop

private theorem tail_pos (t : ℝ) : 0 < tail t := by
  refine (setIntegral_pos_iff_support_of_nonneg_ae (f := bell 1)
    (Filter.Eventually.of_forall fun _ => (exp_pos _).le)
    (bell_int zero_lt_one).integrableOn).mpr ?_
  rw [show Function.support (bell 1) = univ from Set.eq_univ_of_forall fun _ => (exp_pos _).ne',
    univ_inter]
  exact isOpen_Ioi.measure_pos volume ⟨t+1,by simp⟩

private theorem tail_anti : StrictAnti tail := by
  intro s t hst
  have h : 0 < ∫ x in Ioc s t, bell 1 x := by
    rw [← intervalIntegral.integral_of_le hst.le]
    exact intervalIntegral.integral_pos hst (bell_cont 1).continuousOn (fun _ _ => (exp_pos _).le)
      ⟨s,left_mem_Icc.mpr hst.le,exp_pos _⟩
  unfold tail
  rw [← Ioc_union_Ioi_eq_Ioi hst.le,setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
    (bell_int zero_lt_one).integrableOn (bell_int zero_lt_one).integrableOn]
  exact lt_add_of_pos_left _ h

private theorem tail_le (t : ℝ) : tail t ≤ ∫ x, bell 1 x :=
  setIntegral_le_integral (bell_int zero_lt_one) (Filter.Eventually.of_forall fun _ => (exp_pos _).le)

private def Ordered (f g : ℝ → ℝ) := ∀ x y, x ≤ y → f y * g x ≤ f x * g y

private structure Test (f : ℝ → ℝ) : Prop where
  meas : Measurable f
  pos : ∀ x, 0 < f x
  bound : ∃ M, ∀ x, f x ≤ M

private def step (p : ℝ) (f : ℝ → ℝ) (s : ℝ) := ∫ x in Ioi (0:ℝ), bell p x * f (s+x)

variable {f g : ℝ → ℝ}

private theorem Test.int (hf : Test f) (hp : 0 < p) (s : ℝ) :
    Integrable (fun x => bell p x * f (s+x)) := by
  obtain ⟨M,hM⟩ := hf.bound
  refine ((bell_int hp).mul_const M).mono' (((bell_cont p).measurable.mul
    (hf.meas.comp (measurable_const.add measurable_id))).aestronglyMeasurable) ?_
  filter_upwards with x
  rw [Real.norm_eq_abs,abs_of_pos (mul_pos (show 0 < bell p x from exp_pos _) (hf.pos _))]
  exact mul_le_mul_of_nonneg_left (hM _) (exp_pos _).le

private theorem Test.step (hf : Test f) (hp : 0 < p) : Test (step p f) := by
  constructor
  · have hm : StronglyMeasurable (Function.uncurry fun s x => bell p x * f (s+x)) :=
      (((bell_cont p).measurable.comp measurable_snd).mul
        (hf.meas.comp (measurable_fst.add measurable_snd))).stronglyMeasurable
    exact (hm.integral_prod_right (ν := volume.restrict (Ioi 0))).measurable
  · intro s
    refine (setIntegral_pos_iff_support_of_nonneg_ae (f := fun x => bell p x * f (s+x))
      (Filter.Eventually.of_forall fun _ => (mul_pos (exp_pos _) (hf.pos _)).le)
      (hf.int hp s).integrableOn).mpr ?_
    rw [show Function.support (fun x => bell p x * f (s+x)) = univ from
      Set.eq_univ_of_forall fun _ => (mul_pos (exp_pos _) (hf.pos _)).ne',univ_inter]
    exact isOpen_Ioi.measure_pos volume ⟨1,zero_lt_one⟩
  · obtain ⟨M,hM⟩ := hf.bound
    refine ⟨∫ x in Ioi 0, bell p x * M, fun s => ?_⟩
    exact integral_mono (hf.int hp s).integrableOn ((bell_int hp).mul_const _).integrableOn
      (fun _ => mul_le_mul_of_nonneg_left (hM _) (exp_pos _).le)

private def slide (p s x : ℝ) := if s < x then bell p (x-s) else 0

private theorem slide_order (hp : 0 < p) (hst : s ≤ t) : Ordered (slide p s) (slide p t) := by
  intro x y hxy
  by_cases h : t < x
  · simp only [slide, ite_eq_left (hst.trans_lt h), ite_eq_left h, ite_eq_left (h.trans_le hxy),
      ite_eq_left (hst.trans_lt (h.trans_le hxy)), bell, ← exp_add, exp_le_exp]
    linarith only [mul_nonneg hp.le (mul_nonneg (sub_nonneg.mpr hst) (sub_nonneg.mpr hxy))]
  rw [show slide p t x = 0 from ite_eq_right h,mul_zero]
  unfold slide bell
  split_ifs <;> positivity

private theorem slide_step (p s : ℝ) (f : ℝ → ℝ) :
    (∫ x, slide p s x * f x) = step p f s := by
  rw [← integral_add_left_eq_self (fun x => slide p s x * f x) s,
    step, ← integral_indicator measurableSet_Ioi]
  apply integral_congr_ae
  filter_upwards with x
  simp [slide,Set.indicator,ite_mul]

private theorem Test.slide_int (hf : Test f) (hp : 0 < p) (s : ℝ) :
    Integrable (fun x => slide p s x * f x) := by
  by_contra h
  have he := integral_undef h
  rw [slide_step] at he
  exact (hf.step hp).pos s |>.ne' <| he

private theorem order_cross {u v : ℝ → ℝ} {μ : Measure ℝ}
    (hu : Integrable (fun x => u x * f x) μ) (hu' : Integrable (fun x => u x * g x) μ)
    (hv : Integrable (fun x => v x * f x) μ) (hv' : Integrable (fun x => v x * g x) μ)
    (hw : Ordered u v) (h : Ordered f g) :
    (∫ x, v x * f x ∂μ) * (∫ x, u x * g x ∂μ) ≤
      (∫ x, u x * f x ∂μ) * (∫ x, v x * g x ∂μ) := by
  apply cross hu hu' hv hv'
  filter_upwards with x
  filter_upwards with y
  rcases le_total x y with hh|hh
  · linarith only [mul_nonneg (sub_nonneg.mpr (hw x y hh)) (sub_nonneg.mpr (h x y hh))]
  · linarith only [mul_nonneg (sub_nonneg.mpr (hw y x hh)) (sub_nonneg.mpr (h y x hh))]

private theorem step_order (hf : Test f) (hg : Test g) (hp : 0 < p) (h : Ordered f g) :
    Ordered (step p f) (step p g) := by
  intro s t hst
  simp only [← slide_step]
  exact order_cross (hf.slide_int hp s) (hg.slide_int hp s) (hf.slide_int hp t)
    (hg.slide_int hp t) (slide_order hp hst) h

private theorem precision_order (hpq : q ≤ p) : Ordered (slide p 0) (slide q 0) := by
  intro x y hxy
  by_cases hx : 0 < x
  · simp only [slide,ite_eq_left hx,ite_eq_left (hx.trans_le hxy),sub_zero,bell,
      ← exp_add,exp_le_exp]
    linarith only [mul_nonneg (sub_nonneg.mpr hpq) (sub_nonneg.mpr (pow_le_pow_left₀ hx.le hxy 2))]
  simp [slide,hx]

private theorem step_comm (hp : 0 < p) (hq : 0 < q) (hf : Test f) :
    step p (step q f) = step q (step p f) := by
  funext s
  let F := fun x y => bell p x * (bell q y * f (s+x+y))
  have hi : Integrable (Function.uncurry F) (volume.prod volume) := by
    obtain ⟨M,hM⟩ := hf.bound
    have hm : Measurable (Function.uncurry F) :=
      ((bell_cont p).measurable.comp measurable_fst).mul
        (((bell_cont q).measurable.comp measurable_snd).mul
          (hf.meas.comp ((measurable_const.add measurable_fst).add measurable_snd)))
    refine (((bell_int hp).mul_prod (bell_int hq)).mul_const M).mono' hm.aestronglyMeasurable ?_
    filter_upwards with z
    change ‖bell p z.1 * (bell q z.2 * f (s+z.1+z.2))‖ ≤ bell p z.1 * bell q z.2 * M
    rw [← mul_assoc,Real.norm_eq_abs,abs_of_pos (mul_pos (show 0 < bell p z.1 * bell q z.2 from
      mul_pos (exp_pos _) (exp_pos _)) (hf.pos _))]
    exact mul_le_mul_of_nonneg_left (hM _) (mul_pos (exp_pos _) (exp_pos _)).le
  have hi' : Integrable (Function.uncurry F)
      ((volume.restrict (Ioi 0)).prod (volume.restrict (Ioi 0))) := by
    rw [Measure.prod_restrict]
    exact hi.integrableOn
  unfold step
  simp only [← integral_const_mul]
  refine (integral_integral_swap (f := F) hi').trans ?_
  exact integral_congr_ae (Filter.Eventually.of_forall fun y =>
    integral_congr_ae (Filter.Eventually.of_forall fun x => by
      dsimp only [F]; rw [add_right_comm,mul_left_comm]))

private def iterate (p : ℝ) (f : ℝ → ℝ) : ℕ → ℝ → ℝ
  | 0 => f
  | n+1 => step p (iterate p f n)

private theorem Test.iterate (hf : Test f) (hp : 0 < p) (n : ℕ) :
    Test (RegularMono.iterate p f n) := by
  induction n with
  | zero => exact hf
  | succ n ih => exact ih.step hp

private theorem iterate_step (hp : 0 < p) (hq : 0 < q) (hf : Test f) (n : ℕ) :
    iterate p (step q f) n = step q (iterate p f n) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [iterate,ih,iterate,step_comm hp hq (hf.iterate hp n)]

private theorem iterate_order (hp : 0 < p) (hf : Test f) (hg : Test g) (h : Ordered f g) (n : ℕ) :
    Ordered (iterate p f n) (iterate p g n) := by
  induction n with
  | zero => exact h
  | succ n ih => exact step_order (hf.iterate hp n) (hg.iterate hp n) hp ih

private theorem iterate_mono (hq : 0 < q) (hpq : q ≤ p) (n : ℕ)
    (hf : Test f) (hg : Test g) (h : Ordered f g) :
    iterate q f n 0 / iterate q g n 0 ≤ iterate p f n 0 / iterate p g n 0 := by
  have hp := hq.trans_le hpq
  induction n generalizing f g with
  | zero => exact le_rfl
  | succ n ih =>
    have H := ih (hf.step hp) (hg.step hp) (step_order hf hg hp h)
    rw [iterate_step hq hp hf,iterate_step hq hp hg,iterate_step hp hp hf,iterate_step hp hp hg] at H
    apply le_trans _ H
    rw [div_le_div_iff₀ ((hg.iterate hq (n+1)).pos _) (((hg.iterate hq n).step hp).pos _)]
    have F := hf.iterate hq n
    have G := hg.iterate hq n
    simpa only [slide_step,iterate] using order_cross (F.slide_int hp 0) (G.slide_int hp 0)
      (F.slide_int hq 0) (G.slide_int hq 0) (precision_order hpq) (iterate_order hq hf hg h n)

variable {n : ℕ}
private abbrev Vec (n : ℕ) := Fin n → ℝ
private def total (x : Vec n) := ∑ i, x i
private def quad (x : Vec n) := ∑ i, x i ^ 2
private def product (p : ℝ) (x : Vec n) := exp (-(p/2)*quad x)

private theorem product_int (hp : 0 < p) : Integrable (product p : Vec n → ℝ) := by
  have hi : Integrable (fun x : Vec n => ∏ i, bell p (x i)) :=
    Integrable.fintype_prod (μ := fun _ => volume)
      (f := fun _ : Fin n => bell p) (fun _ => bell_int hp)
  simp only [bell,← exp_sum,← Finset.mul_sum] at hi
  exact hi

private theorem product_test_int (hp : 0 < p) (hf : Test f) (s : ℝ) :
    Integrable (fun x : Vec n => product p x * f (s + total x)) := by
  obtain ⟨M,hM⟩ := hf.bound
  have hc : Continuous (product p : Vec n → ℝ) := by unfold product quad; fun_prop
  refine ((product_int hp).mul_const M).mono' (hc.measurable.mul
    (hf.meas.comp (show Measurable (fun x : Vec n => s+total x) by unfold total; fun_prop))).aestronglyMeasurable ?_
  filter_upwards with x
  rw [Real.norm_eq_abs,abs_of_pos (mul_pos (show 0 < product p x from exp_pos _) (hf.pos _))]
  exact mul_le_mul_of_nonneg_left (hM _) (exp_pos _).le

private theorem product_iterate (hp : 0 < p) (hf : Test f) (n : ℕ) (s : ℝ) :
    (∫ x in positiveCone n, product p x * f (s+total x)) = iterate p f n s := by
  induction n generalizing s with
  | zero =>
    have hz : (0 : Vec 0) ∈ positiveCone 0 := fun i => Fin.elim0 i
    rw [Measure.volume_pi_eq_dirac (0 : Vec 0),setIntegral_dirac,ite_eq_left hz]
    simp [iterate,product,quad,total]
  | succ n ih =>
    let e := (MeasurableEquiv.piFinSuccAbove (n := n) (fun _ => ℝ) 0).symm
    have hm := (volume_preserving_piFinSuccAbove (n := n) (fun _ => ℝ) 0).symm
    have hj (z : ℝ × Vec n) : e z = Fin.cons z.1 z.2 := by
      unfold e
      rw [MeasurableEquiv.piFinSuccAbove_symm_apply]
      exact Fin.insertNth_zero' z.1 z.2
    have he : e ⁻¹' positiveCone (n+1) = Ioi 0 ×ˢ positiveCone n := by
      ext z
      simp only [mem_preimage,hj,positiveCone,mem_ofPred_eq,Fin.forall_fin_succ,
        Fin.cons_zero,Fin.cons_succ,mem_prod,mem_Ioi]
    let F := fun x : Vec (n+1) => product p x * f (s+total x)
    have hi := (hm.integrableOn_comp_preimage e.measurableEmbedding).mpr
      ((product_test_int hp hf s).integrableOn (s := positiveCone (n+1)))
    rw [he] at hi
    change (∫ x in positiveCone (n+1), F x) = _
    rw [← hm.setIntegral_preimage_emb e.measurableEmbedding F,he]
    change (∫ x in Ioi 0 ×ˢ positiveCone n, (F ∘ e) x ∂volume.prod volume) = _
    rw [setIntegral_prod (F ∘ e) hi,iterate,step]
    unfold F
    apply integral_congr_ae
    filter_upwards with x
    rw [← ih,← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with y
    simp only [Function.comp_apply,hj,product,total,quad,Fin.sum_univ_succ,Fin.cons_zero,
      Fin.cons_succ,bell,mul_add,exp_add,mul_assoc,add_assoc]

private def wt (p q : ℝ) (x : Vec n) := product p x * bell q (total x)
private def avg (n : ℕ) (p q u : ℝ) :=
  (∫ x in positiveCone n, wt p q x * tail (u*total x)) /
    (∫ x in positiveCone n, wt p q x)

private theorem wt_pos (p q : ℝ) (x : Vec n) : 0 < wt p q x := mul_pos (exp_pos _) (exp_pos _)

private theorem cone_pos {F : Vec n → ℝ} (hi : IntegrableOn F (positiveCone n))
    (h : ∀ x ∈ positiveCone n, 0 < F x) : 0 < ∫ x in positiveCone n, F x := by
  refine (setIntegral_pos_iff_support_of_nonneg_ae (f := F) ?_ hi).mpr ?_
  · filter_upwards [ae_restrict_mem open_positiveCone.measurableSet] with x hx
    exact (h x hx).le
  · apply (open_positiveCone.measure_pos volume ⟨fun _ => 1,fun _ => zero_lt_one⟩).trans_le
    exact measure_mono fun x hx => ⟨(h x hx).ne',hx⟩

private theorem wt_tail_int (hi : IntegrableOn (wt p q) (positiveCone n)) (u : ℝ) :
    IntegrableOn (fun x => wt p q x * tail (u*total x)) (positiveCone n) := by
  have ht : Measurable (fun x : Vec n => tail (u*total x)) :=
    tail_anti.antitone.measurable.comp (by unfold total; fun_prop)
  refine (hi.mul_const (∫ x, bell 1 x)).mono' (hi.aestronglyMeasurable.mul
    ht.aestronglyMeasurable) ?_
  filter_upwards with x
  rw [Real.norm_eq_abs,abs_of_pos (mul_pos (wt_pos p q x) (tail_pos _))]
  exact mul_le_mul_of_nonneg_left (tail_le _) (wt_pos p q x).le

private theorem avg_anti (hn : 0 < n) (hi : IntegrableOn (wt p q) (positiveCone n)) :
    StrictAnti (avg n p q) := by
  intro u v huv
  unfold avg
  apply (div_lt_div_iff_of_pos_right (cone_pos hi (fun x _ => wt_pos p q x))).mpr
  rw [← sub_pos,← integral_sub (wt_tail_int hi u) (wt_tail_int hi v)]
  apply cone_pos ((wt_tail_int hi u).sub (wt_tail_int hi v))
  intro x hx
  have ht : 0 < total x :=
    Finset.sum_pos (fun j _ => hx j) ⟨⟨0,hn⟩,Finset.mem_univ _⟩
  exact sub_pos.mpr (mul_lt_mul_of_pos_left (tail_anti (mul_lt_mul_of_pos_right huv ht)) (wt_pos p q x))

private theorem avg_zero (hi : IntegrableOn (wt p q) (positiveCone n)) :
    avg n p q 0 = tail 0 := by
  have h := cone_pos hi (fun x _ => wt_pos p q x)
  simp only [avg,zero_mul,integral_mul_const,mul_div_cancel_left₀ _ h.ne']

/-- For a nonpositive cutoff coefficient, decreasing the quadratic tilt
increases the average of the increasing conditional probability. -/
private theorem neg_tilt {u : ℝ} (hu : u ≤ 0) (hst : s ≤ t)
    (hi : IntegrableOn (wt 1 s) (positiveCone n))
    (hj : IntegrableOn (wt 1 t) (positiveCone n)) : avg n 1 t u ≤ avg n 1 s u := by
  rw [avg,avg,div_le_div_iff₀ (cone_pos hj (fun x _ => wt_pos _ _ x))
    (cone_pos hi (fun x _ => wt_pos _ _ x))]
  apply cross (wt_tail_int hi u) hi (wt_tail_int hj u) hj
  have he (x y : Vec n) (hx : x ∈ positiveCone n) (hxy : total x ≤ total y) :
      wt 1 t y * wt 1 s x ≤ wt 1 t x * wt 1 s y := by
    have h₀ : 0 ≤ total x := Finset.sum_nonneg (fun j _ => (hx j).le)
    simp only [wt,product,bell,← exp_add,exp_le_exp]
    linarith only [mul_nonneg (sub_nonneg.mpr hst)
      (sub_nonneg.mpr (pow_le_pow_left₀ h₀ hxy 2))]
  have ht (x y : Vec n) (hxy : total x ≤ total y) :
      tail (u*total x) ≤ tail (u*total y) :=
    tail_anti.antitone (mul_le_mul_of_nonpos_left hxy hu)
  filter_upwards [ae_restrict_mem open_positiveCone.measurableSet] with x hx
  filter_upwards [ae_restrict_mem open_positiveCone.measurableSet] with y hy
  rcases le_total (total x) (total y) with h|h
  · linarith only [mul_nonneg (sub_nonneg.mpr (he x y hx h)) (sub_nonneg.mpr (ht x y h))]
  · linarith only [mul_nonneg (sub_nonneg.mpr (he y x hy h)) (sub_nonneg.mpr (ht y x h))]

/-- For a nonnegative coefficient use the common sum tilt and vary only
the precision of the independent half-Gaussians. -/
private theorem pos_tilt {u : ℝ} (hu : 0 ≤ u) (hq : 0 < q) (hpq : q ≤ p) (n : ℕ) :
    avg n q 1 u ≤ avg n p 1 u := by
  let F := fun x => bell 1 x * tail (u*x)
  have hg : Test (bell 1) := ⟨(bell_cont _).measurable,fun _ => exp_pos _,1,fun x =>
    exp_le_one_iff.mpr (by nlinarith [sq_nonneg x])⟩
  have hf : Test F := by
    refine ⟨hg.meas.mul (tail_anti.antitone.measurable.comp (measurable_const.mul measurable_id)),
      fun _ => mul_pos (exp_pos _) (tail_pos _),∫ x, bell 1 x,fun x => ?_⟩
    exact (mul_le_of_le_one_left (tail_pos _).le
      (show bell 1 x ≤ 1 from exp_le_one_iff.mpr (by nlinarith [sq_nonneg x]))).trans (tail_le _)
  have hfg : Ordered F (bell 1) := by
    intro x y hxy
    unfold F
    rw [mul_right_comm, mul_right_comm (bell 1 x) (tail _), mul_comm (bell 1 y)]
    exact mul_le_mul_of_nonneg_left (tail_anti.antitone (mul_le_mul_of_nonneg_left hxy hu))
      (mul_pos (exp_pos _) (exp_pos _)).le
  have h := iterate_mono hq hpq n hf hg hfg
  rw [← product_iterate hq hf,← product_iterate hq hg,
    ← product_iterate (hq.trans_le hpq) hf,← product_iterate (hq.trans_le hpq) hg] at h
  simpa only [avg,wt,F,zero_add,mul_assoc] using h

private theorem cone_scale {r : ℝ} (hr : 0 < r) (F : Vec n → ℝ) :
    (∫ x in positiveCone n, F (r • x)) = (r^n)⁻¹ * ∫ x in positiveCone n, F x := by
  have h (x : Vec n) : r • x ∈ positiveCone n ↔ x ∈ positiveCone n := by
    simp only [positiveCone,mem_ofPred_eq,Pi.smul_apply,smul_eq_mul,mul_pos_iff_of_pos_left hr]
  rw [← integral_indicator open_positiveCone.measurableSet,
    ← integral_indicator open_positiveCone.measurableSet]
  have he : (positiveCone n).indicator (fun x => F (r • x)) =
      fun x => (positiveCone n).indicator F (r • x) := by
    funext x; simp only [Set.indicator,h]
  rw [he,Measure.integral_comp_smul_of_nonneg volume _ _ (hR := hr.le),
    Module.finrank_pi,Fintype.card_fin,smul_eq_mul]

private theorem tail_shift (u : ℝ) : (∫ x in Ioi (0 : ℝ), bell 1 (x+u)) = tail u := by
  rw [tail,← integral_indicator measurableSet_Ioi,← integral_indicator measurableSet_Ioi,
    ← integral_add_right_eq_self ((Ioi u).indicator (bell 1)) u]
  apply integral_congr_ae
  filter_upwards with z
  simp [Set.indicator]

private def coeff (n : ℕ) (K : ℝ) := (K-1)/((n:ℝ)-1)

variable {K u r : ℝ}

private theorem split (hi : Integrable (density (regularForm (n+1) K))) (i : Fin (n+1))
    (hp : p*r^2 = 1-coeff (n+1) K) (hq : q*r^2 = coeff (n+1) K * (1-coeff (n+1) K))
    (hu : u*r = coeff (n+1) K) (s : Set ℝ) :
    let F := density (regularForm (n+1) K)
    (∫ z in freedCone i ∩ {w | w i ∈ s}, F z) =
      ∫ x in positiveCone n, wt p q (r • x) *
        ∫ y in s, bell 1 (y + u*total (r • x)) := by
  intro F
  let e := (MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) i).symm
  have hm := (volume_preserving_piFinSuccAbove (fun _ => ℝ) i).symm
  have ei (z : ℝ × Vec n) : e z i = z.1 := by
    simp [e,MeasurableEquiv.piFinSuccAbove_symm_apply]
  have ej (z : ℝ × Vec n) (j : Fin n) : e z (i.succAbove j) = z.2 j := by
    simp [e,MeasurableEquiv.piFinSuccAbove_symm_apply]
  have hs : e ⁻¹' (freedCone i ∩ {w | w i ∈ s}) = s ×ˢ positiveCone n := by
    ext z
    simp only [mem_preimage,mem_inter_iff,mem_ofPred_eq,mem_prod,ei]
    constructor
    · exact fun h => ⟨h.2, fun j => (ej z j) ▸ h.1 _ (i.succAbove_ne j)⟩
    · refine fun h => ⟨fun j hj => ?_, h.1⟩
      obtain ⟨k,rfl⟩ := Fin.exists_succAbove_eq hj
      rw [ej]
      exact h.2 k
  have hd (x : Vec n) (y : ℝ) : F (e (y,x)) =
      wt p q (r • x) * bell 1 (y+u*total (r • x)) := by
    have h₁ : (∑ j, e (y,x) j) = y + total x := by
      rw [Fin.sum_univ_succAbove _ i,ei]
      simp only [ej,total]
    have h₂ : (∑ j, e (y,x) j ^ 2) = y^2 + quad x := by
      rw [Fin.sum_univ_succAbove _ i,ei]
      simp only [ej,quad]
    have ht : total (r • x) = r * total x := by
      simp only [total,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
    have hn : quad (r • x) = r^2 * quad x := by
      simp only [quad,Pi.smul_apply,smul_eq_mul,mul_pow,Finset.mul_sum]
    change exp (-((1-coeff (n+1) K) * (∑ j, e (y,x) j ^ 2) +
      coeff (n+1) K * (∑ j, e (y,x) j)^2) / 2) = _
    rw [h₁,h₂,wt,product,bell,bell,ht,hn,← exp_add,← exp_add,← mul_assoc u,hu]
    congr 1
    linarith only [congrArg (fun a => a * quad x) hp,congrArg (fun a => a * total x ^2) hq]
  have hj := (hm.integrableOn_comp_preimage e.measurableEmbedding).mpr
    (hi.integrableOn (s := freedCone i ∩ {w | w i ∈ s}))
  rw [hs,IntegrableOn,Measure.volume_eq_prod,← Measure.prod_restrict] at hj
  rw [← hm.setIntegral_preimage_emb e.measurableEmbedding F,hs,Measure.volume_eq_prod,
    ← Measure.prod_restrict]
  change (∫ z, (F ∘ e) z ∂(volume.restrict s).prod (volume.restrict (positiveCone n))) = _
  rw [integral_prod_symm (F ∘ e) hj]
  simp only [Function.comp_apply,hd,integral_const_mul]

private def Z := ∫ x, bell 1 x
private theorem Z_pos : 0 < Z := (tail_pos 0).trans_le (tail_le 0)

private theorem price_formula (hn : 0 < n) (hk : 0 < K) (hkn : K < (n+1:ℕ))
    (hr : 0 < r) (hp : p*r^2 = 1-coeff (n+1) K)
    (hq : q*r^2 = coeff (n+1) K * (1-coeff (n+1) K))
    (hu : u*r = coeff (n+1) K) :
    IntegrableOn (wt p q) (positiveCone n) ∧ 0 < avg n p q u ∧
    regularPrice (n+1) K = ((n+1:ℕ):ℝ)*Z / avg n p q u := by
  let F := density (regularForm (n+1) K)
  have hi := regular_integrable (show 1 < n+1 by omega) hk hkn
  let A := ∫ x in positiveCone n, wt p q x
  let B := ∫ x in positiveCone n, wt p q x * tail (u*total x)
  let m := (r^n)⁻¹
  have hm : 0 < m := by unfold m; positivity
  have hfree (i : Fin (n+1)) : (∫ z in freedCone i, F z) = m*A*Z := by
    have h := split hi i hp hq hu Set.univ
    simp only [mem_univ,Set.ofPred_true,inter_univ,Measure.restrict_univ,integral_add_right_eq_self,
      integral_mul_const,cone_scale hr] at h
    exact h
  have hA : 0 < A := by
    have h : 0 < ∫ z in freedCone (0 : Fin (n+1)), F z := by
      refine (setIntegral_pos_iff_support_of_nonneg_ae (f := F)
        (Filter.Eventually.of_forall (fun _ => (exp_pos _).le)) hi.integrableOn).mpr ?_
      rw [show Function.support F = univ from Set.eq_univ_of_forall fun _ => (exp_pos _).ne',
        univ_inter]
      exact (open_freedCone _).measure_pos volume ⟨fun _ => 1,fun _ _ => zero_lt_one⟩
    rw [hfree] at h
    exact pos_of_mul_pos_right (pos_of_mul_pos_left h Z_pos.le) hm.le
  have hpos : (∫ z in positiveCone (n+1), F z) = m*B := by
    have h := split hi (0 : Fin (n+1)) hp hq hu (Ioi 0)
    have he : freedCone (0 : Fin (n+1)) ∩ {w | w 0 ∈ Ioi 0} = positiveCone (n+1) := by
      ext w
      exact ⟨fun h j => by
        by_cases hj : j = 0
        · simpa only [hj] using (show 0 < w 0 from h.2)
        exact h.1 j hj, fun h => ⟨fun j _ => h j,h 0⟩⟩
    rw [he] at h
    simp only [tail_shift] at h
    exact h.trans (cone_scale hr (fun x => wt p q x * tail (u*total x)))
  have hB : 0 < B := pos_of_mul_pos_right ((density_mass_pos hi).trans_eq hpos) hm.le
  refine ⟨?_,div_pos hB hA,?_⟩
  · by_contra h
    exact hA.ne' (integral_undef h)
  rw [regularPrice,← freed_price hi]
  change (∑ i, ∫ z in freedCone i, F z) / (∫ z in positiveCone (n+1), F z) =
    ((n+1:ℕ):ℝ)*Z / (B/A)
  simp only [hfree,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,hpos]
  field_simp

private def cutoff (x : ℝ) := x / √(1-x)

private theorem cutoff_mono (hxy : x < y) (hy : y ≤ 0) : cutoff x < cutoff y := by
  have h₁ : 0 < 1-x := by linarith
  have h₂ : 0 < 1-y := by linarith
  have hx := hxy.trans_le hy
  have hs : cutoff y ^ 2 < cutoff x ^ 2 := by
    rw [cutoff,cutoff,div_pow,div_pow,sq_sqrt h₁.le,sq_sqrt h₂.le,div_lt_div_iff₀ h₂ h₁]
    have hm : 0 < x*y-x-y := by linarith [mul_nonneg_of_nonpos_of_nonpos hx.le hy]
    linarith only [mul_pos (sub_pos.mpr hxy) hm]
  have hu : cutoff x < 0 := div_neg_of_neg_of_pos hx (sqrt_pos.mpr h₁)
  nlinarith only [hs,hu]

private theorem standard (hn : 0 < n) (hk : 0 < K) (hkn : K < (n+1:ℕ))
    (hx : coeff (n+1) K = x) (hx' : x < 1) :
    IntegrableOn (wt 1 x) (positiveCone n) ∧ 0 < avg n 1 x (cutoff x) ∧
    regularPrice (n+1) K = ((n+1:ℕ):ℝ)*Z / avg n 1 x (cutoff x) := by
  have h₁ := sub_pos.mpr hx'
  exact price_formula hn hk hkn (sqrt_pos.mpr h₁)
    (by rw [hx,sq_sqrt h₁.le,one_mul]) (by rw [hx,sq_sqrt h₁.le])
    (by rw [hx,cutoff,div_mul_cancel₀ _ (sqrt_pos.mpr h₁).ne'])

private theorem rescaled (hn : 0 < n) (hk : 0 < K) (hkn : K < (n+1:ℕ))
    (hx : coeff (n+1) K = x) (hx₀ : 0 < x) (hx' : x < 1) :
    IntegrableOn (wt (1/x) 1) (positiveCone n) ∧ 0 < avg n (1/x) 1 (√(x/(1-x))) ∧
    regularPrice (n+1) K = ((n+1:ℕ):ℝ)*Z / avg n (1/x) 1 (√(x/(1-x))) := by
  have h₁ := sub_pos.mpr hx'
  have h₂ := mul_pos hx₀ h₁
  refine price_formula hn hk hkn (sqrt_pos.mpr h₂) ?_ ?_ ?_
  · rw [hx,sq_sqrt h₂.le]
    field_simp
  · rw [hx,sq_sqrt h₂.le,one_mul]
  · rw [hx,← sqrt_mul (div_pos hx₀ h₁).le,show x/(1-x)*(x*(1-x)) = x^2 by field_simp,
      sqrt_sq hx₀.le]

private theorem strict (hn : 0 < n) {L : ℝ} (hk : K ∈ Ioo (0:ℝ) (n+1:ℕ))
    (hl : L ∈ Ioo (0:ℝ) (n+1:ℕ)) (hkl : K < L) :
    regularPrice (n+1) K < regularPrice (n+1) L := by
  let x := coeff (n+1) K
  let y := coeff (n+1) L
  have hd : 0 < ((n+1:ℕ):ℝ)-1 := by simp; exact_mod_cast hn
  have hxy : x < y := (div_lt_div_iff_of_pos_right hd).mpr (sub_lt_sub_right hkl _)
  have hy : y < 1 := (div_lt_one hd).mpr (sub_lt_sub_right hl.2 _)
  have hx := hxy.trans hy
  have hz : 0 < ((n+1:ℕ):ℝ)*Z := mul_pos (by positivity) Z_pos
  by_cases h₁ : 0 < x
  · have h₂ := h₁.trans hxy
    obtain ⟨hXi,hXp,hX⟩ := rescaled hn hk.1 hk.2 (show coeff (n+1) K = x from rfl) h₁ hx
    obtain ⟨_,hYp,hY⟩ := rescaled hn hl.1 hl.2 (show coeff (n+1) L = y from rfl) h₂ hy
    have hcut : √(x/(1-x)) < √(y/(1-y)) := by
      apply sqrt_lt_sqrt (div_pos h₁ (sub_pos.mpr hx)).le
      rw [div_lt_div_iff₀ (sub_pos.mpr hx) (sub_pos.mpr hy)]
      linarith only [hxy]
    have he := pos_tilt (sqrt_nonneg (y/(1-y))) (one_div_pos.mpr h₂)
      (one_div_le_one_div_of_le h₁ hxy.le) n
    rw [hX,hY]
    exact div_lt_div_of_pos_left hz hYp (he.trans_lt (avg_anti hn hXi hcut))
  obtain ⟨hXi,hXp,hX⟩ := standard hn hk.1 hk.2 (show coeff (n+1) K = x from rfl) hx
  obtain ⟨hYi,hYp,hY⟩ := standard hn hl.1 hl.2 (show coeff (n+1) L = y from rfl) hy
  rw [hX,hY]
  apply div_lt_div_of_pos_left hz hYp
  rcases le_or_gt y 0 with h₂|h₂
  · have hv : cutoff y ≤ 0 := div_nonpos_of_nonpos_of_nonneg h₂ (sqrt_nonneg _)
    exact (neg_tilt hv hxy.le hXi hYi).trans_lt (avg_anti hn hXi (cutoff_mono hxy h₂))
  have hxu : cutoff x ≤ 0 := div_nonpos_of_nonpos_of_nonneg (le_of_not_gt h₁) (sqrt_nonneg _)
  have hyu : 0 < cutoff y := div_pos h₂ (sqrt_pos.mpr (sub_pos.mpr hy))
  exact (avg_anti hn hYi hyu).trans_le ((avg_zero hYi).le.trans
    ((avg_zero hXi).ge.trans ((avg_anti hn hXi).antitone hxu)))

end RegularMono

/-- Strict monotonicity of the actual regular price on the full positive
definite parameter interval, including comparisons across the orthogonal
case `K = 1`. -/
theorem regularPrice_strictMonoOn {n : ℕ} (hn : 3 ≤ n) :
    StrictMonoOn (regularPrice n) (Set.Ioo 0 n) := by
  cases n with
  | zero => omega
  | succ n => exact fun _ hk _ hl hkl => RegularMono.strict (by omega) hk hl hkl

end SphericalCovering
