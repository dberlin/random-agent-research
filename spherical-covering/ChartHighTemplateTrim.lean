module

public import ChartHighTemplateQuotients

@[expose] public section
namespace SphericalCovering.ChartHighTemplate.Trim
open ChartHighQuotient ChartGaussian.TestData ChartQuotient ChartGaussian.Moments.Mass.Taylor
open Polynomial Finset

variable {l : Tape} {P Q : ℝ[X]} {d : ℕ} {m r : ℝ}

lemma sum_support (P : ℝ[X]) {s : Finset ℕ} (h : P.support ⊆ s) :
    weight P = ∑ i ∈ s, |P.coeff i| := by
  apply sum_subset h
  intro i _ hi
  simp [notMem_support_iff.mp hi]

lemma wadd (P Q : ℝ[X]) : weight (P+Q) ≤ weight P + weight Q := by
  rw [sum_support (P+Q) support_add, sum_support P subset_union_left,
    sum_support Q (subset_union_right (s₁ := P.support)),← sum_add_distrib]
  exact sum_le_sum fun i _ => by rw [coeff_add]; exact abs_add_le _ _

lemma wc (x : ℝ) (P : ℝ[X]) : weight (C x*P) ≤ |x| *weight P := by
  have h : (C x*P).support ⊆ P.support := by
    intro i hi
    rw [mem_support_iff,coeff_C_mul] at hi
    exact mem_support_iff.mpr (right_ne_zero_of_mul hi)
  rw [sum_support _ h]
  simp [weight,mul_sum,coeff_C_mul,abs_mul]

lemma wx (P : ℝ[X]) : weight (X*P) = weight P := by simpa using weight_cons 0 P

lemma wstep (h : |m|+|r| ≤ 1) (P : ℝ[X]) : weight ((C m+C r*X)*P) ≤ weight P := by
  rw [add_mul,mul_assoc]
  refine (wadd _ _).trans ((add_le_add (wc _ _) (wc _ _)).trans ?_)
  rw [wx,← add_mul]
  exact mul_le_of_le_one_left (by unfold weight; positivity) h

lemma contract (h : |m|+|r| ≤ 1) (t : Tracks l P) :
    weight (P.comp (C m+C r*X)) ≤ weight P := by
  induction t with
  | nil => rw [zero_comp]
  | @cons a x l P _ _ ih =>
    rw [add_comp,C_comp,mul_comp,X_comp,weight_cons]
    refine (wadd _ _).trans (add_le_add ?_ ((wstep h _).trans ih))
    simpa [weight_zero] using (weight_cons x 0).le

/-- Translate the short initial segment only. The omitted coefficients
are charged at their full global absolute sum on every closed quarter. -/
lemma short (h : |m|+|r| ≤ 1) (t : Tracks l P) (d : ℕ) :
    ∃ Q e, Tracks (l.take d) Q ∧ (mass (l.drop d)).Has e ∧
      weight ((P-Q).comp (C m+C r*X)) ≤ e := by
  induction t generalizing d with
  | nil => exact ⟨0,0,by simp; exact .nil,by simpa [mass] using JetBall.has_zero,
      by simp [weight_zero]⟩
  | @cons a x l P ha ht ih =>
    cases d with
    | zero => exact ⟨0,_,.nil,(Tracks.cons ha ht).mass,by rw [sub_zero]; exact contract h (.cons ha ht)⟩
    | succ d =>
      obtain ⟨Q,e,t,w,b⟩ := ih d
      refine ⟨C x+X*Q,e,.cons ha t,w,?_⟩
      rw [add_sub_add_left_eq_sub,← mul_sub,mul_comp,X_comp]
      exact (wstep h _).trans b

def cut (d : ℕ) (a : Model) : Model :=
  ⟨a.poly.take d,a.err.add ((mass (a.poly.drop d)).times 3)⟩

variable {A B : Ball} {a b : Model} {e f q : ℝ}

lemma fit (h : |m|+|r| ≤ 1) (t : a.Fits A) (d : ℕ) :
    ∃ P e, (cut d a).Fits ⟨P,A.err+e*3⟩ ∧ weight (A.localPoly m r-P.comp (C m+C r*X)) ≤ e := by
  obtain ⟨P,e,s,w,k⟩ := short h t.poly d
  exact ⟨P,e,⟨s,t.err.add (by simpa using w.times 3)⟩,by rwa [sub_comp] at k⟩

lemma wsub (P Q : ℝ[X]) : weight (P-Q) ≤ weight P + weight Q := by
  rw [sub_eq_add_neg]
  refine (wadd _ _).trans ?_
  simp [weight]

lemma positive (P : ℝ[X]) : 0 ≤ weight P := by unfold weight; positivity

lemma lower (h : weight (A.localPoly m r-P.comp (C m+C r*X)) ≤ e) :
    (Ball.mk P (A.err+e*3)).lower m r ≤ A.lower m r := by
  let U := A.localPoly m r
  let V := P.comp (C m+C r*X)
  change weight (U-V) ≤ e at h
  have he : |U.coeff 0-V.coeff 0| ≤ e := by
    rw [← coeff_sub]
    refine le_trans ?_ h
    rw [sum_support (U-V) (subset_insert 0 _)]
    exact single_le_sum (f := fun i => |(U-V).coeff i|) (fun i _ => abs_nonneg _) (mem_insert_self _ _)
  have h₁ := wsub (U-V) (C (U.coeff 0-V.coeff 0))
  have w (x : ℝ) : weight (C x) = |x| := by simpa [weight_zero] using weight_cons x 0
  rw [w] at h₁
  have h₂ := wadd (V-C (V.coeff 0)) (U-V-C (U.coeff 0-V.coeff 0))
  rw [map_sub,show V-C (V.coeff 0)+(U-V-(C (U.coeff 0)-C (V.coeff 0))) = U-C (U.coeff 0) by ring] at h₂
  rw [map_sub] at h₁
  change V.coeff 0-weight (V-C (V.coeff 0))-(A.err+e*3) ≤ U.coeff 0-weight (U-C (U.coeff 0))-A.err
  linarith only [h₁,h₂,h,he,(abs_le.mp he).1]

lemma upper (h : weight (A.localPoly m r-P.comp (C m+C r*X)) ≤ e)
    (g : weight (B.localPoly m r-Q.comp (C m+C r*X)) ≤ f) (q : ℝ) :
    (A.residual B q).upperAbs m r ≤
    ((Ball.mk P (A.err+e*3)).residual (Ball.mk Q (B.err+f*3)) q).upperAbs m r := by
  let U := A.localPoly m r
  let V := B.localPoly m r
  let p := P.comp (C m+C r*X)
  let t := Q.comp (C m+C r*X)
  have h₀ := (positive _).trans h
  have g₀ := (positive _).trans g
  have d := (wsub (U-p) (C q*(V-t))).trans
    (add_le_add h ((wc q _).trans (mul_le_mul_of_nonneg_left g (abs_nonneg q))))
  have r₀ := (wadd (p-C q*t) (U-p-C q*(V-t))).trans (add_le_add le_rfl d)
  rw [show p-C q*t+(U-p-C q*(V-t)) = U-C q*V by ring] at r₀
  simp only [Ball.upperAbs,Ball.localPoly,Ball.residual,sub_comp,mul_comp,C_comp]
  change weight (U-C q*V)+(A.err+|q| *B.err) ≤ weight (p-C q*t)+(A.err+e*3+|q| *(B.err+f*3))
  linarith only [r₀,h₀,mul_nonneg (abs_nonneg q) g₀]

def localOK (p : Pair) (k : ℤ) (l u : ℚ) :=
  let q := centre (p.num.translate k) (p.den.translate k)
  decide (l ≤ q ∧ q ≤ u) && p.localTest k q l u

def chopped (d : ℕ) (p : Pair) : Pair := ⟨cut d p.num,cut d p.den⟩

def verify (d : ℕ) (p : Pair) (l u : ℚ) :=
  let b := chopped d p
  localOK b (-3) l u && localOK b (-1) l u && localOK b 1 l u && localOK b 3 l u

variable {p : Pair} {R : Ratio} {I : Enclosure} {lo hi : ℚ}

lemma leaf (h : p.Fits R) (hl : (lo:ℝ) = I.lo) (hu : (hi:ℝ) = I.hi)
    {x y : ℝ} (k : ℤ) (hk : |(k:ℝ)/4|+|1/4| ≤ 1)
    (hm : (x+y)/2 = (k:ℝ)/4) (hr : (y-x)/2 = 1/4)
    (v : localOK (chopped d p) k lo hi = true) : R.Checks I x y := by
  let q := centre ((cut d p.num).translate k) ((cut d p.den).translate k)
  change (decide (lo ≤ q ∧ q ≤ hi) && (chopped d p).localTest k q lo hi) = true at v
  obtain ⟨P,e,hp,he⟩ := fit hk h.num d
  obtain ⟨Q,f,hq,hf⟩ := fit hk h.den d
  simp only [Pair.localTest,ChartHighQuotient.check,Bool.and_eq_true,decide_eq_true_eq] at v
  have hd := (hq.translate k).lower
  rw [lower_local] at hd
  have hd₀ : 0 < ((cut d p.den).translate k).lower.span.lo :=
    div_pos (sub_pos.mpr (by exact_mod_cast v.2.1.1)) JetBall.pos
  have hd₁ := hd₀.trans_le (JetBall.has_iff.mp hd).1
  have t := ((hp.translate k).residual (hq.translate k) (rat_at q)).upper
  rw [residual_local] at t
  have s : 0 ≤ min ((q:ℝ)-lo) (hi-q) :=
    le_min (sub_nonneg.mpr (by exact_mod_cast v.1.1)) (sub_nonneg.mpr (by exact_mod_cast v.1.2))
  apply Ratio.Checks.leaf (q := (q:ℝ))
  constructor
  · rw [hm,hr]; exact hd₁.trans_le (lower hf)
  · rw [hm,hr,← hl,← hu]
    refine (upper he hf _).trans (le_trans ?_ (mul_le_mul_of_nonneg_left (lower hf) s))
    rw [min_mul_of_nonneg _ _ hd₁.le]
    exact le_min (le_at t ((minus (rat_at q) (rat_at lo)).mul hd) v.2.1.2)
      (le_at t ((minus (rat_at hi) (rat_at q)).mul hd) v.2.2)

theorem sound (h : p.Fits R) (hl : (lo:ℝ) = I.lo) (hu : (hi:ℝ) = I.hi)
    (v : verify d p lo hi = true) : R.Checks I (-1) 1 := by
  simp only [verify,Bool.and_eq_true] at v
  refine .split (t := 0) (by norm_num) (.split (t := -1/2) (by norm_num) ?_ ?_)
    (.split (t := 1/2) (by norm_num) ?_ ?_)
  · exact leaf h hl hu (-3) (by norm_num) (by norm_num) (by norm_num) v.1.1.1
  · exact leaf h hl hu (-1) (by norm_num) (by norm_num) (by norm_num) v.1.1.2
  · exact leaf h hl hu 1 (by norm_num) (by norm_num) (by norm_num) v.1.2
  · exact leaf h hl hu 3 (by norm_num) (by norm_num) (by norm_num) v.2

def deltaOK (s : Card) (P Q : Model) := verify 24 (s.cap.delta s.n s.massRatio s.K P Q) (-100) s.Δ

theorem quotients {s : Card} {order : ℕ} {path : JetBall.PricePath s.n order s.center}
    {P Q : Model} {a : s.affine = true} (hc : s.site = true) (ht : s.massOK = true)
    (hf : s.capOK = true) (hp : s.psiOK = true)
    (hx : P.Fits ((Card.data a path).input.price.row true))
    (hy : Q.Fits ((Card.data a path).input.price.row false)) (hd : deltaOK s P Q = true) :
    (Card.data a path).input.Quotients (s.hull s.psi) := by
  have f := Card.cap_fits a path hc
  have t := Card.mass_has a path hc ht
  simp only [Card.capOK,Bool.and_eq_true] at hf
  obtain ⟨⟨⟨⟨⟨⟨⟨h,H⟩,e⟩,g⟩,m⟩,l⟩,k⟩,j⟩ := hf
  exact ⟨direct_sound f.h h,direct_sound f.H H,direct_sound f.ell e,direct_sound f.gap g,
    direct_sound f.mult m,direct_sound f.line l,direct_sound f.k₁ k,direct_sound f.k₂ j,
    (f.psi t).checks _ _ _ rfl rfl hp,
    sound (f.delta t (Card.K_fits a path) hx hy) (by norm_num [Card.hull]) rfl hd⟩

end SphericalCovering.ChartHighTemplate.Trim
