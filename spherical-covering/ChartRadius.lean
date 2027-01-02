module

public import ChartErrors
public import ChartUpper

@[expose] public section
noncomputable section
namespace SphericalCovering.ChartRadius
open Module MeasureTheory Finset ChartIdent ChartProjection ChartConcentration ChartGaussian.Graph Real

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {B : Basis (Fin n) ℝ E} {A : Fin n → Fin n → ℝ} {X Y : Vec n → Vec n}

def cross (B : Basis (Fin n) ℝ E) (X Y : Vec n → Vec n) :=
  ∑ i, ∫ v, X v i * Y v i ∂law B

def energy (B : Basis (Fin n) ℝ E) (X : Vec n → Vec n) := ∑ i, ∫ v, X v i ^ 2 ∂law B

def Rows (X : Vec n → Vec n) := ∀ i, Good (fun v => X v i)

lemma good_sum {F : Fin n → Vec n → ℝ} (h : ∀ i, Good (F i)) (s : Finset (Fin n)) :
    Good (fun v => ∑ i ∈ s, F i v) := by
  induction s using Finset.induction_on with
  | empty => simpa using (Good.const (n := n) 0)
  | @insert i s hi ih =>
    simp only [sum_insert hi]
    simpa only [zero_sub,sub_neg_eq_add] using (h i).sub ((Good.const 0).sub ih)

lemma Rows.mv (h : Rows X) (M : Fin n → Fin n → ℝ) : Rows (fun v => ChartProjection.mv M (X v)) :=
  fun i => good_sum (fun j => (Good.const (M i j)).mul (h j)) univ

lemma energy_nonneg (B : Basis (Fin n) ℝ E) (X : Vec n → Vec n) : 0 ≤ energy B X :=
  sum_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _

variable (hn : 3 < n) (hs : AngularLoss.Signed (SignedSurvival.matrix B) 1) (hu : ∀ i, ‖B i‖ = 1)
include hn hs

/-- No division by a possibly zero energy. -/
theorem cauchy (hX : Rows X) (hY : Rows Y) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (ex : energy B X ≤ x^2) (ey : energy B Y ≤ y^2) : |cross B X Y| ≤ x*y := by
  have h (t : ℝ) : 0 ≤ energy B X*(t*t)+2*cross B X Y*t+energy B Y := by
    unfold energy cross
    rw [sum_mul,mul_sum,sum_mul,← sum_add_distrib,← sum_add_distrib]
    refine sum_nonneg fun i _ => ?_
    have hi := ((hX i).mul (hX i)).integrable hn hs
    have hj := ((hX i).mul (hY i)).integrable hn hs
    have hk := ((hY i).mul (hY i)).integrable hn hs
    have hl : Integrable (fun v => X v i * X v i * (t*t) + 2*(X v i*Y v i)*t) (law B) :=
      (hi.mul_const _).add ((hj.const_mul _).mul_const _)
    simp only [sq]
    rw [← integral_mul_const,← integral_const_mul,← integral_mul_const,
      ← integral_add (hi.mul_const _) ((hj.const_mul _).mul_const _),
      ← integral_add hl hk]
    apply integral_nonneg
    intro v
    change 0 ≤ X v i*X v i*(t*t)+2*(X v i*Y v i)*t+Y v i*Y v i
    linarith only [sq_nonneg (X v i*t+Y v i)]
  have d := discrim_le_zero h
  unfold discrim at d
  apply le_of_sq_le_sq _ (mul_nonneg hx hy)
  rw [sq_abs,mul_pow]
  exact le_trans (by linarith only [d] : cross B X Y ^ 2 ≤ energy B X * energy B Y)
    (mul_le_mul ex ey (energy_nonneg _ _) (sq_nonneg _))

theorem project (hA : Normalized A) (hX : Rows X) :
    energy B (fun v => mv (P A) (X v)) ≤ nu n ^ 2 * energy B X := by
  have hi {Z : Vec n → Vec n} (hz : Rows Z) :
      energy B Z = ∫ v, ∑ i, Z v i ^ 2 ∂law B := by
    unfold energy
    rw [integral_finsetSum _ (fun i _ => by simpa only [sq] using ((hz i).mul (hz i)).integrable hn hs)]
  have hi' {Z : Vec n → Vec n} (hz : Rows Z) : Integrable (fun v => ∑ i, Z v i ^ 2) (law B) := by
    simp only [sq]
    exact (good_sum (fun i => (hz i).mul (hz i)) univ).integrable hn hs
  rw [hi (hX.mv _),hi hX,← integral_const_mul]
  exact integral_mono (hi' (hX.mv _)) ((hi' hX).const_mul _) fun v => mv_bound (by omega) hA _

lemma mv_mul (hX : Rows X) (M : Fin n → Fin n → ℝ) (i : Fin n)
    {f : Vec n → ℝ} (hf : Good f) :
    (∫ v, mv M (X v) i * f v ∂law B) = ∑ j, M i j * ∫ v, X v j * f v ∂law B := by
  simp only [mv,sum_mul,mul_assoc]
  rw [integral_finsetSum _ (fun j _ => (((hX j).mul hf).integrable hn hs).const_mul _)]
  simp only [integral_const_mul]

/-- Contract a diagonal mixed moment with the two copies of the same
matrix. This is the only place the diagonal structure is used. -/
lemma diagonal (hX : Rows X) (hY : Rows Y) (M : Fin n → Fin n → ℝ) (d : Vec n)
    (he : ∀ i j, (∫ v, X v i*Y v j ∂law B) = if i = j then d i else 0) :
    cross B (fun v => mv M (X v)) (fun v => mv M (Y v)) =
      ∑ i, (∑ j, M j i ^ 2)*d i := by
  unfold cross
  simp only [sum_mul]
  rw [sum_comm (f := fun i j => M j i ^ 2 * d i)]
  refine sum_congr rfl fun i _ => ?_
  rw [mv_mul hn hs hX M i (hY.mv M i)]
  refine sum_congr rfl fun j _ => ?_
  simp_rw [mul_comm (X _ j) (mv _ _ _),mv_mul hn hs hY M i (hX j)]
  simp_rw [mul_comm (Y _ _) (X _ _),he]
  simp [mul_ite,sq,mul_assoc]

lemma mean_project (hX : Rows X) (M : Fin n → Fin n → ℝ) (i : Fin n) :
    (∫ v, mv M (X v) i ∂law B) = mv M (fun j => ∫ v, X v j ∂law B) i := by
  simpa only [mul_one,mv] using mv_mul hn hs hX M i (Good.const 1)

/-- First energy identity in units of `ε²`. -/
theorem lower_identity (h₀ : ∑ i, r A i = 0) (l : ℝ) (hu : ∀ i, ‖B i‖ = 1) :
    let y := fun v => mv (P A) (a B v)
    let z := fun v => mv (P A) (fun i => exitL n (c B i v)-l)
    energy B y = (∑ i, w A i * ∫ v, kappaOne n (c B i v) ∂law B) +
      l * (∑ i, r A i * mv (P A) (ChartCentroid.mean B) i) + cross B z y := by
  intro y z
  have ha : Rows (a B) := good_a hn hs
  have hy : Rows y := ha.mv _
  have hz : Rows z := Rows.mv (X := fun v i => exitL n (c B i v)-l)
    (fun i => (good_L hn hs hu i).sub (Good.const l)) _
  let x := fun v i => a B v i-exitL n (c B i v)
  have hx : Rows x := fun i => (ha i).sub (good_L hn hs hu i)
  have hd := diagonal hn hs hx ha (P A) _ (ident_one hn hs hu)
  have hx' (v i) : mv (P A) (x v) i = y v i - l*r A i - z v i := by
    rw [← row_sum h₀ i]
    simp only [x,y,z,mv,mul_sum,← sum_sub_distrib]
    exact sum_congr rfl fun _ _ => by ring
  rw [show (∑ i, w A i * ∫ v, kappaOne n (c B i v) ∂law B) = _ from hd.symm]
  change energy B y = cross B (fun v => mv (P A) (x v)) y + _ + _
  unfold energy cross
  rw [mul_sum,← sum_add_distrib,← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  have he : (∫ v, y v i ∂law B) = mv (P A) (ChartCentroid.mean B) i := by
    simpa only [mean_a hn hs] using mean_project hn hs ha (P A) i
  have hf := ((hy i).mul (hy i)).integrable hn hs
  have hg := ((hz i).mul (hy i)).integrable hn hs
  have hi := (hy i).integrable hn hs
  simp_rw [hx',sub_mul]
  have hl : Integrable (fun v => y v i*y v i-l*r A i*y v i) (law B) := hf.sub (hi.const_mul _)
  rw [integral_sub hl hg,integral_sub hf (hi.const_mul _),integral_const_mul,he]
  simp only [sq]
  ring

private lemma mean_square {f : Vec n → ℝ} (hf : Good f) (z : ℝ) :
    (∫ v, f v ∂law B - z)^2 ≤ ∫ v, (f v-z)^2 ∂law B := by
  have hμ := prob hn hs
  let x := (∫ v, f v ∂law B) - z
  have hg := hf.sub (Good.const z)
  have hi := hg.integrable hn hs
  have hj : Integrable (fun v => (f v-z)^2) (law B) := by
    simpa only [sq] using (hg.mul hg).integrable hn hs
  have h := integral_mono (show Integrable (fun v => 2*x*(f v-z)-x^2) (law B)
    from (hi.const_mul _).sub (integrable_const _)) hj (fun v => by
      dsimp only; linarith only [sq_nonneg (f v-z-x)])
  rw [integral_sub (hi.const_mul _) (integrable_const _),integral_const_mul,
    integral_sub (hf.integrable hn hs) (integrable_const _)] at h
  simp only [integral_const,probReal_univ,one_smul] at h
  unfold x at h
  linarith only [h]

private lemma deficit {f : Vec n → ℝ} (hf : Good f) (z : ℝ) :
    (max (z-(∫ v, f v ∂law B)) 0)^2 ≤ ∫ v, (max (z-f v) 0)^2 ∂law B := by
  have hμ := prob hn hs
  have hg : Good (fun v => max (z-f v) 0) := by
    obtain ⟨C,hC⟩ := ((Good.const z).sub hf).bound
    refine ⟨(measurable_const.sub hf.meas).max measurable_const,
      fun _ ht _ => by rw [hf.ray _ ht],C,?_⟩
    intro v hv
    rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
    exact (max_le (le_abs_self _) (abs_nonneg _)).trans (by simpa using hC v hv)
  have hm := integral_mono (show Integrable (fun v => z-f v) (law B)
    from (integrable_const z).sub (hf.integrable hn hs)) (hg.integrable hn hs)
      (fun v => le_max_left _ _)
  rw [integral_sub (integrable_const _) (hf.integrable hn hs),integral_const,probReal_univ,
    one_smul] at hm
  have hp := max_le hm (integral_nonneg (fun _ => le_max_right _ _))
  exact (pow_le_pow_left₀ (le_max_right _ _) hp 2).trans
    (by simpa only [sub_zero] using mean_square hn hs hg 0)

omit hn hs in
private lemma row_error (hA : Normalized A) (hn : 2 ≤ n) {e l : ℝ} (he : 0 ≤ e)
    (h₀ : ∑ i, r A i = 0) (x : Vec n) (hx : (∑ i, (x i-l)^2) ≤ e^2) :
    -(nu n*e*rho A) ≤ (∑ i, r A i*mv (P A) x i)-l*rho A^2 := by
  let y := fun i => x i-l
  have hm := (mv_bound hn hA y).trans (mul_le_mul_of_nonneg_left hx (sq_nonneg _))
  have hρ : rho A ^ 2 = ∑ i, r A i ^ 2 := sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _)
  have hi : |∑ i, r A i*mv (P A) y i| ≤ nu n*e*rho A := by
    have hpos : 0 ≤ rho A := sqrt_nonneg _
    apply le_of_sq_le_sq _ (mul_nonneg (mul_nonneg (nu_nonneg _) he) hpos)
    rw [sq_abs,mul_pow,mul_pow,hρ,mul_comm (nu n ^ 2 * e ^ 2)]
    exact (sum_mul_sq_le_sq_mul_sq univ _ _).trans
      (mul_le_mul_of_nonneg_left hm (sum_nonneg fun _ _ => sq_nonneg _))
  apply (abs_le.mp hi).1.trans
  rw [hρ,mul_sum,← sum_sub_distrib]
  apply le_of_eq
  refine sum_congr rfl fun i _ => ?_
  have heq : mv (P A) y i = mv (P A) x i - l*r A i := by
    simp only [mv,y,mul_sub,sum_sub_distrib,← sum_mul,row_sum h₀,mul_comm l]
  rw [heq]; ring

open ChartGaussian ChartUpper
omit hn hs

/-- Four scalar pointwise majorants; only the falling part of κ₁ is charged. -/
structure Bounds {r₀ : ℝ} (h : Initial n r₀) (lo m κ₀ L₀ T₀ J₀ eκ eL eT eJ : ℝ) : Prop where
  nonneg : 0 ≤ L₀
  kappa : Error h lo (fun x => max (κ₀-kappaOne n x) 0) eκ
  line : Error h lo (fun x => exitL n x-L₀) eL
  transverse : Error h lo (fun x => exitH n x-m*exitL n x-T₀) eT
  correction : Error h lo (fun x => kappaTwo n x-m*kappaOne n x-J₀) eJ

theorem from_errors {r₀ : ℝ} {h : Initial n r₀} (hw : h.Window B)
    (hb : ∀ i, ‖B i‖ = 1) (hc : SignedCondition B r₀) (hK : 1 < capParameter n r₀)
    (he : 0 < epsilon B (parameter B))
    {lo : ℝ} (hlow : ∀ i x, Realized B i x → lo ≤ x)
    {κ₀ L₀ T₀ J₀ eκ eL eT eJ W : ℝ} (bounds : Bounds h lo (mu B) κ₀ L₀ T₀ J₀ eκ eL eT eJ)
    (hW : ∑ i, w (Z B (parameter B)) i ^ 2 ≤ W) :
    let ρ := rho (Z B (parameter B))
    let β := κ₀*(2-ρ^2/n)-eκ*√W+L₀*h.ref.l*ρ^2-nu n*L₀*h.e*ρ
    let σ := √(β+nu n^2*eL^2/4)-nu n*eL/2
    0 < β → epsilon B (parameter B) ≤ eT/σ+ρ*eJ/(n*σ^2) := by
  let A := Z B (parameter B)
  let ε := epsilon B (parameter B)
  let y := fun v => mv (P A) (a B v)
  let l := fun v i => exitL n (c B i v)-L₀
  let z := fun v => mv (P A) (l v)
  let t := fun v i => T B v i-T₀
  let κ := fun i => ∫ v, kappaOne n (c B i v) ∂law B
  let θ := √(energy B y)
  have hn := h.dim
  have hs := signed_one hc hK
  have hp : 0 < (n:ℝ) := by positivity
  have hA : Normalized A := Z_normalized B hb he
  have h₀ : ∑ i, r A i = 0 := by
    simp only [A,r,Z,← sum_div,Y_sum B (by omega) rfl,zero_div]
  have hρ : ∑ i, r A i ^ 2 = rho A ^ 2 :=
    (sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _)).symm
  have hy : Rows y := good_mv hn hs (P A)
  have hl : Rows l := fun i => (good_L hn hs hb i).sub (Good.const _)
  have ht : Rows t := fun i => (good_T hn hs hb i).sub (Good.const _)
  have hθ : energy B y = θ^2 := (sq_sqrt (energy_nonneg _ _)).symm
  have hel : energy B l ≤ eL^2 := hw.error hb hc hK hlow bounds.line hl
  have het : energy B t ≤ eT^2 := hw.error hb hc hK hlow bounds.transverse ht
  have hz : energy B z ≤ (nu n * eL)^2 := by
    rw [mul_pow]
    exact (project hn hs hA hl).trans (mul_le_mul_of_nonneg_left hel (sq_nonneg _))
  have hlc := (abs_le.mp (cauchy hn hs (hl.mv (P A)) hy
    (mul_nonneg (nu_nonneg _) bounds.line.positive) (sqrt_nonneg _) hz hθ.le)).1
  have htc := (abs_le.mp (cauchy hn hs ht hy bounds.transverse.positive
    (sqrt_nonneg _) het hθ.le)).1
  have hk : (∑ i, (max (κ₀-κ i) 0)^2) ≤ eκ^2 := by
    refine le_trans (sum_le_sum fun i _ => deficit hn hs (good_kappaOne hn hs hb i) κ₀)
      (hw.error hb hc hK hlow bounds.kappa ?_)
    intro i
    have hf := (Good.const κ₀).sub (good_kappaOne hn hs hb i)
    obtain ⟨C,hC⟩ := hf.bound
    refine ⟨hf.meas.max measurable_const,fun _ hp' _ => by rw [(good_kappaOne hn hs hb i).ray _ hp'],C,?_⟩
    intro v hv
    rw [Real.norm_eq_abs,abs_of_nonneg (le_max_right _ _)]
    exact (max_le (le_abs_self _) (abs_nonneg _)).trans (by simpa using hC v hv)
  have hj : (∑ i, (j B i-J₀)^2) ≤ eJ^2 := by
    have hg (i) := (good_kappaTwo hn hs hb i).sub ((Good.const (mu B)).mul (good_kappaOne hn hs hb i))
    exact (sum_le_sum fun i _ => mean_square hn hs (hg i) J₀).trans
      (hw.error hb hc hK hlow bounds.correction fun i => (hg i).sub (Good.const J₀))
  let d := (∑ i, r A i*mv (P A) (ChartCentroid.mean B) i)-h.ref.l*rho A^2
  have hd : -(nu n*h.e*rho A) ≤ d := row_error hA (by omega) h.positive h₀ _ hw.mean
  intro ρ β σ hβ
  have hβ' : 0 < κ₀*(∑ i, w A i)-eκ*√W+L₀*h.ref.l*ρ^2-nu n*L₀*h.e*ρ := by
    rw [sum_w hA]; exact hβ
  have hi := lower_identity hn hs h₀ L₀ hb
  have hu := upper hn hs hb he T₀
  change energy B y = (∑ i, w A i*κ i) + L₀*(∑ i, r A i*mv (P A) (ChartCentroid.mean B) i) +
    cross B z y at hi
  change ε*energy B y = -cross B t y+(∑ i, r A i*j B i)/n at hu
  have hresult := radius_from_moments (ε := ε) (ρ := rho A) (Θ := ε*θ) (lMix := ε^2*cross B z y)
    (tMix := -(ε*cross B t y)) (rowError := ε*d) hp he.le (mul_nonneg he.le (sqrt_nonneg _))
    (nu_nonneg _) bounds.line.positive bounds.transverse.positive bounds.correction.positive
    bounds.kappa.positive (sqrt_nonneg _) bounds.nonneg (w_nonneg A) hW hk hj h₀ hρ
    (by linarith only [mul_le_mul_of_nonneg_left hlc (sq_nonneg ε)])
    (by linarith only [mul_le_mul_of_nonneg_left htc he.le])
    (by linarith only [mul_le_mul_of_nonneg_left hd he.le])
    (by rw [mul_pow,← hθ,hi]; unfold d; ring)
    (by rw [mul_pow,← hθ,pow_two ε,mul_assoc,hu]; ring) hβ'
  rw [sum_w hA] at hresult
  exact hresult.2.2

end SphericalCovering.ChartRadius
