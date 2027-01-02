module

public import ChartShared

@[expose] public section
noncomputable section
namespace SphericalCovering.ChartMesh
open Real Set ChartIdent ChartConcentration ChartExitGrid ChartBudget ChartQuotient.Input
open ChartShared ChartProjection

/-! Each channel may choose its own subdivision and its own derivative
or endpoint estimate. The common squared mass is charged only once. -/
variable {n : ℕ} {r u lo D e : ℝ} {h : Initial n r} {I : Hull} {p : Budget}
  {q : ChartRadiusBox.Box} {F : ℝ → ℝ}

inductive Mesh (s : Reference n) (F : ℝ → ℝ) (D : ℝ) : ℝ → ℝ → Prop where
  | leaf {a b : ℝ} : Block s F D (Icc a b) → Mesh s F D a b
  | split {a b c : ℝ} : Mesh s F D a b → Mesh s F D b c → Mesh s F D a c

theorem Mesh.block {s : Reference n} {a b : ℝ} (m : Mesh s F D a b) : Block s F D (Icc a b) := by
  induction m with
  | leaf t => exact t
  | @split a b c _ _ hl hr =>
    apply (hl.union hr).mono
    intro x hx
    rcases le_total x b with he|he
    · exact Or.inl ⟨hx.1,he⟩
    · exact Or.inr ⟨he,hx.2⟩

/-- The upper endpoint of the tail is open, as the cap mean law requires. -/
structure Charge (s : Reference n) (F : ℝ → ℝ) (lo M e : ℝ) : Prop where
  sign : 0 ≤ e
  budget : ∃ D x : ℝ, D^2*M ≤ e^2 ∧ Mesh s F D lo x ∧ Block s F D (Ico x 1)

theorem Charge.errorAt {M cut : ℝ} (c : Charge h.ref F lo M e) (hm : h.ref.fSq h.Δ ≤ M)
    (hl : lo ≤ cut) : Error h cut F e := by
  obtain ⟨D,x,hD,hm',ht⟩ := c.budget
  refine ChartExitGrid.error c.sign ((mul_le_mul_of_nonneg_left hm (sq_nonneg D)).trans hD) ?_
  intro y hy hlow
  rcases le_total y x with hxy|hxy
  · exact ⟨Icc lo x,⟨hl.trans hlow,hxy⟩,hm'.block⟩
  · exact ⟨Ico x 1,⟨hxy,hy.2⟩,ht⟩

theorem Charge.error {M : ℝ} (c : Charge h.ref F lo M e) (hm : h.ref.fSq h.Δ ≤ M)
    (hl : lo ≤ 2*cos r^2-1) : Error h (2*cos r^2-1) F e :=
  c.errorAt hm hl

def transverse (n : ℕ) (m c : ℝ) := exitH n c-m*exitL n c
def correction (n : ℕ) (m c : ℝ) := kappaTwo n c-m*kappaOne n c

structure Charges (h : Initial n r) (u lo M eκ eL eT eJ : ℝ) : Prop where
  kappa : Charge h.ref (fun x => max (kappaOne n h.t-kappaOne n x) 0) lo M eκ
  line : Charge h.ref (fun x => exitL n x-exitL n h.t) lo M eL
  transverse : Charge h.ref (fun x => transverse n (ChartRefine.mu n u) x -
    transverse n (ChartRefine.mu n u) h.t) lo M eT
  correction : Charge h.ref (fun x => correction n (ChartRefine.mu n u) x -
    correction n (ChartRefine.mu n u) h.t) lo M eJ

/-- Six endpoint comparisons, independent of the actual row norm or
regular parameter. The negative coefficient uses the upper denominator. -/
structure Components (n : ℕ) (I : Hull) (q : ChartRadiusBox.Box) (e eκ eL eT eJ : ℝ) : Prop where
  kappa : 0 < I.k₁.lo
  line : 0 ≤ I.line.lo
  ell : 0 ≤ I.ell.lo
  neg : q.a₂ < 0
  first : eκ/I.k₁.lo ≤ q.a₁
  second : -(I.line.lo*I.ell.lo)/I.k₁.hi ≤ q.a₂
  third : nu n*I.line.hi*e/I.k₁.lo ≤ q.a₃
  fourth : nu n*eL/(2*√I.k₁.lo) ≤ q.a₄
  fifth : eT/√I.k₁.lo ≤ q.a₅
  sixth : eJ/((n:ℝ)*I.k₁.lo) ≤ q.a₆

/-- The mesh can start at the original cap bound or at a lower endpoint
established by a preceding radius estimate. -/
theorem Components.costsAt {cut M eκ eL eT eJ : ℝ} (c : Components n I q h.e eκ eL eT eJ)
    (x : I.Contains n h.t (capParameter n r)) (hm : h.ref.fSq h.Δ ≤ M)
    (hl : lo ≤ cut) (m : Charges h u lo M eκ eL eT eJ) :
    ∃ κ L T J : ℝ, ChartRadius.Bounds h cut (ChartRefine.mu n u) κ L T J eκ eL eT eJ ∧
      q.Covers n κ L h.ref.l (nu n) eκ h.e eL eT eJ := by
  have hn := h.dim
  have hp : 0 < (n:ℝ) := by positivity
  have hL := c.line.trans x.line.1
  have hℓ := c.ell.trans x.ell.1
  have hk := c.kappa.trans_le x.k₁.1
  have hν := nu_nonneg n
  have he := h.positive
  have hr := sqrt_pos.mpr c.kappa
  have hs := sqrt_le_sqrt x.k₁.1
  refine ⟨kappaOne n h.t,exitL n h.t,transverse n (ChartRefine.mu n u) h.t,
    correction n (ChartRefine.mu n u) h.t,
    ⟨hL,m.kappa.errorAt hm hl,m.line.errorAt hm hl,m.transverse.errorAt hm hl,m.correction.errorAt hm hl⟩,
    hp,hk,hL,hℓ,hν,m.kappa.sign,he,m.line.sign,m.transverse.sign,m.correction.sign,c.neg,?_,?_,?_,?_,?_,?_⟩
  · exact (div_le_div_of_nonneg_left m.kappa.sign c.kappa x.k₁.1).trans c.first
  · apply le_trans _ c.second
    rw [neg_div,neg_div,neg_le_neg_iff]
    exact div_le_div₀ (mul_nonneg hL hℓ) (mul_le_mul x.line.1 x.ell.1 c.ell hL) hk x.k₁.2
  · exact (div_le_div₀ (mul_nonneg (mul_nonneg hν (hL.trans x.line.2)) he)
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left x.line.2 hν) he) c.kappa x.k₁.1).trans c.third
  · exact (div_le_div_of_nonneg_left (mul_nonneg hν m.line.sign) (by positivity)
      (mul_le_mul_of_nonneg_left hs (by norm_num : (0:ℝ) ≤ 2))).trans c.fourth
  · exact (div_le_div_of_nonneg_left m.transverse.sign hr hs).trans c.fifth
  · exact (div_le_div_of_nonneg_left m.correction.sign (mul_pos hp c.kappa)
      (mul_le_mul_of_nonneg_left x.k₁.1 hp.le)).trans c.sixth

theorem Components.costs {eκ eL eT eJ : ℝ} (c : Components n I q h.e eκ eL eT eJ)
    (x : I.Contains n h.t (capParameter n r)) (hm : h.ref.fSq h.Δ ≤ p.mass I)
    (hl : lo ≤ 2*cos r^2-1) (m : Charges h u lo (p.mass I) eκ eL eT eJ) : Costs h u q := by
  obtain ⟨κ,L,T,J,hb,hq⟩ := c.costsAt x hm hl m
  exact ⟨κ,L,T,J,eκ,eL,eT,eJ,hb,hq⟩

end SphericalCovering.ChartMesh
