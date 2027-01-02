module

public import ChartErrors
public import ChartExitBounds
public import ChartProjection

@[expose] public section

/-! Radius-to-exit refinement in the raised charts. The radius is an
incoming bound. Neither the spectral update nor the two-dimensional
exit test assumes the interval that it is about to prove. -/
noncomputable section
namespace SphericalCovering.ChartRefine
open Module Finset Real ChartGaussian ChartGaussian.Exit ChartProjection ChartConcentration
open AngularLoss (rayMean)

variable {n : ℕ} {r u χ R t : ℝ}
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {B : Basis (Fin n) ℝ E}

/-- Acceptance of either upper estimate, or a nonpositive numerator.
The norm ratio is used only for a strictly positive lower denominator. -/
def Accept (s D L t : ℝ) : Prop :=
  D ≤ 0 ∨ capBound s D ≤ t^2 ∨ 0 < L ∧ (max D 0)^2 / L ≤ t^2

private lemma Accept.mono {s D L s' D' L' : ℝ} (h : Accept s' D' L' t)
    (hs : 0 ≤ s) (hss : s ≤ s') (hs' : s' < 1) (hd : D ≤ D') (hl : L' ≤ L) :
    Accept s D L t := by
  rcases h with h | h | ⟨hp,h⟩
  · exact Or.inl (hd.trans h)
  · exact Or.inr (Or.inl ((capBound_mono hs hss hs' hd).trans h))
  · exact Or.inr (Or.inr ⟨hp.trans_le hl,
      (div_le_div₀ (sq_nonneg _) (pow_le_pow_left₀ (le_max_right _ _) (max_le_max hd le_rfl) _)
        hp hl).trans h⟩)

/-- The scalar test may use any upper bounds `s,g` and lower bound `M`
covering its parameter cell. No chamber or unknown face is an input. -/
structure Test (n : ℕ) (r u χ R t : ℝ) : Prop where
  nonneg : 0 ≤ t
  inputs : ∃ s M g : ℝ, 1-cos r^2 ≤ s ∧ s < 1 ∧ M ≤ (u-1)/(n-1:ℝ) ∧ ge n χ ≤ g ∧
    ∀ b ∈ Set.Icc (0:ℝ) 1, ∀ θ ∈ Set.Icc (0:ℝ) 1,
      Accept s (Dstar R M b θ g) (Lstar R M b θ) t

/-- Endpoint lower bound for the remaining Gram form. -/
def lowerNorm (R M a b p : ℝ) := M+(1-M)*a-R*b*√(2*(1-p)*(1-a))

/-- Split either coordinate at an arbitrary point in the interval. A
leaf checks only its endpoints; `a,b` enclose `B₀`, `p,q` enclose `θ`. -/
inductive Subdivision (s R M g t : ℝ) : ℝ → ℝ → ℝ → ℝ → Prop where
  | leaf {a b p q : ℝ} : Accept s (Dstar R M b q g) (lowerNorm R M a b p) t →
      Subdivision s R M g t a b p q
  | first {a b p q v : ℝ} : v ∈ Set.Icc a b → Subdivision s R M g t a v p q →
      Subdivision s R M g t v b p q → Subdivision s R M g t a b p q
  | second {a b p q v : ℝ} : v ∈ Set.Icc p q → Subdivision s R M g t a b p v →
      Subdivision s R M g t a b v q → Subdivision s R M g t a b p q

section Boxes
variable {s M g a b p q : ℝ}

theorem Subdivision.sound (h : Subdivision s R M g t a b p q)
    (hs : 0 ≤ s) (hs' : s < 1) (hR : 0 ≤ R) (hm : M ≤ 1)
    (ha : 0 ≤ a) (hb : b ≤ 1) (hp : 0 ≤ p) (hq : q ≤ 1)
    {x y : ℝ} (hx : x ∈ Set.Icc a b) (hy : y ∈ Set.Icc p q) :
    Accept s (Dstar R M x y g) (Lstar R M x y) t := by
  induction h with
  | @leaf a b p q h =>
    have hx₀ := ha.trans hx.1
    have hq₀ := (hp.trans hy.1).trans hy.2
    have hy₁ := sub_nonneg.mpr (hy.2.trans hq)
    have hx₁ := sub_nonneg.mpr (hx.2.trans hb)
    apply h.mono hs le_rfl hs'
    · exact sub_le_sub_right (mul_le_mul_of_nonneg_left
        (min_le_min (sqrt_le_sqrt (mul_le_mul hy.2 hx.2 hx₀ hq₀)) le_rfl) hR) _
    · refine sub_le_sub (add_le_add le_rfl (mul_le_mul_of_nonneg_left hx.1 (sub_nonneg.mpr hm))) ?_
      apply mul_le_mul (mul_le_mul_of_nonneg_left hx.2 hR) _ (sqrt_nonneg _)
        (mul_nonneg hR (hx₀.trans hx.2))
      apply sqrt_le_sqrt
      exact mul_le_mul (mul_le_mul_of_nonneg_left (sub_le_sub_left hy.1 1) (by norm_num))
        (sub_le_sub_left hx.1 1) hx₁ (mul_nonneg (by norm_num)
          (hy₁.trans (sub_le_sub_left hy.1 1)))
  | @first a b p q v hv _ _ ih₁ ih₂ =>
    rcases le_total x v with h|h
    · exact ih₁ ha (hv.2.trans hb) hp hq ⟨hx.1,h⟩ hy
    · exact ih₂ (ha.trans hv.1) hb hp hq ⟨h,hx.2⟩ hy
  | @second a b p q v hv _ _ ih₁ ih₂ =>
    rcases le_total y v with h|h
    · exact ih₁ ha hb hp (hv.2.trans hq) hx ⟨hy.1,h⟩
    · exact ih₂ ha hb (hp.trans hv.1) hq hx ⟨h,hy.2⟩

theorem Test.of_subdivision (ht : 0 ≤ t) (hs : 1-cos r^2 ≤ s) (hs' : s < 1)
    (hR : 0 ≤ R) (hm : M ≤ 1) (hM : M ≤ (u-1)/(n-1:ℝ)) (hg : ge n χ ≤ g)
    (h : Subdivision s R M g t 0 1 0 1) : Test n r u χ R t := by
  have hs₀ := (sub_nonneg.mpr (Real.cos_sq_le_one r)).trans hs
  exact ⟨ht,s,M,g,hs,hs',hM,hg,fun _ hx _ hy =>
    h.sound hs₀ hs' hR hm le_rfl le_rfl le_rfl le_rfl hx hy⟩

end Boxes

/-- From any already certified radius to a new left cut on every
realized exit, not merely almost every exit. -/
theorem Test.lower (p : Test n r (parameter B) (chi B (parameter B)) R t)
    (hn : 3 < n) (hb : ∀ i, ‖B i‖ = 1) (hc : SignedCondition B r)
    (hK : 1 < capParameter n r) (he : 0 < epsilon B (parameter B))
    (hR : epsilon B (parameter B) ≤ R) {i : Fin n} {c : ℝ} (hw : Realized B i c) : -t ≤ c := by
  obtain ⟨s,M,g,hs,hs',hM,hg,h⟩ := p.inputs
  obtain ⟨x,hx,hi,hx₁,rfl⟩ := hw.face
  have hn' : (0:ℝ) < n := by positivity
  obtain ⟨hl,hu⟩ := parameter_bounds B (by omega) hb hc
  have hs₀ : 0 < 1-cos r^2 := sub_pos.mpr (lt_of_mul_lt_mul_left
    (show (n:ℝ)*cos r^2 < n*1 by rw [mul_one];exact hl.trans_lt hu) hn'.le)
  have hs₁ : 1-cos r^2 < 1 := sub_lt_self 1
    (pos_of_mul_pos_right (zero_lt_one.trans hK) hn'.le)
  have ax : Axis B (fun _ => 1) (1-(1-cos r^2)) := by rw [sub_sub_cancel];exact axis_signed hc
  obtain ⟨b,hb',θ,hθ,h₁,h₂⟩ := unit_exit_bounds B hn.le hb ax hs₀ hs₁ he hR hM hg hx hi hx₁
  have hc' := h₁.trans (capBound_mono hs₀.le hs hs' le_rfl)
  rw [neg_le]
  refine (le_max_left _ 0).trans (le_of_sq_le_sq ?_ p.nonneg)
  rcases h b hb' θ hθ with hD | hcap | ⟨hL,hN⟩
  · exact hc'.trans (by simp [capBound,max_eq_right hD,sq_nonneg])
  · exact hc'.trans hcap
  · exact (h₂ hL).trans hN

/-- Regular transverse eigenvalue. -/
def mu (n : ℕ) (u : ℝ) := 1-(u-1)/(n-1:ℝ)

def DG (n : ℕ) (u R : ℝ) := min (n:ℝ) (max (mu n u) u + nu n*R)

def gap (h : Initial n r) (u R : ℝ) := displacement h.ref h.Δ (DG n u R) h.e (cos r^2) 0

private lemma regular_upper (hn : 1 < n) (u : ℝ) (x : Fin n → ℝ) :
    regularForm n u x ≤ max (mu n u) u * ∑ i, x i^2 := by
  have hd : 0 < (n:ℝ)-1 := sub_pos.mpr (by exact_mod_cast hn)
  have hx : 0 ≤ ∑ i,x i^2 := sum_nonneg fun _ _ => sq_nonneg _
  rw [regularForm]
  rcases le_total 1 u with hu|hu
  · have h : (∑ i,x i)^2 ≤ n*(∑ i,x i^2) := by
      simpa using sum_mul_sq_le_sq_mul_sq univ (fun _ : Fin n => (1:ℝ)) x
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right _ _) hx)
    have e : 1-(u-1)/(n-1:ℝ)+(u-1)/(n-1:ℝ)*n = u := by field_simp;ring
    linarith only [mul_le_mul_of_nonneg_left h (div_nonneg (sub_nonneg.mpr hu) hd.le),
      congrArg (· * ∑ i,x i^2) e]
  · refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_left _ _) hx)
    have he := mul_nonpos_of_nonpos_of_nonneg
      (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hu) hd.le) (sq_nonneg (∑ i,x i))
    unfold mu
    linarith only [he]

private lemma perturbation (hn : 3 < n) (hb : ∀ i, ‖B i‖ = 1)
    (he : 0 < epsilon B (parameter B)) (x : Fin n → ℝ) :
    basisForm B x - regularForm n (parameter B) x ≤ nu n*epsilon B (parameter B)*∑ i,x i^2 := by
  let A := Z B (parameter B)
  have hA := Graph.Z_normalized B hb he
  have h₀ : 0 ≤ ∑ i, x i^2 := sum_nonneg fun _ _ => sq_nonneg _
  have hcs := sum_mul_sq_le_sq_mul_sq univ x (mv A x)
  have h : -(∑ i,x i*mv A x i) ≤ nu n * ∑ i,x i^2 := by
    apply le_of_sq_le_sq _ (mul_nonneg (nu_nonneg n) h₀)
    rw [neg_sq]
    exact hcs.trans ((mul_le_mul_of_nonneg_left (mv_A_bound (by omega) hA x) h₀).trans_eq (by ring))
  have eq : epsilon B (parameter B) * (∑ i,x i*mv A x i) =
      regularForm n (parameter B) x-basisForm B x := by
    rw [← form_difference]
    simp only [mv,A,Z,mul_sum]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    field_simp
  linarith only [eq,mul_le_mul_of_nonneg_left h he.le]

/-- The trace bound and spectral perturbation bound are simultaneously valid. -/
theorem spectral (hn : 3 < n) (hb : ∀ i, ‖B i‖ = 1) (he : 0 < epsilon B (parameter B))
    (hR : epsilon B (parameter B) ≤ R) (x : Fin n → ℝ) :
    basisForm B x ≤ DG n (parameter B) R * ∑ i,x i^2 := by
  have h₀ : 0 ≤ ∑ i, x i^2 := sum_nonneg fun _ _ => sq_nonneg _
  rw [DG,min_mul_of_nonneg _ _ h₀]
  apply le_min (gram_initial hb x)
  rw [add_mul]
  have h := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hR (nu_nonneg n)) h₀
  linarith only [h,regular_upper (by omega) (parameter B) x,perturbation hn hb he x]

/-- Recompute the initial displacement with the incoming spectral radius. -/
theorem refine (h : Initial n r) (hb : ∀ i, ‖B i‖ = 1) (hc : SignedCondition B r)
    (hK : 1 < capParameter n r) (hbad : price (basisForm B) ≤ regularPrice n (capParameter n r))
    (he : 0 < epsilon B (parameter B)) (hR : epsilon B (parameter B) ≤ R) :
    parameter B ∈ Set.Icc (capParameter n r) (capParameter n r+n*gap h (parameter B) R) := by
  have hn := h.dim
  have hp : (0:ℝ) < n := by positivity
  have hcos : 0 < cos r^2 := pos_of_mul_pos_right (zero_lt_one.trans hK) hp.le
  have m : ExitMeans B h.ref (ChartCentroid.mean B) (rayMean (basisForm B)) :=
    chamber_means hn hb (signed_one hc hK) h.ht h.hk h.test
      (fun _ c hc' hw => h.curve c hc' (hw.lower hb hc))
  have w := h.locate hb hc hK hbad
  have hD : 0 ≤ DG n (parameter B) R := le_min hp.le (add_nonneg
    (((zero_lt_one.trans hK).le.trans w.parameter.1).trans (le_max_right _ _))
    (mul_nonneg (nu_nonneg n) (he.le.trans hR)))
  have hloc := (m.displacement hp hcos (axis_signed hc) hbad h.checks.1 hD (spectral hn hb he hR)
    h.positive w.mean (Or.inr ⟨rfl,rfl⟩)).2
  rw [meanParameter_eq hp] at hloc
  exact hloc

/-- Converting an enclosure of displacement into the transverse
eigenvalue interval uses the lower end of the band for the lower
bound, including the sign of its displacement correction. -/
theorem mu_bounds (hn : 1 < n) {sLo sHi δ : ℝ}
    (hs : 1-cos r^2 ∈ Set.Icc sLo sHi)
    (hu : u ∈ Set.Icc (capParameter n r) (capParameter n r+n*δ)) :
    mu n u ∈ Set.Icc (n*(sLo-δ)/(n-1:ℝ)) (n*sHi/(n-1:ℝ)) := by
  have hd : 0 < (n:ℝ)-1 := sub_pos.mpr (by exact_mod_cast hn)
  have hp : 0 ≤ (n:ℝ) := Nat.cast_nonneg _
  rw [Set.mem_Icc,mu]
  rw [Set.mem_Icc,capParameter] at hu
  constructor
  · field_simp;linarith only [hu.2,mul_le_mul_of_nonneg_left hs.1 hp]
  · field_simp;linarith only [hu.1,mul_le_mul_of_nonneg_left hs.2 hp]

theorem gap_le (h : Initial n r) (u R : ℝ) : gap h u R ≤ h.gap := by
  unfold gap Initial.gap displacement
  apply add_le_add_left
  have hℓ := h.ref.lpos
  have he := h.positive
  apply pow_le_pow_left₀ (by positivity)
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (min_le_left _ _)) he)

end SphericalCovering.ChartRefine
