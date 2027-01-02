module

public import FanData
public import FrameBudget

@[expose] public section

/-! # Active bases sampled by a radial probability measure

Work on the ambient space, so Haar-null boundaries can be discarded. The
auxiliary threshold `t` here is the threshold on the *unit* sphere; a
threshold on the sphere of radius `√n` must first be divided by `√n`.
The cap, exit and active-coordinate events are invariant under positive
radial rescaling. -/

noncomputable section

namespace SphericalCovering.FrameProbability

open Module MeasureTheory Filter Real FrameBudget
open scoped RealInnerProductSpace

variable {E I ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {n : ℕ} {v : ι → E} {B : I → Basis (Fin n) ℝ E} {r : ℝ}

/-- Coinciding sites are to be identified before counting. Each distinct
site occurs among the generators: convexity on the exposed plane excludes
any further unit vector inside a chamber. -/
theorem every_site (hs : SupportedFan v B) (hc : UnitCapCover v r) (j : ι) :
    ∃ c i, B c i = v j := by
  obtain ⟨c, h⟩ := hs.fan.complete (v j)
  obtain ⟨y, hy, he⟩ := hs.supporting c
  let a := (B c).equivFun (v j)
  have hsum : ∑ i, a i • B c i = v j := (B c).sum_equivFun _
  have h₁ : ∑ i, a i ≤ 1 := by
    have hu := hy j
    rw [← hsum] at hu
    simpa only [inner_sum, real_inner_smul_right, he, mul_one] using hu
  have h₂ : ∑ i, a i * ⟪v j, B c i⟫ = 1 := by
    have hu := congrArg (fun z : E => ⟪v j, z⟫) hsum
    simpa only [inner_sum, real_inner_smul_right, real_inner_self_eq_norm_sq, hc.1,
      one_pow] using hu
  have hp : ∃ i, 0 < a i := by
    by_contra! hn
    have ha (i) : a i = 0 := le_antisymm (hn i) (h i)
    simp only [ha, zero_mul, Finset.sum_const_zero] at h₂
    exact zero_ne_one h₂
  obtain ⟨i, hi⟩ := hp
  refine ⟨c, i, ?_⟩
  have hle (k) : ⟪v j, B c k⟫ ≤ 1 := by
    obtain ⟨l, hl⟩ := hs.sites c k
    rw [← hl]
    have hu := norm_inner_le_norm (𝕜 := ℝ) (v j) (v l)
    rw [Real.norm_eq_abs, hc.1, hc.1, mul_one] at hu
    exact (le_abs_self _).trans hu
  have hei : ⟪v j, B c i⟫ = 1 := by
    by_contra hne
    have hlt : (∑ k, a k * ⟪v j, B c k⟫) < ∑ k, a k := by
      apply Finset.sum_lt_sum (fun k _ => mul_le_of_le_one_right (h k) (hle k))
      exact ⟨i, Finset.mem_univ _, mul_lt_of_lt_one_right hi (lt_of_le_of_ne (hle i) hne)⟩
    exact (not_lt_of_ge h₁) (h₂ ▸ hlt)
  obtain ⟨l, hl⟩ := hs.sites c i
  have hz : ‖v j - B c i‖^2 = 0 := by
    rw [norm_sub_sq_real, hei, ← hl, hc.1, hc.1]
    norm_num
  exact (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hz))).symm

/-- All of the sites of an active basis have the same supporting height.
This constructs the geometric input to the spectral budget, not just (M). -/
theorem active_chambers [Nonempty ι] [NeZero n] (hs : SupportedFan v B)
    (hc : UnitCapCover v r) (hr : r ∈ Set.Ioo 0 (π/2)) {k₀ : ℝ}
    (hk₀ : 1 < k₀) (hk : k₀ ≤ n * cos r ^ 2) :
    ∃ F : I → Chamber (Fin n) E, ∀ c, (F c).v = B c ∧ (F c).k = cos r ^ 2 ∧
      (F c).d = (1-cos r^2)/(1-(n:ℝ)⁻¹) ∧ k₀*(F c).d ≤ n*(F c).k := by
  have hcos := cos_pos_of_mem_Ioo (show r ∈ Set.Ioo (-(π/2)) (π/2) from
    ⟨by linarith [hr.1, Real.pi_pos], hr.2⟩)
  have hlt := Real.cos_lt_cos_of_nonneg_of_le_pi_div_two le_rfl hr.2.le hr.1
  rw [Real.cos_zero] at hlt
  have hsq : cos r ^ 2 < 1 := by nlinarith
  have hn : (0:ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne _))
  have hn' : (1:ℝ) < n := by linarith only [hk, hk₀, mul_lt_of_lt_one_right hn hsq]
  have hden := sub_pos.mpr (inv_lt_one_of_one_lt₀ hn')
  let d := (1-cos r^2)/(1-(n:ℝ)⁻¹)
  have hd : 0 < d := div_pos (sub_pos.mpr hsq) hden
  have hd' : d ≤ 1 := by
    have h : (n:ℝ)⁻¹ ≤ cos r ^ 2 := (inv_le_iff_one_le_mul₀ hn).mpr (by
      rw [mul_comm]; exact hk₀.le.trans hk)
    exact (div_le_one hden).mpr (sub_le_sub_left h _)
  have hscale : cos r ^ 2 + (1-(n:ℝ)⁻¹)*d = 1 := by
    unfold d
    rw [mul_div_cancel₀ _ hden.ne']
    ring
  choose y hy ht using hs.supporting
  have hp (c) : 0 < ‖y c‖ := by
    apply norm_pos_iff.mpr
    intro hz
    have h := ht c (0 : Fin n)
    rw [hz, inner_zero_left] at h
    exact zero_ne_one h
  have hlo (c) : cos r ≤ ‖y c‖⁻¹ := by
    obtain ⟨i, hi⟩ := hc.support (by linarith [hr.2, Real.pi_pos]) (y c)
    rw [← one_div, le_div_iff₀ (hp c)]
    exact hi.trans (hy c i)
  let F (c : I) : Chamber (Fin n) E := {
    v := B c
    normal := ‖y c‖⁻¹ • y c
    h := ‖y c‖⁻¹
    k := cos r ^ 2
    d := d
    unit := fun i => by obtain ⟨j,hj⟩ := hs.sites c i; rw [← hj, hc.1]
    norm_normal := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (hp c)),
      inv_mul_cancel₀ (hp c).ne']
    height := fun i => by rw [real_inner_smul_left, ht, mul_one]
    support := (sq_le_sq₀ hcos.le (inv_pos.mpr (hp c)).le).mpr (hlo c)
    hd := hd
    scale := by simpa only [Fintype.card_fin] using hscale }
  exact ⟨F, fun _ => ⟨rfl, rfl, rfl, (mul_le_of_le_one_right (by linarith) hd').trans hk⟩⟩

/-- A ray passes the auxiliary cap test. -/
def hit (t : ℝ) (u : E) : Set E := {x | t*‖x‖ ≤ ⟪u, x⟫}

/-- The boundary point on the line in direction `b i`. -/
def boundary (b : Basis (Fin n) ℝ E) (i : Fin n) (x : E) : E :=
  x - b.equivFun x i • b i

def transverse (u : E) (s : Set E) : Prop := ∀ x : E, ∀ a : ℝ, x + a • u ∈ s ↔ x ∈ s

def late (b : Basis (Fin n) ℝ E) (i : Fin n) (t : ℝ) : Set E :=
  (boundary b i) ⁻¹' (hit t (b i))ᶜ

lemma late_transverse (b : Basis (Fin n) ℝ E) (i : Fin n) (t : ℝ) :
    transverse (b i) (late b i t) := by
  intro x a
  have h : boundary b i (x + a • b i) = boundary b i x := by
    simp only [boundary, map_add, map_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Basis.equivFun_self, ite_true, mul_one, add_smul]
    abel
  simp only [late, Set.mem_preimage, h]

lemma hit_up {u x : E} {t a : ℝ} (hu : ‖u‖ = 1) (ht : 0 ≤ t) (ht' : t ≤ 1)
    (ha : 0 ≤ a) (hx : x ∈ hit t u) : x + a • u ∈ hit t u := by
  have h := norm_add_le x (a • u)
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ha, hu, mul_one] at h
  change t*‖x‖ ≤ ⟪u,x⟫ at hx
  change t*‖x + a • u‖ ≤ ⟪u, x + a • u⟫
  rw [inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hu]
  linarith only [hx, mul_le_mul_of_nonneg_left h ht, mul_le_mul_of_nonneg_right ht' ha]

/-- On each line the active and tested half-rays are nested; which comes
first can be read at its boundary point. -/
lemma miss_event (b : Basis (Fin n) ℝ E) (i : Fin n) {t : ℝ} (hu : ‖b i‖ = 1)
    (ht : 0 ≤ t) (ht' : t ≤ 1) :
    basisInterior b \ hit t (b i) = (basisInterior b ∩ late b i t) \
      ((basisFreed b i ∩ hit t (b i)) ∩ late b i t) := by
  ext x
  constructor
  · rintro ⟨hi, hn⟩
    have hlate : x ∈ late b i t := by
      intro h
      have h' := hit_up hu ht ht' (hi i).le (show boundary b i x ∈ hit t (b i) from h)
      rw [boundary, sub_add_cancel] at h'
      exact hn h'
    exact ⟨⟨hi, hlate⟩, fun h => hn h.1.2⟩
  · rintro ⟨⟨hi, hl⟩, h⟩
    exact ⟨hi, fun hh => h ⟨⟨fun j _ => hi j, hh⟩, hl⟩⟩

lemma late_subset (b : Basis (Fin n) ℝ E) (i : Fin n) {t : ℝ} (hu : ‖b i‖ = 1)
    (ht : 0 ≤ t) (ht' : t ≤ 1) :
    ((basisFreed b i ∩ hit t (b i)) ∩ late b i t) ⊆ basisInterior b ∩ late b i t := by
  rintro x ⟨⟨hf, hh⟩, hl⟩
  refine ⟨fun j => ?_, hl⟩
  by_cases he : j = i
  · subst j
    by_contra! h
    have ha := hit_up hu ht ht' (neg_nonneg.mpr h) hh
    rw [neg_smul, ← sub_eq_add_neg] at ha
    exact hl ha
  · exact hf j he

lemma late_radial (b : Basis (Fin n) ℝ E) (i : Fin n) (t : ℝ) (x : E) (a : ℝ) (ha : 0 < a) :
    a • x ∈ late b i t ↔ x ∈ late b i t := by
  have h : boundary b i (a • x) = a • boundary b i x := by
    simp only [boundary, map_smul, Pi.smul_apply, smul_eq_mul, smul_sub, smul_smul]
  simp only [late, Set.mem_preimage, Set.mem_compl_iff, hit, Set.mem_ofPred_eq, h,
    norm_smul, Real.norm_eq_abs, abs_of_pos ha, real_inner_smul_right]
  rw [mul_left_comm, mul_le_mul_iff_right₀ ha]

variable [MeasurableSpace E] [BorelSpace E] {μ ν : Measure E} [IsProbabilityMeasure μ]

lemma hit_measurable (t : ℝ) (u : E) : MeasurableSet (hit t u) :=
  (isClosed_le (continuous_const.mul continuous_norm)
    (continuous_const.inner continuous_id)).measurableSet

lemma late_measurable (b : Basis (Fin n) ℝ E) (i : Fin n) (t : ℝ) :
    MeasurableSet (late b i t) := by
  have hc : Continuous (boundary b i) :=
    continuous_id.sub (((continuous_apply i).comp b.equivFunL.continuous).smul continuous_const)
  exact (hit_measurable _ _).compl.preimage hc.measurable

/-- The axial density input in test-function form. `q x` is the completion
probability on the projected direction through `x`; the test `t` has
constant completion probability `q₀`. Both conditional identities use
the same transverse law. -/
structure AxialLaw (μ : Measure E) (b : Basis (Fin n) ℝ E) (i : Fin n)
    (t q₀ : ℝ) (q : E → ℝ) : Prop where
  positive : ∀ᵐ x ∂μ.restrict (basisFreed b i), 0 < q x
  measurable : Measurable q
  interior : ∀ s : Set E, MeasurableSet s → transverse (b i) s →
    (∀ x : E, ∀ a : ℝ, 0 < a → (a • x ∈ s ↔ x ∈ s)) →
    ∀ f : ℝ → ℝ, Measurable f →
      (∫ x in basisInterior b ∩ s, f (q x) ∂μ) =
        ∫ x in basisFreed b i ∩ s, q x * f (q x) ∂μ
  test : ∀ s : Set E, MeasurableSet s → transverse (b i) s →
    (∀ x : E, ∀ a : ℝ, 0 < a → (a • x ∈ s ↔ x ∈ s)) →
      μ.real ((basisFreed b i ∩ hit t (b i)) ∩ s) = q₀ * μ.real (basisFreed b i ∩ s)

def rel (q₀ : ℝ) (q : E → ℝ) (x : E) : ℝ := q₀/q x - 1

namespace AxialLaw

variable {b : Basis (Fin n) ℝ E} {i : Fin n} {t q₀ : ℝ} {q : E → ℝ}
    (law : AxialLaw μ b i t q₀ q)

include law

omit [BorelSpace E] [IsProbabilityMeasure μ] in
/-- Cancellation of the completion probability, localized to any conic
transverse event. It is essential that the event need not be the full link. -/
lemma cancel (s : Set E) (hs : MeasurableSet s) (htr : transverse (b i) s)
    (hrad : ∀ x : E, ∀ a : ℝ, 0 < a → (a • x ∈ s ↔ x ∈ s)) :
    (∫ x in basisInterior b ∩ s, q₀/q x ∂μ) =
      μ.real ((basisFreed b i ∩ hit t (b i)) ∩ s) := by
  rw [law.interior s hs htr hrad (fun y => q₀/y) (measurable_const.div measurable_id),
    law.test s hs htr hrad]
  have he : (fun x => q x * (q₀/q x)) =ᵐ[μ.restrict (basisFreed b i ∩ s)]
      (fun _ => q₀) := by
    have hp := ae_restrict_of_ae_restrict_of_subset
      (Set.inter_subset_left : basisFreed b i ∩ s ⊆ basisFreed b i) law.positive
    filter_upwards [hp] with x hx
    exact mul_div_cancel₀ _ hx.ne'
  rw [integral_congr_ae he, setIntegral_const, smul_eq_mul, mul_comm]

omit [BorelSpace E] in
lemma rel_mass (he : IntegrableOn (rel q₀ q) (basisInterior b) μ) :
    (∫ x in basisInterior b, rel q₀ q x ∂μ) =
      μ.real (basisFreed b i ∩ hit t (b i)) - μ.real (basisInterior b) := by
  have h := law.cancel Set.univ MeasurableSet.univ (by intro x a; simp) (by intro x a ha; simp)
  rw [Set.inter_univ, Set.inter_univ] at h
  have hq : IntegrableOn (fun x => q₀/q x) (basisInterior b) μ := by
    simpa only [IntegrableOn, rel, sub_add_cancel] using
      (show Integrable (fun x => rel q₀ q x + 1) (μ.restrict (basisInterior b)) from
        he.add (integrable_const (1:ℝ)))
  unfold rel
  rw [integral_sub hq (integrable_const _), h, setIntegral_const, smul_eq_mul, mul_one]

theorem miss (hu : ‖b i‖ = 1) (ht : 0 ≤ t) (ht' : t ≤ 1)
    (he : IntegrableOn (rel q₀ q) (basisInterior b) μ) :
    2 * μ.real (basisInterior b \ hit t (b i)) ≤
      (∫ x in basisInterior b, |rel q₀ q x| ∂μ) - ∫ x in basisInterior b, rel q₀ q x ∂μ := by
  let s := late b i t
  have hsm : MeasurableSet s := late_measurable b i t
  have hm := ((open_basisFreed b i).measurableSet.inter (hit_measurable t (b i))).inter hsm
  rw [miss_event b i hu ht ht', measureReal_sdiff (late_subset b i hu ht ht') hm,
    ← law.cancel s hsm (late_transverse b i t) (late_radial b i t)]
  have hq : IntegrableOn (fun x => q₀/q x) (basisInterior b ∩ s) μ := by
    have h := he.mono_set (Set.inter_subset_left : basisInterior b ∩ s ⊆ _)
    simpa only [IntegrableOn, rel, sub_add_cancel] using
      (show Integrable (fun x => rel q₀ q x + 1) (μ.restrict (basisInterior b ∩ s)) from
        h.add (integrable_const (1:ℝ)))
  have hi : IntegrableOn (fun x => |rel q₀ q x| - rel q₀ q x) (basisInterior b) μ :=
    he.abs.sub he
  have hle := setIntegral_mono_set hi (Eventually.of_forall fun x =>
    show 0 ≤ |rel q₀ q x| - rel q₀ q x from sub_nonneg.mpr (le_abs_self _))
    (Eventually.of_forall fun x => show x ∈ basisInterior b ∩ s → x ∈ basisInterior b from
      fun hx => hx.1)
  rw [← integral_sub he.abs he]
  refine le_trans ?_ hle
  have hle' := setIntegral_mono (f := fun x => 2*(1 - q₀/q x))
    (g := fun x => |rel q₀ q x| - rel q₀ q x)
    (((integrable_const (1:ℝ)).sub hq).const_mul 2) (hi.mono_set Set.inter_subset_left)
    (fun x => by unfold rel; linarith only [neg_le_abs (q₀/q x - 1)])
  rw [integral_const_mul, integral_sub (integrable_const _) hq, setIntegral_const,
    smul_eq_mul, mul_one] at hle'
  exact hle'

end AxialLaw

/-! ## Conservation of the signed mass and the missed-fraction quadratic -/

variable [Fintype I]

def rowMass (μ : Measure E) (B : I → Basis (Fin n) ℝ E)
    (f : I → Fin n → E → ℝ) : ℝ :=
  ∑ c, ∑ i, ∫ x in basisInterior (B c), f c i x ∂μ

def rayMean (μ : Measure E) (B : I → Basis (Fin n) ℝ E)
    (f : I → Fin n → E → ℝ) : ℝ := rowMass μ B f / n

def missed (μ : Measure E) (B : I → Basis (Fin n) ℝ E) (t : ℝ) : ℝ :=
  (∑ c, ∑ i, μ.real (basisInterior (B c) \ hit t (B c i))) / n

def delta (ι : Type*) [Fintype ι] (n : ℕ) (q₀ : ℝ) : ℝ := Fintype.card ι * q₀/n - 1

def discrepancy (q₀ : ℝ) (q : I → Fin n → E → ℝ) (c : I) (i : Fin n) :=
  rel q₀ (q c i)

def RowIntegrable (μ : Measure E) (B : I → Basis (Fin n) ℝ E)
    (f : I → Fin n → E → ℝ) : Prop := ∀ c i, IntegrableOn (f c i) (basisInterior (B c)) μ

section Mass

variable [ν.IsAddHaarMeasure]

lemma active_mass (hf : IsCompleteFan B) (hμ : μ ≪ ν) :
    (∑ c, ∑ _ : Fin n, μ.real (basisInterior (B c))) = (n:ℝ) := by
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    ← Finset.mul_sum, hf.interior_sum hμ, mul_one]

/-- No assumption about equal chamber masses. Every link counts once. -/
lemma link_mass [Fintype ι] (hs : SupportedFan v B) (hc : UnitCapCover v r)
    (hinj : Function.Injective v) (hμ : μ ≪ ν) :
    (∑ c, ∑ i, μ.real (basisFreed (B c) i)) = (Fintype.card ι : ℝ) := by
  classical
  have h (c) (i) : ∑ j, (if B c i = v j then μ.real (basisFreed (B c) i) else 0) =
      μ.real (basisFreed (B c) i) := by
    obtain ⟨k, hk⟩ := hs.sites c i
    simp only [← hk, hinj.eq_iff, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  calc
    _ = ∑ j, ∑ c, ∑ i, if B c i = v j then μ.real (basisFreed (B c) i) else 0 := by
      rw [Finset.sum_comm (s := (Finset.univ : Finset ι))]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [Finset.sum_comm (s := (Finset.univ : Finset ι))]
      exact Finset.sum_congr rfl fun i _ => (h c i).symm
    _ = ∑ _ : ι, (1:ℝ) := Finset.sum_congr rfl fun j _ =>
      hs.fan.freed_sum hμ (every_site hs hc j)
    _ = _ := by simp

theorem discrepancy_mean [Fintype ι] (hs : SupportedFan v B) (hc : UnitCapCover v r)
    (hinj : Function.Injective v) (hμ : μ ≪ ν) (hn : 0 < n)
    {t q₀ : ℝ} {q : I → Fin n → E → ℝ}
    (law : ∀ c i, AxialLaw μ (B c) i t q₀ (q c i))
    (he : RowIntegrable μ B (discrepancy q₀ q)) :
    rayMean μ B (discrepancy q₀ q) = delta ι n q₀ := by
  have h (c) (i) : (∫ x in basisInterior (B c), discrepancy q₀ q c i x ∂μ) =
      q₀ * μ.real (basisFreed (B c) i) - μ.real (basisInterior (B c)) := by
    have hm := (law c i).test Set.univ MeasurableSet.univ (by intro x a; simp)
      (by intro x a ha; simp)
    rw [Set.inter_univ, Set.inter_univ] at hm
    exact ((law c i).rel_mass (he c i)).trans (by rw [hm])
  unfold rayMean rowMass delta
  simp only [h, Finset.sum_sub_distrib, ← Finset.mul_sum, active_mass hs.fan hμ,
    link_mass hs hc hinj hμ]
  rw [sub_div, div_self (by positivity : (n:ℝ) ≠ 0), mul_comm]

end Mass

def absolute (f : I → Fin n → E → ℝ) (c : I) (i : Fin n) (x : E) := |f c i x|

theorem missed_le (hs : SupportedFan v B) (hc : UnitCapCover v r)
    {t q₀ : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) {q : I → Fin n → E → ℝ}
    (law : ∀ c i, AxialLaw μ (B c) i t q₀ (q c i))
    (he : RowIntegrable μ B (discrepancy q₀ q)) :
    missed μ B t ≤ (rayMean μ B (absolute (discrepancy q₀ q)) -
      rayMean μ B (discrepancy q₀ q))/2 := by
  have hu (c) (i) : ‖B c i‖ = 1 := by
    obtain ⟨j,hj⟩ := hs.sites c i
    rw [← hj, hc.1]
  rw [le_div_iff₀ (by norm_num), missed, rayMean, rayMean, div_mul_eq_mul_div, ← sub_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  unfold rowMass absolute discrepancy
  rw [mul_comm, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun c _ => ?_
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_le_sum fun i _ => (law c i).miss (hu c i) ht ht' (he c i)

private lemma young {e b : ℝ} (h : e^2 ≤ 2*(1 + max e 0)*b) (a : ℝ) :
    2*a*|e| ≤ 2*b + a^2*(1 + (e + |e|)/2) := by
  have he : (e + |e|)/2 = max e 0 := by
    rcases le_total e 0 with hl | hl
    · rw [max_eq_right hl, abs_of_nonpos hl]; ring
    · rw [max_eq_left hl, abs_of_nonneg hl]; ring
  rw [he]
  apply le_of_mul_le_mul_right _ (show 0 < 1 + max e 0 by positivity)
  linarith only [h, sq_abs e, sq_nonneg (|e| - a*(1+max e 0))]

omit [BorelSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E] in
private lemma young_integral {s : Set E} (hs : MeasurableSet s) {e b : E → ℝ}
    (he : IntegrableOn e s μ) (hb : IntegrableOn b s μ)
    (h : ∀ x ∈ s, (e x)^2 ≤ 2*(1 + max (e x) 0)*b x) (a : ℝ) :
    2*a*(∫ x in s, |e x| ∂μ) ≤ 2*(∫ x in s, b x ∂μ) +
      a^2*(μ.real s + (1/2)*((∫ x in s, e x ∂μ) + ∫ x in s, |e x| ∂μ)) := by
  unfold IntegrableOn at he hb
  have hi : Integrable (fun x => (1/2)*(e x + |e x|)) (μ.restrict s) :=
    (he.add he.abs).const_mul (1/2)
  have hi' : Integrable (fun x => 1 + (1/2)*(e x + |e x|)) (μ.restrict s) :=
    (integrable_const (1:ℝ)).add hi
  have hg : IntegrableOn (fun x => 2*b x + a^2*(1 + (1/2)*(e x + |e x|))) s μ := by
    simpa only [IntegrableOn, Pi.add_apply, Pi.add_def] using
      (hb.const_mul 2).add (hi'.const_mul (a^2))
  have hu := setIntegral_mono_on (he.abs.const_mul (2*a)) hg hs
    (fun x hx => by linarith only [young (h x hx) a])
  rw [integral_const_mul, integral_add (hb.const_mul _) (hi'.const_mul _),
    integral_const_mul, integral_const_mul, integral_add (integrable_const _) hi,
    integral_const_mul, integral_add he he.abs, setIntegral_const, smul_eq_mul, mul_one] at hu
  exact hu

/-- Integrated Cauchy written in dual form. The positive-part intensity is
averaged exactly; no `e²` integrability or uniform loss bound is required. -/
theorem missed_quadratic [ν.IsAddHaarMeasure] (hf : IsCompleteFan B) (hμ : μ ≪ ν)
    (hn : 0 < n) {e b : I → Fin n → E → ℝ} (he : RowIntegrable μ B e)
    (hb : RowIntegrable μ B b)
    (h : ∀ c i, ∀ x ∈ basisInterior (B c), (e c i x)^2 ≤ 2*(1 + max (e c i x) 0)*b c i x) :
    (rayMean μ B (absolute e))^2 ≤
      2*rayMean μ B b * (1 + (rayMean μ B e + rayMean μ B (absolute e))/2) := by
  let D := (n:ℝ) + (1/2)*(rowMass μ B e + rowMass μ B (absolute e))
  have hD : 0 < D := by
    have hpos : 0 ≤ rowMass μ B e + rowMass μ B (absolute e) := by
      rw [rowMass, rowMass, ← Finset.sum_add_distrib]
      refine Finset.sum_nonneg fun c _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_nonneg fun i _ => ?_
      unfold absolute
      rw [← integral_add (he c i) (he c i).abs]
      exact integral_nonneg fun x => by
        change 0 ≤ e c i x + |e c i x|
        linarith only [neg_le_abs (e c i x)]
    unfold D
    positivity
  have hy (a : ℝ) :
      2*a*rowMass μ B (absolute e) ≤ 2*rowMass μ B b + a^2*D := by
    have hu := Finset.sum_le_sum (s := Finset.univ) fun c _ =>
      Finset.sum_le_sum (s := Finset.univ) fun i _ =>
        young_integral (open_basisInterior _).measurableSet (he c i) (hb c i) (h c i) a
    simp only [← Finset.mul_sum, Finset.sum_add_distrib, active_mass hf hμ] at hu
    exact hu
  have hraw : rowMass μ B (absolute e)^2 ≤ 2*rowMass μ B b*D := by
    have hu := hy (rowMass μ B (absolute e)/D)
    field_simp at hu
    linarith only [hu]
  unfold rayMean
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  unfold D at hraw
  field_simp
  linarith only [hraw]

/-! ## The cap frame for the original list of sites -/

section Frames

open Matrix

variable [Fintype ι]

def pattern (v : ι → E) (t : ℝ) (x : E) : Finset ι :=
  Finset.univ.filter fun j => t*‖x‖ ≤ ⟪v j,x⟫

lemma pattern_measurable (v : ι → E) (t : ℝ) (s : Finset ι) :
    MeasurableSet {x | pattern v t x = s} := by
  simp only [Finset.ext_iff, Set.ofPred_forall]
  apply MeasurableSet.iInter
  intro i
  by_cases hi : i ∈ s
  · simpa [pattern, hi, hit] using hit_measurable t (v i)
  · simpa [pattern, hi, hit, Set.compl_ofPred] using (hit_measurable t (v i)).compl

open scoped Classical in
lemma pattern_integrable (v : ι → E) (t : ℝ) (f : Finset ι → ℝ) :
    Integrable (fun x => f (pattern v t x)) μ := by
  have he : (fun x => f (pattern v t x)) = fun x =>
      ∑ s : Finset ι, {y | pattern v t y = s}.indicator (fun _ => f s) x := by
    funext x
    simp [Set.indicator]
  rw [he]
  exact integrable_finsetSum _ fun s _ =>
    (integrable_const _).indicator (pattern_measurable v t s)

open scoped Classical in
def selected (o : OrthonormalBasis (Fin n) ℝ E) (v : ι → E) (s : Finset ι) :
    Matrix (Fin n) ι ℝ := Matrix.of fun i j => if j ∈ s then ⟪o i,v j⟫ else 0

def capDeficit (o : OrthonormalBasis (Fin n) ℝ E) (v : ι → E) (d : ℝ)
    (s : Finset ι) : ℝ :=
  shortfall (Matrix.isHermitian_mul_conjTranspose_self (selected o v s)) d / n

def expectedFrame (μ : Measure E) (o : OrthonormalBasis (Fin n) ℝ E) (v : ι → E)
    (d t : ℝ) : ℝ := ∫ x, capDeficit o v d (pattern v t x) ∂μ

open scoped Classical in
omit [BorelSpace E] [MeasurableSpace E] in
lemma selected_gram (o : OrthonormalBasis (Fin n) ℝ E) (v : ι → E)
    (s : Finset ι) (i j : Fin n) :
    (selected o v s * (selected o v s)ᴴ) i j = ∑ k ∈ s, ⟪o i,v k⟫ * ⟪o j,v k⟫ := by
  simp [Matrix.mul_apply, selected, ite_mul, mul_ite]

omit [BorelSpace E] [MeasurableSpace E] in
lemma active_gram (o : OrthonormalBasis (Fin n) ℝ E) (C : Chamber (Fin n) E)
    (s : Finset (Fin n)) (i j : Fin n) :
    ((C.columns o * keep s) * (C.columns o * keep s)ᴴ) i j =
      ∑ k ∈ s, ⟪o i,C.v k⟫ * ⟪o j,C.v k⟫ := by
  rw [Matrix.mul_apply]
  simp [Matrix.conjTranspose_apply, keep, Matrix.mul_diagonal, Chamber.columns, ite_mul, mul_ite]

omit [BorelSpace E] [MeasurableSpace E] in
/-- For each actual hit pattern the cap frame splits into surviving basis
sites and additional columns. Repeated labels on different cones do not
duplicate any column on the selected cone. -/
theorem pointwise_frame [NeZero n] (o : OrthonormalBasis (Fin n) ℝ E)
    (C : Chamber (Fin n) E) (hsite : ∀ i, C.v i ∈ Set.range v)
    (hinj : Function.Injective C.v) {k₀ : ℝ} (hk₀ : 1 < k₀) (hk : k₀*C.d ≤ n*C.k)
    (t : ℝ) (x : E) :
    capDeficit o v C.d (pattern v t x) ≤
      ((n:ℝ) - (pattern C.v t x).card)/n + C.t/2 + (1/2 + 1/(k₀-1))*C.x := by
  classical
  choose f hf using hsite
  have hfinj : Function.Injective f := fun i j h => hinj (by rw [← hf, ← hf, h])
  let S := pattern v t x
  let A := pattern C.v t x
  have hsub : A.image f ⊆ S := by
    intro j hj
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hj
    simpa [A, S, pattern, hf] using hi
  let Z := selected o v (S \ A.image f)
  have hmat : C.tested o A Z = selected o v S * (selected o v S)ᴴ := by
    ext i j
    rw [Chamber.tested, Matrix.add_apply, active_gram, selected_gram]
    rw [selected_gram, add_comm]
    have he := Finset.sum_sdiff (f := fun k => ⟪o i,v k⟫ * ⟪o j,v k⟫) hsub
    rw [Finset.sum_image hfinj.injOn] at he
    simpa only [hf] using he
  have hev := ((C.tested_hermitian o A Z).eigenvalues_eq_eigenvalues_iff
    (Matrix.isHermitian_mul_conjTranspose_self (selected o v S))).mpr
      (congrArg Matrix.charpoly hmat)
  have hk' : k₀*C.d ≤ (Fintype.card (Fin n):ℝ)*C.k := by simpa using hk
  have hp := C.frame_penalty hk₀ hk' o A Z
  unfold Chamber.frame shortfall at hp
  rw [hev, Fintype.card_fin] at hp
  exact hp

def lost (b : Basis (Fin n) ℝ E) (t : ℝ) (x : E) : ℝ :=
  ∑ i, (hit t (b i))ᶜ.indicator (fun _ => (1:ℝ)) x

omit [BorelSpace E] [MeasurableSpace E] in
lemma lost_count (b : Basis (Fin n) ℝ E) (t : ℝ) (x : E) :
    lost b t x = (n:ℝ) - (pattern b t x).card := by
  classical
  let P := fun i => t*‖x‖ ≤ ⟪b i,x⟫
  have h := Finset.card_filter_add_card_filter_not (s := Finset.univ) P
  rw [Finset.card_univ, Fintype.card_fin] at h
  have hl : lost b t x = ((Finset.univ.filter (fun i => ¬ P i)).card : ℝ) := by
    simp [lost, hit, P, Set.indicator]
  rw [hl, eq_sub_iff_add_eq, add_comm]
  exact_mod_cast h

lemma lost_integrable (b : Basis (Fin n) ℝ E) (t : ℝ) : Integrable (lost b t) μ :=
  integrable_finsetSum _ fun _ _ => (integrable_const _).indicator (hit_measurable _ _).compl

lemma lost_integral (b : Basis (Fin n) ℝ E) (t : ℝ) :
    ∫ x in basisInterior b, lost b t x ∂μ =
      ∑ i, μ.real (basisInterior b \ hit t (b i)) := by
  unfold lost
  rw [integral_finsetSum _ (fun i _ => (integrable_const _).indicator (hit_measurable t (b i)).compl)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [setIntegral_indicator (hit_measurable t (b i)).compl, setIntegral_const, smul_eq_mul, mul_one]
  rfl

omit [IsProbabilityMeasure μ] in
lemma partition_integral [ν.IsAddHaarMeasure] (hf : IsCompleteFan B) (hμ : μ ≪ ν)
    {f : E → ℝ} (h : Integrable f μ) :
    (∫ x, f x ∂μ) = ∑ c, ∫ x in basisInterior (B c), f x ∂μ := by
  have hi (c) := (open_basisInterior (B c)).measurableSet
  calc
    _ = ∫ x, ∑ c, (basisInterior (B c)).indicator f x ∂μ := by
      apply integral_congr_ae
      filter_upwards [hf.interior_partition hμ] with x hx
      obtain ⟨c,hc,hunique⟩ := hx
      rw [Finset.sum_eq_single c]
      · exact (Set.indicator_of_mem hc f).symm
      · exact fun d _ hd => Set.indicator_of_notMem (fun he => hd (hunique d he)) _
      · simp
    _ = _ := by
      rw [integral_finsetSum _ (fun c _ => h.indicator (hi c))]
      exact Finset.sum_congr rfl fun c _ => integral_indicator (hi c)

def weights (μ : Measure E) (B : I → Basis (Fin n) ℝ E) (c : I) : ℝ :=
  μ.real (basisInterior (B c))

/-- Upper frame bound with the true angular probabilities and the original
list of cap sites. No assumed spectral or pointwise frame inequality. -/
theorem expected_penalty [NeZero n] [ν.IsAddHaarMeasure] (hs : SupportedFan v B)
    (hμ : μ ≪ ν) (o : OrthonormalBasis (Fin n) ℝ E)
    (F : I → Chamber (Fin n) E) {k₀ d : ℝ} (hk₀ : 1 < k₀)
    (hv : ∀ c, (F c).v = B c) (hd : ∀ c, (F c).d = d)
    (hk : ∀ c, k₀*(F c).d ≤ n*(F c).k) (t : ℝ) :
    expectedFrame μ o v d t ≤ missed μ B t + nuclear F (weights μ B)/2 +
      (1/2 + 1/(k₀-1))*signed F (weights μ B) := by
  have hi := pattern_integrable (μ := μ) v t (capDeficit o v d)
  rw [expectedFrame, partition_integral hs.fan hμ hi, missed, nuclear, signed,
    div_eq_mul_inv, div_eq_mul_inv, Finset.sum_mul, Finset.sum_mul, Finset.mul_sum,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun c _ => ?_
  let a := (F c).t/2 + (1/2 + 1/(k₀-1))*(F c).x
  have hl := (lost_integrable (μ := μ) (B c) t).integrableOn (s := basisInterior (B c))
  have hu : Integrable (fun x => (n:ℝ)⁻¹ * lost (B c) t x + a)
      (μ.restrict (basisInterior (B c))) := (hl.const_mul _).add (integrable_const _)
  have hh : ∀ i, (F c).v i ∈ Set.range v := by rw [hv c]; exact hs.sites c
  have hinj : Function.Injective (F c).v := by rw [hv c]; exact (B c).injective
  have hpoint (x : E) : capDeficit o v d (pattern v t x) ≤ (n:ℝ)⁻¹ * lost (B c) t x + a := by
    have h := pointwise_frame o (F c) hh hinj hk₀ (hk c) t x
    rw [hd c, hv c, ← lost_count, div_eq_inv_mul, add_assoc] at h
    exact h
  have h := integral_mono hi.integrableOn hu hpoint
  rw [integral_add (hl.const_mul _) (integrable_const _), integral_const_mul,
    lost_integral, setIntegral_const, smul_eq_mul] at h
  unfold a at h
  unfold weights
  linarith only [h]

end Frames

/-! ## The joint cone budget

The coordinate means are with respect to one cone, rather than the whole
sphere. The product and tangent inequalities are needed separately on
each coordinate. No assumption on their covariance is made. -/

section Geometry

omit [MeasurableSpace E] [BorelSpace E]

def centroid (C : Chamber (Fin n) E) (l : Fin n → ℝ) : E := ∑ i, l i • C.v i

def axialMean (C : Chamber (Fin n) E) (l : Fin n → ℝ) (i : Fin n) : ℝ :=
  ⟪C.v i, centroid C l⟫

def defect (C : Chamber (Fin n) E) (l : Fin n → ℝ) (H L : ℝ) : ℝ :=
  ‖centroid C l‖^2 - 2*H*(∑ i, l i) + n*H*L

lemma mean_product (C : Chamber (Fin n) E) (l : Fin n → ℝ) :
    ∑ i, axialMean C l i * l i = ‖centroid C l‖^2 := by
  calc
    _ = ⟪∑ i, l i • C.v i, centroid C l⟫ := by
      rw [sum_inner]
      exact Finset.sum_congr rfl fun i _ => by rw [real_inner_smul_left, axialMean, mul_comm]
    _ = _ := real_inner_self_eq_norm_sq _

def planePart (C : Chamber (Fin n) E) (l : Fin n → ℝ) : E :=
  centroid C l - (C.h * ∑ i, l i) • C.normal

lemma planePart_sq (C : Chamber (Fin n) E) (l : Fin n → ℝ) :
    ‖planePart C l‖^2 = ‖centroid C l‖^2 - C.h^2*(∑ i, l i)^2 := by
  have h : ⟪C.normal, centroid C l⟫ = C.h * ∑ i, l i := by
    simp only [centroid, inner_sum, real_inner_smul_right, C.height, ← Finset.sum_mul]
    ring
  rw [planePart, norm_sub_sq_real, real_inner_smul_right, real_inner_comm, h, norm_smul,
    C.norm_normal, Real.norm_eq_abs, mul_one, sq_abs]
  ring

theorem planePart_le (C : Chamber (Fin n) E) (l : Fin n → ℝ) {H L : ℝ}
    (hk : 0 ≤ C.k) (hroot : H = n*C.k*L) :
    ‖planePart C l‖^2 ≤ defect C l H L := by
  rw [planePart_sq, defect, hroot]
  linarith only [mul_le_mul_of_nonneg_right C.support (sq_nonneg (∑ i, l i)),
    mul_nonneg hk (sq_nonneg ((∑ i, l i) - n*L))]

lemma defect_nonneg (C : Chamber (Fin n) E) (l : Fin n → ℝ) {H L : ℝ}
    (hk : 0 ≤ C.k) (hroot : H = n*C.k*L) : 0 ≤ defect C l H L :=
  (sq_nonneg _).trans (planePart_le C l hk hroot)

/-- A cone's excess squared height is paid for by its defect. -/
lemma height_excess [NeZero n] (C : Chamber (Fin n) E) (l : Fin n → ℝ) {H L : ℝ}
    (hk : 0 < C.k) (hroot : H = n*C.k*L) :
    (C.h^2-C.k)*H^2 ≤ C.k*defect C l H L := by
  have hh : C.h^2 ≤ 1 := by
    have h := norm_inner_le_norm (𝕜 := ℝ) C.normal (C.v 0)
    rw [C.height, C.norm_normal, C.unit, Real.norm_eq_abs, mul_one] at h
    linarith only [(sq_le_sq₀ (abs_nonneg _) zero_le_one).mpr h, sq_abs C.h]
  have h₁ : (C.h^2-C.k)*H^2 ≤ C.k*C.h^2*defect C l H L := by
    have he : C.k*(n*H*L) = H^2 := by rw [hroot]; ring
    have hnorm : C.h^2*(∑ i, l i)^2 ≤ ‖centroid C l‖^2 := by
      linarith only [planePart_sq C l, sq_nonneg ‖planePart C l‖]
    unfold defect
    linarith only [mul_le_mul_of_nonneg_left hnorm (mul_nonneg hk.le (sq_nonneg C.h)),
      mul_nonneg hk.le (sq_nonneg (C.h^2*(∑ i, l i) - H)),
      congrArg (fun z : ℝ => z*C.h^2) he]
  exact h₁.trans (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hk.le hh)
    (defect_nonneg C l hk.le hroot))

private lemma cross_budget {H L u l e b C w θ slope : ℝ}
    (hH : 0 < H) (hL : 0 < L) (hC : 0 ≤ C) (hw : 0 ≤ w)
    (hθ : 0 ≤ θ) (hs : 0 ≤ slope) (hb : 0 ≤ b)
    (hproduct : u*l ≤ (1+θ)*H*L)
    (htan : 0 ≤ l-L + slope*(u-H))
    (hcharge : w*C*H*(l-L + slope*(u-H)) ≤ b)
    (hid : b = e + w*C*(H*l - L*u)) :
    (1-θ)*b + w*C*(u*l - 2*H*l + H*L) ≤ e := by
  have hwC := mul_nonneg hw hC
  suffices w*C*((u-H)*(l-L)) ≤ θ*b by linarith only [this, hid]
  rcases le_total u H with hu | hu
  · have hl : 0 ≤ l-L := by
      linarith only [htan, mul_nonpos_of_nonneg_of_nonpos hs (sub_nonpos.mpr hu)]
    exact le_trans (mul_nonpos_of_nonneg_of_nonpos hwC
      (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hu) hl)) (mul_nonneg hθ hb)
  rcases le_total l L with hl | hl
  · exact le_trans (mul_nonpos_of_nonneg_of_nonpos hwC
      (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hu) (sub_nonpos.mpr hl))) (mul_nonneg hθ hb)
  have hu' : u-H ≤ θ*H := by
    apply le_of_mul_le_mul_right _ hL
    linarith only [hproduct, mul_le_mul_of_nonneg_left hl (hH.le.trans hu)]
  have h₁ := mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right hu' (sub_nonneg.mpr hl)) hwC
  have h₂ := mul_le_mul_of_nonneg_left hcharge hθ
  linarith only [h₁, h₂, mul_nonneg (mul_nonneg (mul_nonneg hθ hwC) hH.le)
    (mul_nonneg hs (sub_nonneg.mpr hu))]

lemma cone_budget (C : Chamber (Fin n) E) (l e b : Fin n → ℝ)
    {H L A w θ slope : ℝ} (hH : 0 < H) (hL : 0 < L) (hA : 0 ≤ A)
    (hw : 0 ≤ w) (hθ : 0 ≤ θ) (hs : 0 ≤ slope)
    (hb : ∀ i, 0 ≤ b i)
    (hproduct : ∀ i, axialMean C l i * l i ≤ (1+θ)*H*L)
    (htan : ∀ i, 0 ≤ l i-L + slope*(axialMean C l i-H))
    (hcharge : ∀ i, w*A*H*(l i-L + slope*(axialMean C l i-H)) ≤ b i)
    (hid : ∀ i, b i = e i + w*A*(H*l i - L*axialMean C l i)) :
    (1-θ)*(∑ i, b i) + A*(w*defect C l H L) ≤ ∑ i, e i := by
  have he := Finset.sum_le_sum (s := Finset.univ) fun i _ =>
    cross_budget hH hL hA hw hθ hs (hb i) (hproduct i) (htan i) (hcharge i) (hid i)
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mean_product] at he
  unfold defect
  linarith only [he]

def relativeMeanError (l : Fin n → ℝ) (L : ℝ) : ℝ :=
  (∑ i, |1 - l i/L|)/n

lemma off_axis [NeZero n] (C : Chamber (Fin n) E) (l : Fin n → ℝ) {H L : ℝ}
    (hk : 0 ≤ C.k) (hroot : H = n*C.k*L) (hL : 0 < L) :
    ‖C.mean - C.h • C.normal‖ / √C.d ≤
      √(defect C l H L)/((n:ℝ)*L*√C.d) + relativeMeanError l L := by
  have hn : (0:ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne _))
  have hd := Real.sqrt_pos_of_pos C.hd
  let u (i : Fin n) := C.v i - C.h • C.normal
  have hu (i) : ‖u i‖ ≤ √C.d := by
    apply Real.le_sqrt_of_sq_le
    rw [show u i = _ from rfl, C.normal_residual _ (C.height i), C.unit]
    have hs := C.scale
    rw [Fintype.card_fin] at hs
    linarith only [C.support, hs, mul_nonneg (by positivity : 0 ≤ (n:ℝ)⁻¹) C.hd.le]
  have h₁ : ∑ i, u i = (n:ℝ) • (C.mean - C.h • C.normal) := by
    simp only [u, Chamber.mean, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, smul_sub, smul_smul, mul_inv_cancel₀ hn.ne', one_smul]
    rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
  have h₂ : ∑ i, l i • u i = planePart C l := by
    simp only [u, smul_sub, smul_smul, Finset.sum_sub_distrib, ← Finset.sum_smul,
      ← Finset.sum_mul, planePart, centroid, mul_comm C.h]
  have h₃ : (n:ℝ) • (C.mean - C.h • C.normal) =
      (∑ i, (1 - l i/L) • u i) + L⁻¹ • planePart C l := by
    rw [← h₁, ← h₂, Finset.smul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [smul_smul, ← add_smul, show 1-l i/L + L⁻¹*l i = 1 by ring, one_smul]
  have h₄ : ‖∑ i, (1 - l i/L) • u i‖ ≤ (∑ i, |1 - l i/L|)*√C.d := by
    refine (norm_sum_le _ _).trans ?_
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (hu i) (abs_nonneg _)
  have h₅ := Real.le_sqrt_of_sq_le (planePart_le C l hk hroot)
  have h₆ := norm_add_le (∑ i, (1 - l i/L) • u i) (L⁻¹ • planePart C l)
  rw [← h₃, norm_smul, Real.norm_eq_abs, abs_of_pos hn, norm_smul, Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr hL)] at h₆
  have h₇ := h₆.trans (add_le_add h₄ (mul_le_mul_of_nonneg_left h₅ (by positivity)))
  rw [relativeMeanError]
  have h₈ := mul_le_mul_of_nonneg_left h₇ hL.le
  rw [mul_add, ← mul_assoc L L⁻¹, mul_inv_cancel₀ hL.ne'] at h₈
  generalize (∑ i, |1 - l i/L|) = z at h₈ ⊢
  field_simp
  linarith only [h₈]

/-- Per-chamber signed trace bound before the use of Minkowski. -/
theorem trace_cone [NeZero n] (C : Chamber (Fin n) E) (l : Fin n → ℝ)
    {H L A c z : ℝ} (hk : 0 < C.k) (hroot : H = n*C.k*L) (hL : 0 < L)
    (hA : 0 < A) (hc : 0 ≤ c) (hdev : relativeMeanError l L ≤ c*√z) :
    C.x ≤ (1/(C.d*A*H*L)) * (A*defect C l H L/n) +
      (√((C.k/(C.d*A*H*L)) * (A*defect C l H L/n)) + c*√z)^2 := by
  have hn : (0:ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne _))
  have hd := C.hd
  have hH : 0 < H := hroot ▸ mul_pos (mul_pos hn hk) hL
  have h₁ : (C.h^2-C.k)/C.d ≤ 1/(C.d*A*H*L)*(A*defect C l H L/n) := by
    have h := height_excess C l hk hroot
    have he : H^2 = C.k*(H*L*n) := by rw [hroot]; ring
    rw [he] at h
    have h' : (C.h^2-C.k)*(H*L*n) ≤ defect C l H L := by
      apply le_of_mul_le_mul_left _ hk
      linarith only [h]
    field_simp
    linarith only [h']
  have h₂ : √(defect C l H L)/((n:ℝ)*L*√C.d) ≤
      √((C.k/(C.d*A*H*L)) * (A*defect C l H L/n)) := by
    apply Real.le_sqrt_of_sq_le
    rw [div_pow, Real.sq_sqrt (defect_nonneg C l hk.le hroot), mul_pow, Real.sq_sqrt hd.le]
    field_simp
    rw [hroot]
    apply le_of_eq
    ring
  have h₃ := (off_axis C l hk.le hroot hL).trans (add_le_add h₂ hdev)
  have hsq := (sq_le_sq₀ (by positivity) (by positivity)).mpr h₃
  rw [div_pow, C.normal_residual C.mean C.mean_height, Real.sq_sqrt hd.le] at hsq
  refine le_trans ?_ (add_le_add h₁ hsq)
  unfold Chamber.x
  apply le_of_eq
  ring

end Geometry

def rawRow (μ : Measure E) (B : I → Basis (Fin n) ℝ E)
    (f : I → Fin n → E → ℝ) (c : I) (i : Fin n) : ℝ :=
  ∫ x in basisInterior (B c), f c i x ∂μ

def scaledDefect (μ : Measure E) (B : I → Basis (Fin n) ℝ E) (F : I → Chamber (Fin n) E)
    (l : I → Fin n → ℝ) (H L A : ℝ) : ℝ :=
  A * (∑ c, weights μ B c * defect (F c) (l c) H L) / n

/-- Product, slope, and two tangent remainder estimates yield the *joint*
budget. Here `θ = 1 - 1/β`. Neither discrepancy nor the loss is normalized
separately within a chamber of zero mass. -/
theorem joint_budget [Fintype ι] [ν.IsAddHaarMeasure]
    (hs : SupportedFan v B) (hc : UnitCapCover v r) (hinj : Function.Injective v)
    (hμ : μ ≪ ν) (hn : 0 < n) {t q₀ : ℝ} {q b : I → Fin n → E → ℝ}
    (law : ∀ c i, AxialLaw μ (B c) i t q₀ (q c i))
    (he : RowIntegrable μ B (discrepancy q₀ q))
    (F : I → Chamber (Fin n) E) (l : I → Fin n → ℝ)
    {H L A θ slope : ℝ} (hH : 0 < H) (hL : 0 < L) (hA : 0 ≤ A)
    (hθ : 0 ≤ θ) (hslope : 0 ≤ slope)
    (hb : ∀ c i, 0 ≤ rawRow μ B b c i)
    (hproduct : ∀ c i, axialMean (F c) (l c) i * l c i ≤ (1+θ)*H*L)
    (htan : ∀ c i, 0 ≤ l c i-L + slope*(axialMean (F c) (l c) i-H))
    (hcharge : ∀ c i, weights μ B c*A*H*(l c i-L + slope*(axialMean (F c) (l c) i-H)) ≤
      rawRow μ B b c i)
    (hid : ∀ c i, rawRow μ B b c i = rawRow μ B (discrepancy q₀ q) c i +
      weights μ B c*A*(H*l c i - L*axialMean (F c) (l c) i)) :
    (1-θ)*rayMean μ B b + scaledDefect μ B F l H L A ≤ delta ι n q₀ := by
  have h := Finset.sum_le_sum (s := Finset.univ) fun c _ =>
    cone_budget (F c) (l c) (rawRow μ B (discrepancy q₀ q) c) (rawRow μ B b c)
      hH hL hA measureReal_nonneg hθ hslope (hb c) (hproduct c) (htan c) (hcharge c) (hid c)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at h
  rw [← discrepancy_mean hs hc hinj hμ hn law he, rayMean, rayMean, scaledDefect,
    ← mul_div_assoc, ← add_div]
  exact div_le_div_of_nonneg_right h (by positivity)

private lemma weighted_minkowski (w X Y : I → ℝ) {c : ℝ}
    (hw : ∀ i, 0 ≤ w i) (hX : ∀ i, 0 ≤ X i) (hY : ∀ i, 0 ≤ Y i) (hc : 0 ≤ c) :
    (∑ i, w i * (√(X i) + c*√(Y i))^2) ≤
      (√(∑ i, w i*X i) + c*√(∑ i, w i*Y i))^2 := by
  have hx (i) := mul_nonneg (hw i) (hX i)
  have hy (i) := mul_nonneg (hw i) (hY i)
  have hcs := Real.sum_sqrt_mul_sqrt_le Finset.univ hx hy
  have h (i) : w i*(√(X i) + c*√(Y i))^2 = w i*X i + c^2*(w i*Y i) +
      2*c*(√(w i*X i)*√(w i*Y i)) := by
    rw [Real.sqrt_mul (hw i), Real.sqrt_mul (hw i), add_sq, mul_pow,
      Real.sq_sqrt (hX i), Real.sq_sqrt (hY i)]
    linarith only [congrArg (fun v : ℝ => v*c*√(X i)*√(Y i)) (Real.sq_sqrt (hw i))]
  simp only [h, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [add_sq, mul_pow, Real.sq_sqrt (Finset.sum_nonneg fun i _ => hx i),
    Real.sq_sqrt (Finset.sum_nonneg fun i _ => hy i)]
  linarith only [mul_le_mul_of_nonneg_left hcs (show 0 ≤ 2*c by positivity)]

omit [BorelSpace E] [IsProbabilityMeasure μ] in
/-- Minkowski step with constants `a,b` bounding `1/(d A H L)` and
`(K/n)/(d A H L)` respectively. The symbol `A` here denotes the loss
multiplier `C` in the manuscript. -/
theorem signed_trace [NeZero n] (F : I → Chamber (Fin n) E) (l : I → Fin n → ℝ)
    (z : I → ℝ) {H L A a b c : ℝ} (hL : 0 < L) (hA : 0 < A)
    (hk : ∀ i, 0 < (F i).k) (hroot : ∀ i, H = n*(F i).k*L)
    (ha : ∀ i, 1/((F i).d*A*H*L) ≤ a)
    (hb : ∀ i, (F i).k/((F i).d*A*H*L) ≤ b) (hb₀ : 0 ≤ b)
    (hc : 0 ≤ c) (hz : ∀ i, 0 ≤ z i)
    (hdev : ∀ i, relativeMeanError (l i) L ≤ c*√(z i)) :
    signed F (weights μ B) ≤ a * scaledDefect μ B F l H L A +
      (√(b*scaledDefect μ B F l H L A) + c*√(∑ i, weights μ B i*z i))^2 := by
  let D := fun i => A*defect (F i) (l i) H L/n
  let w := weights μ B
  have hD (i) : 0 ≤ D i := div_nonneg (mul_nonneg hA.le
    (defect_nonneg (F i) (l i) (hk i).le (hroot i))) (by positivity)
  have hw (i) : 0 ≤ w i := measureReal_nonneg
  have h (i) : (F i).x ≤ a*D i + (√(b*D i) + c*√(z i))^2 := by
    refine (trace_cone (F i) (l i) (hk i) (hroot i) hL hA hc (hdev i)).trans ?_
    refine add_le_add (mul_le_mul_of_nonneg_right (ha i) (hD i)) ?_
    exact (sq_le_sq₀ (by positivity) (by positivity)).mpr (add_le_add
      (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right (hb i) (hD i))) (le_refl _))
  have hmean : (∑ i, w i*D i) = scaledDefect μ B F l H L A := by
    rw [scaledDefect, div_eq_mul_inv, Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ => by unfold D w; ring
  have hmul (a : ℝ) : ∑ i, w i*(a*D i) = a*scaledDefect μ B F l H L A := by
    rw [← hmean, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _
  refine (Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h i) (hw i)).trans ?_
  simp only [mul_add (w _), Finset.sum_add_distrib, hmul]
  have hm := weighted_minkowski w (fun i => b*D i) z hw
    (fun i => mul_nonneg hb₀ (hD i)) hz hc
  rw [hmul] at hm
  exact add_le_add (le_refl _) hm

/-- The global expected deficit, in the two regimes simultaneously. The
last two consequences solve the quadratic exactly or use the coarser
large-dimensional bound. -/
theorem frame_upper [NeZero n] [Fintype ι] [ν.IsAddHaarMeasure]
    (hs : SupportedFan v B) (hc : UnitCapCover v r) (hinj : Function.Injective v)
    (hμ : μ ≪ ν) (o : OrthonormalBasis (Fin n) ℝ E)
    (F : I → Chamber (Fin n) E) {k₀ d : ℝ} (hk₀ : 1 < k₀)
    (hv : ∀ c, (F c).v = B c) (hd : ∀ c, (F c).d = d)
    (hk : ∀ c, k₀*(F c).d ≤ n*(F c).k)
    {t q₀ : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) {q b : I → Fin n → E → ℝ}
    (law : ∀ c i, AxialLaw μ (B c) i t q₀ (q c i))
    (he : RowIntegrable μ B (discrepancy q₀ q)) (hb : RowIntegrable μ B b)
    (h : ∀ c i, ∀ x ∈ basisInterior (B c), (discrepancy q₀ q c i x)^2 ≤
      2*(1+max (discrepancy q₀ q c i x) 0)*b c i x)
    {δ₀ μ₀ : ℝ} (hδ : 0 ≤ delta ι n q₀) (hδ' : delta ι n q₀ ≤ δ₀)
    (hl : 0 ≤ rayMean μ B b) (hu : rayMean μ B b ≤ μ₀) :
    let U := expectedFrame μ o v d t + delta ι n q₀/2 - nuclear F (weights μ B)/2 -
      (1/2 + 1/(k₀-1))*signed F (weights μ B)
    U ≤ SignedScore.missed μ₀ δ₀ ∧ (δ₀ ≤ 0.0015 → μ₀ ≤ 0.0015 → U ≤ 0.72*√μ₀) := by
  have hn : 0 < n := Nat.pos_of_ne_zero (NeZero.ne _)
  have hmean := discrepancy_mean hs hc hinj hμ hn law he
  have hm := missed_le hs hc ht ht' law he
  have hq := missed_quadratic hs.fan hμ hn he hb h
  rw [hmean] at hm hq
  have hab : 0 ≤ rayMean μ B (absolute (discrepancy q₀ q)) := by
    exact div_nonneg (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
      integral_nonneg fun _ => abs_nonneg _) (by positivity)
  have hframe := expected_penalty hs hμ o F hk₀ hv hd hk t
  dsimp only
  constructor
  · linarith only [hframe, hm, SignedScore.missed_bound hl hu hδ hδ' hab hq]
  intro hd' hu'
  linarith only [hframe, hm, SignedScore.missed_large_bound hl hu hu' hδ (hδ'.trans hd') hab hq]

/-! ## First moment control used by the signed trace bound -/

/-- For opposite movements of `u = L(x)/L₀ - 1` and `v = H(x)/H₀ - 1`,
linearize the square root estimate at an arbitrary `y ≥ 0`. -/
theorem exit_deviation {e u v b A y : ℝ} (hA : 0 < A) (hy : 0 ≤ y)
    (hu : -1 ≤ u) (hb : b = e + A*(u-v))
    (hs : (0 ≤ u ∧ e ≤ 0 ∧ v ≤ 0) ∨ (u ≤ 0 ∧ 0 ≤ e ∧ 0 ≤ v))
    (hq : e^2 ≤ 2*(1+max e 0)*b) :
    2*y*A*|u| ≤ (2*y + 2*(1+A))*b + y^2 := by
  have hpos : 0 < 2*(1+max e 0) := by positivity
  have hn := nonneg_of_mul_nonneg_right ((sq_nonneg e).trans hq) hpos
  rcases hs with ⟨hu', he, hv⟩ | ⟨hu', he, hv⟩
  · rw [max_eq_right he] at hq
    have h₁ : A*|u| ≤ b-e := by
      rw [abs_of_nonneg hu']
      linarith only [hb, mul_nonpos_of_nonneg_of_nonpos hA.le hv]
    linarith only [hq, mul_le_mul_of_nonneg_left h₁ hy, sq_nonneg (e+y), mul_nonneg hA.le hn]
  · rw [max_eq_left he] at hq
    let a := A*|u|
    have ha : 0 ≤ a := by unfold a; positivity
    have ha' : a ≤ A := mul_le_of_le_one_right hA.le (abs_le.mpr ⟨hu, by linarith⟩)
    have hai : a ≤ e := by
      unfold a
      rw [abs_of_nonpos hu']
      linarith only [hb, hn, mul_nonneg hA.le hv]
    have h₂ : a^2 ≤ 2*(1+A)*b := by
      apply le_of_mul_le_mul_right _ (show 0 < 1+e by positivity)
      linarith only [mul_nonneg (sub_nonneg.mpr hai)
        (show 0 ≤ e+a+e*a by positivity),
        mul_le_mul_of_nonneg_right hq (show 0 ≤ 1+a by positivity),
        mul_nonneg (sub_nonneg.mpr ha') (show 0 ≤ (1+e)*b by positivity)]
    change 2*y*A*|u| ≤ _
    linarith only [show (A*|u|)^2 ≤ _ from h₂, mul_nonneg hy hn, sq_nonneg (A*|u|-y)]

/-- Solve the first moment quadratic, using the elementary cap on the
mean error rather than assuming the cone budget small. -/
theorem mean_error_cut {A z D d c : ℝ} (hA : 0 < A) (hz : 0 ≤ z)
    (hc : 0 ≤ c) (hd : D ≤ d)
    (hroot : c * √(2*(1+A)) + d ≤ A*c^2)
    (h : ∀ y : ℝ, 0 ≤ y → 2*y*A*D ≤ (2*y + 2*(1+A))*z + y^2) :
    D ≤ c*√z := by
  by_contra! hn
  have ht : 0 ≤ A*c - √(2*(1+A)) := by
    by_contra! hlt
    linarith only [hroot, hd, hn, mul_nonneg hc (Real.sqrt_nonneg z),
      mul_nonpos_of_nonneg_of_nonpos hc hlt.le]
  have hlt : √z < A*c - √(2*(1+A)) := by
    by_contra! hle
    linarith only [hroot, hd, hn, mul_le_mul_of_nonneg_left hle hc]
  have hu : A*D-z ≤ √(2*(1+A))*√z := by
    rcases le_total (A*D-z) 0 with hu | hu
    · exact hu.trans (by positivity)
    apply (sq_le_sq₀ hu (by positivity)).mp
    rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt hz]
    linarith only [h _ hu]
  linarith only [hu, mul_lt_mul_of_pos_left hn hA,
    mul_le_mul_of_nonneg_right hlt.le (Real.sqrt_nonneg z), Real.sq_sqrt hz]

omit [MeasurableSpace E] [BorelSpace E] in
lemma mean_error_cap [NeZero n] (C : Chamber (Fin n) E) (l : Fin n → ℝ)
    {L h : ℝ} (hL : 0 < L) (hh : 0 < h) (hr : h ≤ n*C.k*L^2)
    (hl : ∀ i, 0 ≤ l i) (hm : ‖centroid C l‖^2 ≤ n) :
    relativeMeanError l L ≤ 1 + 1/√h := by
  have hn : (0:ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne _))
  have h₁ : C.k * (∑ i, l i)^2 ≤ n := by
    linarith only [hm, planePart_sq C l, sq_nonneg ‖planePart C l‖,
      mul_le_mul_of_nonneg_right C.support (sq_nonneg (∑ i, l i))]
  have h₂ : (∑ i, l i) * √h ≤ n * L := by
    have hsum : 0 ≤ ∑ i, l i := Finset.sum_nonneg fun i _ => hl i
    apply (sq_le_sq₀ (by positivity) (by positivity)).mp
    rw [mul_pow, Real.sq_sqrt hh.le, mul_pow]
    linarith only [mul_le_mul_of_nonneg_left hr (sq_nonneg (∑ i, l i)),
      mul_le_mul_of_nonneg_right h₁ (show 0 ≤ n*L^2 by positivity)]
  have h₃ : ∑ i, |1-l i/L| ≤ n + (∑ i, l i)/L := by
    have h (i) : |1-l i/L| ≤ 1+l i/L :=
      abs_le.mpr (by constructor <;> linarith only [div_nonneg (hl i) hL.le])
    simpa only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_one, ← Finset.sum_div] using
      Finset.sum_le_sum (s := Finset.univ) fun i _ => h i
  exact (div_le_div_of_nonneg_right h₃ hn.le).trans (by
    field_simp
    linarith only [h₂])

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [BorelSpace E] in
private lemma integrated_deviation {s : Set E} (hs : MeasurableSet s)
    {b u : E → ℝ} (hb : IntegrableOn b s μ) (hu : IntegrableOn u s μ)
    {A y : ℝ} (h : ∀ x ∈ s, 2*y*A*|u x| ≤ (2*y + 2*(1+A))*b x + y^2)
    (hy : 0 ≤ y) (hA : 0 ≤ A) :
    2*y*A*|∫ x in s, u x ∂μ| ≤ (2*y + 2*(1+A))*(∫ x in s, b x ∂μ) + μ.real s*y^2 := by
  unfold IntegrableOn at hb hu
  have hg : Integrable (fun x => (2*y + 2*(1+A))*b x + y^2) (μ.restrict s) :=
    (hb.const_mul _).add (integrable_const _)
  have hi := setIntegral_mono_on (hu.abs.const_mul (2*y*A)) hg hs h
  rw [integral_const_mul, integral_add (hb.const_mul _) (integrable_const _),
    integral_const_mul, setIntegral_const, smul_eq_mul] at hi
  exact le_trans (mul_le_mul_of_nonneg_left abs_integral_le_integral_abs (by positivity)) hi

omit [BorelSpace E] in
/-- A single chamber. Inputs are the conditional first-moment identity for
`u`, the order of the two conditional means, and the pointwise price loss. -/
theorem mean_error [NeZero n] {C : Chamber (Fin n) E} {l : Fin n → ℝ}
    {L h A z c : ℝ} (hL : 0 < L) (hh : 0 < h) (hr : h ≤ n*C.k*L^2)
    (hl : ∀ i, 0 ≤ l i) (hm : ‖centroid C l‖^2 ≤ n)
    (hA : 0 < A) (hz : 0 ≤ z) (hc : 0 ≤ c)
    (hroot : c * √(2*(1+A)) + (1 + 1/√h) ≤ A*c^2)
    {s : Set E} (hs : MeasurableSet s) (hw : 0 < μ.real s)
    {b u e v : Fin n → E → ℝ} (hb : ∀ i, IntegrableOn (b i) s μ)
    (hu : ∀ i, IntegrableOn (u i) s μ)
    (hu₀ : ∀ i, ∀ x ∈ s, -1 ≤ u i x)
    (hb₀ : ∀ i, ∀ x ∈ s, b i x = e i x + A*(u i x-v i x))
    (hord : ∀ i, ∀ x ∈ s, (0 ≤ u i x ∧ e i x ≤ 0 ∧ v i x ≤ 0) ∨
      (u i x ≤ 0 ∧ 0 ≤ e i x ∧ 0 ≤ v i x))
    (hq : ∀ i, ∀ x ∈ s, (e i x)^2 ≤ 2*(1+max (e i x) 0)*b i x)
    (hmean : ∀ i, (∫ x in s, u i x ∂μ) = μ.real s*(l i/L-1))
    (hzmean : ∑ i, (∫ x in s, b i x ∂μ) ≤ μ.real s*n*z) :
    relativeMeanError l L ≤ c*√z := by
  have hn : (0:ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne _))
  apply mean_error_cut hA hz hc (mean_error_cap C l hL hh hr hl hm) hroot
  intro y hy
  have h (i) := integrated_deviation hs (hb i) (hu i)
    (fun x hx => exit_deviation hA hy (hu₀ i x hx) (hb₀ i x hx) (hord i x hx) (hq i x hx))
    hy hA.le
  have ha (i) : |∫ x in s, u i x ∂μ| = μ.real s*|1-l i/L| := by
    rw [hmean, abs_mul, abs_of_pos hw, abs_sub_comm]
  have hp := Finset.sum_le_sum (s := Finset.univ) fun i _ => h i
  simp only [ha, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hp
  rw [relativeMeanError, ← mul_div_assoc, div_le_iff₀ hn]
  apply le_of_mul_le_mul_left _ hw
  linarith only [hp, mul_le_mul_of_nonneg_left hzmean
    (show 0 ≤ 2*y + 2*(1+A) by positivity)]

def deviationCoefficient (A h : ℝ) : ℝ :=
  let a := √(2*(1+A))/A
  (a + √(a^2 + 4*(1+1/√h)/A))/2

theorem deviation_coefficient {A₀ A h : ℝ} (hA₀ : 0 < A₀) (hA : A₀ ≤ A) (hh : 0 < h) :
    let c := deviationCoefficient A₀ h
    0 ≤ c ∧ c*√(2*(1+A)) + (1 + 1/√h) ≤ A*c^2 := by
  let a := √(2*(1+A₀))/A₀
  let d := 1+1/√h
  let c := deviationCoefficient A₀ h
  have hd : 0 < d := by unfold d; positivity
  have hc : 0 ≤ c := by unfold c deviationCoefficient; dsimp only; positivity
  refine ⟨hc, ?_⟩
  have he : c^2 = a*c + d/A₀ := by
    change ((a + √(a^2+4*d/A₀))/2)^2 = a*((a+√(a^2+4*d/A₀))/2) + d/A₀
    rw [div_pow, add_sq, Real.sq_sqrt (by positivity)]
    ring
  have hp := hA₀.trans_le hA
  have hl : √(2*(1+A)) ≤ A*a := by
    unfold a
    rw [← mul_div_assoc, le_div_iff₀ hA₀]
    apply (sq_le_sq₀ (by positivity) (by positivity)).mp
    rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
    linarith only [mul_nonneg (sub_nonneg.mpr hA) (show 0 ≤ A+A₀+A*A₀ by positivity)]
  change c*√(2*(1+A))+d ≤ A*c^2
  rw [he]
  have hd' : d ≤ A*(d/A₀) := by rw [← mul_div_assoc, le_div_iff₀ hA₀, mul_comm]; gcongr
  linarith only [hd', mul_le_mul_of_nonneg_left hl hc]

/-- The remaining one-ray analytic inputs. Both the law and the mean
identities are stated on the actual cone interiors. The tangent estimates
only concern the separate coordinates; they do not assume a budget for
their aggregate, the trace, or the number of missed sites. -/
structure ExitMoments (μ : Measure E) (B : I → Basis (Fin n) ℝ E)
    (F : I → Chamber (Fin n) E) (q₀ H L A β : ℝ) where
  q : I → Fin n → E → ℝ
  b : I → Fin n → E → ℝ
  u : I → Fin n → E → ℝ
  v : I → Fin n → E → ℝ
  l : I → Fin n → ℝ
  slope : ℝ
  slope_nonneg : 0 ≤ slope
  positive : ∀ c, 0 < weights μ B c
  intE : RowIntegrable μ B (discrepancy q₀ q)
  intB : RowIntegrable μ B b
  intU : RowIntegrable μ B u
  intV : RowIntegrable μ B v
  lpos : ∀ c i, 0 ≤ l c i
  norm : ∀ c, ‖centroid (F c) (l c)‖^2 ≤ n
  momentU : ∀ c i, rawRow μ B u c i = weights μ B c * (l c i/L-1)
  momentV : ∀ c i, rawRow μ B v c i = weights μ B c * (axialMean (F c) (l c) i/H-1)
  lower : ∀ c i, ∀ x ∈ basisInterior (B c), -1 ≤ u c i x
  order : ∀ c i, ∀ x ∈ basisInterior (B c),
    (0 ≤ u c i x ∧ discrepancy q₀ q c i x ≤ 0 ∧ v c i x ≤ 0) ∨
    (u c i x ≤ 0 ∧ 0 ≤ discrepancy q₀ q c i x ∧ 0 ≤ v c i x)
  price : ∀ c i, ∀ x ∈ basisInterior (B c),
    b c i x = discrepancy q₀ q c i x + (A*H*L)*(u c i x-v c i x)
  loss : ∀ c i, ∀ x ∈ basisInterior (B c),
    (discrepancy q₀ q c i x)^2 ≤ 2*(1+max (discrepancy q₀ q c i x) 0)*b c i x
  product : ∀ c i, axialMean (F c) (l c) i * l c i ≤ (2-1/β)*H*L
  tangentL : ∀ c i, 0 ≤ l c i-L + slope*(axialMean (F c) (l c) i-H)
  tangentE : ∀ c i, weights μ B c*A*(L + H*slope)*(axialMean (F c) (l c) i-H)
    ≤ rawRow μ B (discrepancy q₀ q) c i

structure ExitData (μ : Measure E) (B : I → Basis (Fin n) ℝ E)
    (F : I → Chamber (Fin n) E) (t q₀ H L A β : ℝ)
    extends ExitMoments μ B F q₀ H L A β where
  law : ∀ c i, AxialLaw μ (B c) i t q₀ (q c i)

namespace ExitData

variable {F : I → Chamber (Fin n) E} {t q₀ H L A β : ℝ} (X : ExitData μ B F t q₀ H L A β)

omit [IsProbabilityMeasure μ]

include X

omit [Fintype I] in
lemma price_integral (hH : 0 < H) (hL : 0 < L) (c : I) (i : Fin n) :
    rawRow μ B X.b c i = rawRow μ B (discrepancy q₀ X.q) c i +
      weights μ B c*A*(H*X.l c i - L*axialMean (F c) (X.l c) i) := by
  have h := integral_congr_ae (μ := μ.restrict (basisInterior (B c)))
    ((ae_restrict_mem (open_basisInterior (B c)).measurableSet).mono fun x hx => X.price c i x hx)
  have hu := X.intU c i
  have hv := X.intV c i
  unfold IntegrableOn at hu hv
  have hint : Integrable (fun x => X.u c i x-X.v c i x) (μ.restrict (basisInterior (B c))) :=
    hu.sub hv
  have h₁ := X.momentU c i
  have h₂ := X.momentV c i
  unfold rawRow at h₁ h₂ ⊢
  rw [h, integral_add (X.intE c i) (hint.const_mul _), integral_const_mul, integral_sub hu hv,
    h₁, h₂]
  field_simp
  ring

omit [Fintype I] in
lemma b_nonneg (c : I) (i : Fin n) : 0 ≤ rawRow μ B X.b c i := by
  refine setIntegral_nonneg (open_basisInterior (B c)).measurableSet ?_
  intro x hx
  exact nonneg_of_mul_nonneg_right ((sq_nonneg _).trans (X.loss c i x hx)) (by positivity)

lemma budget [Fintype ι] [ν.IsAddHaarMeasure] (hs : SupportedFan v B)
    (hc : UnitCapCover v r) (hinj : Function.Injective v) (hμ : μ ≪ ν)
    (hn : 0 < n) (hH : 0 < H) (hL : 0 < L) (hA : 0 < A) (hβ : 1 ≤ β)
    [IsProbabilityMeasure μ] :
    rayMean μ B X.b / β + scaledDefect μ B F X.l H L A ≤ delta ι n q₀ := by
  have hθ : 0 ≤ 1-1/β := sub_nonneg.mpr (div_le_self zero_le_one hβ)
  have hp (c i) : axialMean (F c) (X.l c) i * X.l c i ≤ (1+(1-1/β))*H*L := by
    rw [show (1:ℝ)+(1-1/β) = 2-1/β by ring]
    exact X.product c i
  have ht (c i) : weights μ B c*A*H*(X.l c i-L + X.slope*(axialMean (F c) (X.l c) i-H))
      ≤ rawRow μ B X.b c i := by
    linarith only [X.tangentE c i, X.price_integral hH hL c i]
  have h := joint_budget hs hc hinj hμ hn X.law X.intE F X.l hH hL hA.le hθ
    X.slope_nonneg X.b_nonneg hp X.tangentL ht (X.price_integral hH hL)
  rwa [sub_sub_cancel, one_div, inv_mul_eq_div] at h

def coneLoss (X : ExitData μ B F t q₀ H L A β) (c : I) : ℝ :=
  (∑ i, rawRow μ B X.b c i)/(weights μ B c * n)

omit [Fintype I] in
lemma loss_nonneg (c : I) : 0 ≤ X.coneLoss c :=
  div_nonneg (Finset.sum_nonneg fun i _ => X.b_nonneg c i)
    (mul_nonneg (X.positive c).le (by positivity))

omit [BorelSpace E] in
lemma loss_avg [NeZero n] : (∑ c, weights μ B c*X.coneLoss c) = rayMean μ B X.b := by
  rw [rayMean, rowMass, Finset.sum_div]
  refine Finset.sum_congr rfl fun c _ => ?_
  have hw := X.positive c
  unfold coneLoss rawRow
  field_simp

lemma signed [NeZero n] [IsProbabilityMeasure μ] (hL : 0 < L) (hA : 0 < A)
    (hk : ∀ i, 0 < (F i).k) (hroot : ∀ i, H = n*(F i).k*L)
    {a b h A₀ : ℝ} (hh : 0 < h) (hr : ∀ i, h ≤ n*(F i).k*L^2)
    (hA₀ : 0 < A₀) (hl : A₀ ≤ A*H*L)
    (ha : ∀ i, 1/((F i).d*A*H*L) ≤ a)
    (hb : ∀ i, (F i).k/((F i).d*A*H*L) ≤ b) (hb₀ : 0 ≤ b) :
    FrameBudget.signed F (weights μ B) ≤ a*scaledDefect μ B F X.l H L A +
      (√(b*scaledDefect μ B F X.l H L A) + deviationCoefficient A₀ h * √(rayMean μ B X.b))^2 := by
  obtain ⟨hc, hc'⟩ := deviation_coefficient hA₀ hl hh
  rw [← X.loss_avg]
  apply signed_trace F X.l X.coneLoss hL hA hk hroot ha hb hb₀ hc X.loss_nonneg
  intro i
  refine mean_error hL hh (hr i) (X.lpos i) (X.norm i) (hA₀.trans_le hl)
    (X.loss_nonneg i) hc hc' (open_basisInterior (B i)).measurableSet (X.positive i)
    (X.intB i) (X.intU i) (X.lower i) (X.price i) (X.order i) (X.loss i) (X.momentU i) ?_
  have hw := X.positive i
  have hn : (0:ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne _))
  unfold coneLoss rawRow
  unfold weights at hw ⊢
  rw [mul_div_cancel₀ _ (mul_pos hw hn).ne']

/-- Both versions of the signed-trace and missed-site overhead are
consequences of one set of ray-wise estimates. -/
theorem overhead [NeZero n] [Fintype ι] [ν.IsAddHaarMeasure] [IsProbabilityMeasure μ]
    (hs : SupportedFan v B) (hc : UnitCapCover v r) (hinj : Function.Injective v)
    (hμ : μ ≪ ν) (o : OrthonormalBasis (Fin n) ℝ E)
    {k₀ d : ℝ} (hk₀ : 1 < k₀) (hv : ∀ c, (F c).v = B c) (hd : ∀ c, (F c).d = d)
    (hk' : ∀ c, k₀*(F c).d ≤ n*(F c).k) (ht : 0 ≤ t) (ht' : t ≤ 1)
    (hH : 0 < H) (hL : 0 < L) (hA : 0 < A) (hβ : 1 ≤ β)
    (hk : ∀ i, 0 < (F i).k) (hroot : ∀ i, H = n*(F i).k*L)
    {a b h A₀ δ₀ : ℝ} (hh : 0 < h) (hr : ∀ i, h ≤ n*(F i).k*L^2)
    (hA₀ : 0 < A₀) (hl : A₀ ≤ A*H*L)
    (ha : ∀ i, 1/((F i).d*A*H*L) ≤ a)
    (hb : ∀ i, (F i).k/((F i).d*A*H*L) ≤ b) (ha₀ : 0 ≤ a) (hb₀ : 0 ≤ b)
    (hδ : delta ι n q₀ ≤ δ₀) :
    let x := FrameBudget.signed F (weights μ B)
    let c := deviationCoefficient A₀ h
    let U := expectedFrame μ o v d t + delta ι n q₀/2 - nuclear F (weights μ B)/2 -
      (1/2 + 1/(k₀-1))*x
    0 ≤ delta ι n q₀ ∧ rayMean μ B X.b ≤ β*δ₀ ∧
    (x ≤ δ₀ * max (a+21*b) (1.05*c^2*β) ∧ U ≤ SignedScore.missed (β*δ₀) δ₀) ∧
    (β*δ₀ ≤ 0.0015 → x ≤ (a+(√b + c*√β)^2)*δ₀ ∧ U ≤ 0.72*√(β*δ₀)) := by
  have hn : 0 < n := Nat.pos_of_ne_zero (NeZero.ne _)
  have hβ' := zero_lt_one.trans_le hβ
  have W := X.budget hs hc hinj hμ hn hH hL hA hβ
  have hD : 0 ≤ scaledDefect μ B F X.l H L A := by
    exact div_nonneg (mul_nonneg hA.le (Finset.sum_nonneg fun i _ =>
      mul_nonneg (X.positive i).le (defect_nonneg (F i) (X.l i) (hk i).le (hroot i))))
      (by positivity)
  have hmean : 0 ≤ rayMean μ B X.b := by
    rw [← X.loss_avg]
    exact Finset.sum_nonneg fun i _ => mul_nonneg (X.positive i).le (X.loss_nonneg i)
  have hδ' := (add_nonneg (div_nonneg hmean hβ'.le) hD).trans W
  have hmean' : rayMean μ B X.b ≤ β*δ₀ := by
    rw [mul_comm, ← div_le_iff₀ hβ']
    exact (le_add_of_nonneg_right hD).trans (W.trans hδ)
  have htrace := X.signed hL hA hk hroot hh hr hA₀ hl ha hb hb₀
  have hw := frame_upper hs hc hinj hμ o F hk₀ hv hd hk' ht ht' X.law X.intE X.intB
    X.loss hδ' hδ hmean hmean'
  have hδ₀ := hδ'.trans hδ
  refine ⟨hδ', hmean', ⟨SignedScore.trace_finite ha₀ hb₀ hD hmean hβ' (W.trans hδ) htrace,
    hw.1⟩, fun hm => ⟨?_, hw.2 ((le_mul_of_one_le_left hδ₀ hβ).trans hm) hm⟩⟩
  exact SignedScore.trace_large ha₀ hb₀ (deviation_coefficient hA₀ hl hh).1 hβ'.le hδ₀
    ((le_add_of_nonneg_left (div_nonneg hmean hβ'.le)).trans (W.trans hδ)) hmean' htrace

/-- Close either score test from the cap-frame lower bound, ray estimates,
pairwise score estimates, and scalar certificate. The signed trace, the
missing-site estimate, the frame penalty, and the lower bound on the
nuclear average are not hypotheses. -/
theorem contradiction [NeZero n] [Fintype ι] [ν.IsAddHaarMeasure] [IsProbabilityMeasure μ]
    (hs : SupportedFan v B) (hc : UnitCapCover v r) (hinj : Function.Injective v)
    (hμ : μ ≪ ν) (o : OrthonormalBasis (Fin n) ℝ E)
    {k₀ d : ℝ} (hk₀ : 1 < k₀) (hv : ∀ c, (F c).v = B c) (hd : ∀ c, (F c).d = d)
    (hk' : ∀ c, k₀*(F c).d ≤ n*(F c).k) (ht : 0 ≤ t) (ht' : t ≤ 1)
    (hH : 0 < H) (hL : 0 < L) (hA : 0 < A) (hβ : 1 ≤ β)
    (hk : ∀ i, 0 < (F i).k) (hroot : ∀ i, H = n*(F i).k*L)
    {a b h A₀ δ₀ : ℝ} (hh : 0 < h) (hr : ∀ i, h ≤ n*(F i).k*L^2)
    (hA₀ : 0 < A₀) (hl : A₀ ≤ A*H*L)
    (ha : ∀ i, 1/((F i).d*A*H*L) ≤ a)
    (hb : ∀ i, (F i).k/((F i).d*A*H*L) ≤ b) (ha₀ : 0 ≤ a) (hb₀ : 0 ≤ b)
    (hδ : delta ι n q₀ ≤ δ₀)
    (p : SignedScore.Envelope) {m₀ R P : ℝ}
    (hregime : let c := deviationCoefficient A₀ h
      (δ₀ * max (a+21*b) (1.05*c^2*β) ≤ p.x ∧ SignedScore.missed (β*δ₀) δ₀ ≤ m₀) ∨
      (β*δ₀ ≤ 0.0015 ∧ (a+(√b + c*√β)^2)*δ₀ ≤ p.x ∧ 0.72*√(β*δ₀) ≤ m₀))
    (hP : 1/2+R ≤ P)
    (hframe : 0 ≤ delta ι n q₀ →
      R*(1+delta ι n q₀) - P*delta ι n q₀ ≤ expectedFrame μ o v d t)
    (ξ ψ e σ : I × Fin n × Fin n → ℝ)
    (hrho : 1/(n:ℝ) ≤ p.r)
    (ht₂ : ∑ i, weights μ B i * (F i).t^2 ≤ 36*p.Z)
    (hξ : ∀ i, 0 ≤ ξ i) (hψ : ∀ i, 0 ≤ ψ i) (he : ∀ i, 0 ≤ e i)
    (hcross : ∀ i, pair F i ≤ σ i*ξ i)
    (hσ : ∀ i, σ i^2 ≤ ψ i*(2+2.67*p.ν*σ i))
    (hloss : ∑ i, pairWeight (weights μ B) i * ψ i ≤ 2*p.Z)
    (hscore : ∑ i, pairWeight (weights μ B) i * ξ i^2 ≤ p.M)
    (hsplit : ∀ i, ξ i^2 ≤ p.base + e i)
    (hE : ∑ i, pairWeight (weights μ B) i * e i ≤ p.E (nuclear F (weights μ B)))
    (hpos : 0 < SignedScore.threshold R P δ₀ m₀ k₀ p.x)
    (hgate : p.rhs (SignedScore.threshold R P δ₀ m₀ k₀ p.x) <
      SignedScore.threshold R P δ₀ m₀ k₀ p.x ^ 2) : False := by
  obtain ⟨hδ₀, _, hf, hg⟩ := X.overhead hs hc hinj hμ o hk₀ hv hd hk' ht ht' hH hL hA hβ
    hk hroot hh hr hA₀ hl ha hb ha₀ hb₀ hδ
  have hu : FrameBudget.signed F (weights μ B) ≤ p.x ∧
      expectedFrame μ o v d t + delta ι n q₀/2 - nuclear F (weights μ B)/2 -
        (1/2 + 1/(k₀-1))*FrameBudget.signed F (weights μ B) ≤ m₀ := by
    rcases hregime with ⟨hx, hm⟩ | ⟨hsmall, hx, hm⟩
    · exact ⟨hf.1.trans hx, hf.2.trans hm⟩
    · exact ⟨(hg hsmall).1.trans hx, (hg hsmall).2.trans hm⟩
  have hs' := score F (weights μ B) p ξ ψ e σ (fun i => (X.positive i).le)
    (by simpa only [Fintype.card_fin] using hrho) hu.1 ht₂ hξ hψ he hcross hσ hloss hscore
    hsplit hE
  exact p.excluded hpos (SignedScore.frame_lower hk₀ hP hδ hu.1 (hframe hδ₀)
    (by linarith only [hu.2])) hgate hs'

end ExitData

end SphericalCovering.FrameProbability
