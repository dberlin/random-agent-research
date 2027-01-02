module

public import SignedCutoff

@[expose] public section

/-! # The signed two-sphere test

Use the actual selected-column spectrum in `expectedFrame`. Tests are
constructed after deleting the high sites and projecting off the pole.
The normalized squared lengths of the clipped columns absorb both the
projected weights and the diagonal clipping factors. -/

noncomputable section
namespace SphericalCovering.SignedPair
open Module MeasureTheory ProbabilityTheory FrameProbability FrameBudget Real Finset
open scoped RealInnerProductSpace Matrix

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {m n : ℕ} (o : OrthonormalBasis (Fin n) ℝ E) (v : Fin m → E) {d : ℝ}

private def spectrum (s : Finset (Fin m)) :=
  (Matrix.isHermitian_mul_conjTranspose_self (selected o v s)).eigenvalues

private def axes (s : Finset (Fin m)) :=
  (Matrix.isHermitian_mul_conjTranspose_self (selected o v s)).eigenvectorBasis.map o.repr.symm

private lemma rank_one {α : Type*} [Fintype α] (b : OrthonormalBasis α ℝ E) (x w : E) :
    (∑ i, ∑ j, ⟪b i,x⟫ * (⟪b i,w⟫*⟪b j,w⟫) * ⟪b j,x⟫) = ⟪w,x⟫^2 := by
  rw [sq,← b.sum_inner_mul_inner w x,sum_mul]
  apply sum_congr rfl
  intro i _
  rw [mul_sum]
  exact sum_congr rfl fun j _ => by rw [real_inner_comm w (b i),real_inner_comm w (b j)]; ring

private lemma spectral (s : Finset (Fin m)) (x : E) :
    (∑ j ∈ s, ⟪v j,x⟫^2) = ∑ a, spectrum o v s a * ⟪axes o v s a,x⟫^2 := by
  let M := selected o v s * (selected o v s)ᴴ
  have hM : M.IsHermitian := Matrix.isHermitian_mul_conjTranspose_self _
  let R : Matrix (Fin n) (Fin n) ℝ := hM.eigenvectorUnitary
  have hr (i a) : R i a = ⟪o i,axes o v s a⟫ := by
    rw [← o.repr_apply_apply,axes,OrthonormalBasis.map_apply,LinearIsometryEquiv.apply_symm_apply]
    exact hM.eigenvectorUnitary_apply i a
  have he : M = R * Matrix.diagonal hM.eigenvalues * star R := by
    simpa only [R,Unitary.conjStarAlgAut_apply,RCLike.ofReal_real_eq_id,Function.id_comp]
      using hM.spectral_theorem
  have hm (i j) : M i j = ∑ a, spectrum o v s a * (⟪o i,axes o v s a⟫*⟪o j,axes o v s a⟫) := by
    rw [he,Matrix.mul_apply]
    simp only [Matrix.mul_diagonal,Matrix.star_apply,star_trivial,hr]
    exact sum_congr rfl fun a _ => by change _ * spectrum o v s a * _ = _; ring
  calc
    _ = ∑ i, ∑ j, ⟪o i,x⟫ * M i j * ⟪o j,x⟫ := by
      simp only [M,selected_gram,mul_sum,sum_mul]
      simp_rw [sum_comm (s := univ) (t := s)]
      exact sum_congr rfl fun j _ => (rank_one o x (v j)).symm
    _ = _ := by
      simp only [hm,mul_sum,sum_mul]
      rw [show (∑ i, ∑ j, ∑ a, ⟪o i,x⟫ * (spectrum o v s a *
          (⟪o i,axes o v s a⟫ * ⟪o j,axes o v s a⟫)) * ⟪o j,x⟫) =
          ∑ a, ∑ i, ∑ j, ⟪o i,x⟫ * (spectrum o v s a *
          (⟪o i,axes o v s a⟫ * ⟪o j,axes o v s a⟫)) * ⟪o j,x⟫ by
        conv_lhs => arg 2; ext i; rw [sum_comm]
        rw [sum_comm]]
      apply sum_congr rfl
      intro a _
      rw [← rank_one o x (axes o v s a)]
      simp only [mul_sum]
      exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

private lemma spectral_axis (s : Finset (Fin m)) (a : Fin n) :
    ∑ j ∈ s, ⟪axes o v s a,v j⟫^2 = spectrum o v s a := by
  simp_rw [real_inner_comm (v _) (axes o v s a)]
  rw [spectral o v s]
  simp [OrthonormalBasis.inner_eq_ite,ite_pow]

private def score (s : Finset (Fin m)) (d : ℝ) (x : E) :=
  (∑ j ∈ s, ⟪v j,x⟫^2)/d - ‖x‖^2

private lemma spectral_score (s : Finset (Fin m)) (d : ℝ) (x : E) :
    score v s d x = ∑ a, (spectrum o v s a/d-1)*⟪axes o v s a,x⟫^2 := by
  rw [score,spectral o,← (axes o v s).sum_sq_inner_right x,sum_div,← sum_sub_distrib]
  exact sum_congr rfl fun _ _ => by ring

private def shrink (z : ℝ) := (√(max 1 z))⁻¹

private lemma shrink_spec {z : ℝ} :
    shrink z ^ 2 ≤ shrink z ∧ z * shrink z ^ 2 = 1-max (1-z) 0 := by
  have hp : 0 < max 1 z := zero_lt_one.trans_le (le_max_left _ _)
  constructor
  · have hu : 1 ≤ √(max 1 z) := Real.one_le_sqrt.mpr (le_max_left _ _)
    have hs : shrink z ≤ 1 := inv_le_one_of_one_le₀ hu
    exact pow_le_of_le_one (by unfold shrink; positivity) hs (by decide : 2 ≠ 0)
  rw [shrink,inv_pow,sq_sqrt hp.le]
  rcases le_total z 1 with h|h
  · rw [max_eq_left h,max_eq_left (sub_nonneg.mpr h)]; ring
  rw [max_eq_right h,max_eq_right (sub_nonpos.mpr h),mul_inv_cancel₀ (zero_lt_one.trans_le h).ne']
  ring

private def clip (o : OrthonormalBasis (Fin n) ℝ E) (r : Fin n → ℝ) (x : E) :=
  ∑ a, (r a * ⟪o a,x⟫) • o a

private lemma clip_inner (r : Fin n → ℝ) (x y : E) :
    ⟪clip o r x,y⟫ = ⟪x,clip o r y⟫ := by
  rw [clip,clip,sum_inner,inner_sum]
  simp only [real_inner_smul_left,real_inner_smul_right]
  exact sum_congr rfl fun a _ => by rw [real_inner_comm x]; ring

private lemma clip_axis (r : Fin n → ℝ) (x : E) (a : Fin n) :
    ⟪o a,clip o r x⟫ = r a * ⟪o a,x⟫ := by
  simp [clip,inner_sum,real_inner_smul_right,o.inner_eq_ite]

private lemma clip_energy (r : Fin n → ℝ) (x : E) :
    ‖clip o r x‖^2 = ∑ a, (r a)^2*⟪o a,x⟫^2 := by
  rw [← o.sum_sq_inner_right]
  simp_rw [clip_axis,mul_pow]

private lemma clip_frame (s : Finset (Fin m)) (d : ℝ) :
    ∃ u : Fin m → E, (∀ j, ‖u j‖^2 ≤ ⟪v j,u j⟫) ∧
      (∀ x : E, (∑ j ∈ s, ⟪x,u j⟫^2)/d ≤ ‖x‖^2) ∧
      (∑ j ∈ s, ‖u j‖^2)/d = (n:ℝ) -
        ∑ a, max (1-spectrum o v s a/d) 0 := by
  let e := axes o v s
  let r := fun a => shrink (spectrum o v s a/d)
  have h (a) : r a ^ 2 ≤ r a ∧ spectrum o v s a/d * r a ^ 2 =
      1 - max (1-spectrum o v s a/d) 0 := by
    exact shrink_spec
  refine ⟨fun j => clip e r (v j),?_,?_,?_⟩
  · intro j
    change ‖clip e r (v j)‖^2 ≤ ⟪v j,clip e r (v j)⟫
    rw [clip_energy,real_inner_comm _ (v j),clip,sum_inner]
    apply sum_le_sum
    intro a _
    rw [real_inner_smul_left,mul_assoc,← sq]
    exact mul_le_mul_of_nonneg_right (h a).1 (sq_nonneg _)
  · intro x
    simp_rw [← clip_inner,real_inner_comm _ (clip _ _ x)]
    rw [spectral o,sum_div,← e.sum_sq_inner_right x]
    apply sum_le_sum
    intro a _
    change spectrum o v s a * ⟪e a,clip e r x⟫^2/d ≤ _
    rw [clip_axis,mul_pow,← mul_assoc,mul_div_right_comm,mul_div_right_comm (spectrum o v s a),
      (h a).2]
    exact mul_le_of_le_one_left (sq_nonneg _) (sub_le_self _ (le_max_right _ _))
  · simp_rw [clip_energy]
    rw [sum_comm,sum_div,← show (∑ _ : Fin n, (1:ℝ)) = n by simp,← sum_sub_distrib]
    apply sum_congr rfl
    intro a _
    rw [← mul_sum,show (∑ j ∈ s, ⟪e a,v j⟫^2) = _ from spectral_axis o v s a,
      mul_comm,mul_div_right_comm,(h a).2]

section Projection
variable [FiniteDimensional ℝ E]

private lemma proj_bound (K : Submodule ℝ E) (x : E) :
    ‖K.orthogonalProjectionOnto x‖^2 ≤ ‖x‖^2 := by
  exact le_trans (le_add_of_nonneg_right (sq_nonneg _))
    (Submodule.norm_sq_eq_add_norm_sq_projection x K).symm.le

private lemma compress (K : Submodule ℝ E) (e : OrthonormalBasis (Fin (finrank ℝ K)) ℝ K)
    (s : Finset (Fin m)) (d : ℝ) :
    (∑ a, max (-score v s d (e a)) 0) ≤ ∑ j, max (1-spectrum o v s j/d) 0 := by
  let f := fun j => max (1-spectrum o v s j/d) 0
  let z := axes o v s
  have hf (j) : 0 ≤ f j := le_max_right _ _
  calc
    _ ≤ ∑ a, ∑ j, f j * ⟪z j,(e a:E)⟫^2 := by
      apply sum_le_sum
      intro a _
      refine max_le ?_ (sum_nonneg fun j _ => mul_nonneg (hf j) (sq_nonneg _))
      rw [spectral_score o,← sum_neg_distrib]
      apply sum_le_sum
      intro j _
      rw [← neg_mul,neg_sub]
      exact mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _)
    _ ≤ _ := by
      rw [sum_comm]
      apply sum_le_sum
      intro j _
      rw [← mul_sum]
      apply mul_le_of_le_one_right (hf j)
      simp_rw [← Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right]
      rw [e.sum_sq_inner_left]
      exact (proj_bound K (z j)).trans (by simp)

private lemma site_clip (s D : Finset (Fin m)) (hD : D ⊆ s) (y : E) (d : ℝ)
    (hn : 0 < (n:ℝ)) :
    ∃ u : Fin m → E, (∀ i, ‖u i‖^2 ≤ ⟪v i,u i⟫) ∧
      (∀ i, ⟪y,u i⟫ = 0) ∧ (∀ j ∈ D, ∀ i, ⟪v j,u i⟫ = 0) ∧
      (∀ x : E, (∑ i ∈ s \ D, ⟪x,u i⟫^2)/d ≤ ‖x‖^2) ∧
      (n:ℝ)-1-D.card-n*capDeficit o v d s ≤ (∑ i ∈ s \ D, ‖u i‖^2)/d := by
  classical
  let X := insert y (D.image v)
  let U := Submodule.span ℝ (X : Set E)
  let K := Uᗮ
  let w := fun i => K.orthogonalProjectionOnto (v i)
  let b := stdOrthonormalBasis ℝ K
  let e := axes b w (s \ D)
  have hr : finrank ℝ U ≤ D.card + 1 := by
    have h := finrank_span_le_card (R := ℝ) (X : Set E)
    rw [Finset.toFinset_coe] at h
    exact h.trans ((card_insert_le _ _).trans (Nat.add_le_add_right card_image_le _))
  have hk : (n:ℝ)-1-D.card ≤ finrank ℝ K := by
    have he := U.finrank_add_finrank_orthogonal
    rw [finrank_eq_card_basis o.toBasis,Fintype.card_fin] at he
    have ha : n ≤ finrank ℝ K + D.card + 1 := by unfold K; omega
    have ha' : (n:ℝ) ≤ finrank ℝ K + (D.card:ℝ) + 1 := by exact_mod_cast ha
    linarith
  have ho (x : E) (hx : x ∈ X) (z : K) : ⟪x,(z:E)⟫ = 0 :=
    (Submodule.mem_orthogonal U _).mp z.property x (Submodule.subset_span hx)
  have hdel (j) (hj : j ∈ D) (z : K) : ⟪v j,(z:E)⟫ = 0 :=
    ho _ (mem_insert_of_mem (mem_image_of_mem v hj)) z
  obtain ⟨u,hu,hb,he⟩ := clip_frame b w (s \ D) d
  refine ⟨fun i => u i,fun i => ?_,fun i => ho _ (mem_insert_self _ _) _,
    fun j hj i => hdel j hj _,fun x => ?_,?_⟩
  · rw [← Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right]
    exact hu i
  · simp_rw [← Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right]
    exact (hb _).trans (proj_bound K x)
  have hscore (a) : -score v s d (e a) = 1-spectrum b w (s \ D) a/d := by
    have hzero : ∑ j ∈ D, ⟪v j,(e a:E)⟫^2 = 0 :=
      sum_eq_zero fun j hj => by rw [hdel j hj]; norm_num
    rw [score,← sum_sdiff hD,hzero,add_zero,← spectral_axis]
    rw [show ‖(e a:E)‖ = 1 from e.norm_eq_one a,one_pow,neg_sub]
    congr 2
    exact sum_congr rfl fun j _ => by
      rw [← Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right,real_inner_comm]
  have hc := compress o v K e s d
  simp_rw [hscore] at hc
  rw [capDeficit,mul_div_cancel₀ _ hn.ne']
  exact (sub_le_sub hk hc).trans_eq he.symm
end Projection

private def wt (y : E) (d : ℝ) (j : Fin m) := (1-⟪v j,y⟫^2)/d

private lemma projected (y x : E) (hy : ‖y‖ = 1) :
    ‖x - ⟪y,x⟫ • y‖^2 = ‖x‖^2-⟪x,y⟫^2 := by
  rw [norm_sub_sq_real,norm_smul,Real.norm_eq_abs,hy,mul_one,sq_abs,
    real_inner_smul_right,real_inner_comm x y]
  ring

private lemma bessel (J : Finset (Fin m)) (y : E) (u : Fin m → E)
    (hy : ‖y‖ = 1) (hu : ∀ i, ⟪y,u i⟫ = 0)
    (hb : ∀ x : E, (∑ i ∈ J, ⟪x,u i⟫^2)/d ≤ ‖x‖^2) (x : E) :
    (∑ i ∈ J, ⟪x,u i⟫^2)/d ≤ ‖x‖^2-⟪x,y⟫^2 := by
  have h := hb (x - ⟪y,x⟫ • y)
  rw [projected _ _ hy] at h
  simpa only [inner_sub_left,real_inner_smul_left,hu,mul_zero,sub_zero] using h

private lemma trace (s : Finset (Fin m)) (y : E) (hy : ‖y‖ = 1) (hv : ∀ j, ‖v j‖ = 1) (d : ℝ) :
    (∑ a, (spectrum o v s a/d-1)*(1-⟪axes o v s a,y⟫^2)) =
      (∑ j ∈ s, wt v y d j) - (n-1:ℝ) := by
  have h : ∑ a, spectrum o v s a = ∑ _ ∈ s, (1:ℝ) := by
    simp_rw [← spectral_axis]
    rw [sum_comm]
    exact sum_congr rfl fun j _ => by rw [OrthonormalBasis.sum_sq_inner_right,hv,one_pow]
  simp only [sub_mul,mul_sub,mul_one,one_mul,sum_sub_distrib,div_mul_eq_mul_div,← sum_div,
    h,OrthonormalBasis.sum_sq_inner_right,hy,one_pow,wt]
  rw [← spectral o v s y,show ∑ _ : Fin n, (1:ℝ) = n by simp]
  ring

private lemma upper_scalar (z a b p P : ℝ) (hp : 0 ≤ p) (hb' : b ≤ 1)
    (hl : -P*p*b ≤ a) (hu : a ≤ (1-P)*p*b) :
    (z-1)*a ≤ p*max (1-z) 0 + (1-P)*p*((z-1)*b) := by
  rcases le_total z 1 with h|h
  · rw [max_eq_left (sub_nonneg.mpr h)]
    have he := mul_le_mul_of_nonpos_left hl (sub_nonpos.mpr h)
    linarith only [he,mul_nonneg (mul_nonneg hp (sub_nonneg.mpr h)) (sub_nonneg.mpr hb')]
  rw [max_eq_right (sub_nonpos.mpr h)]
  linarith only [mul_le_mul_of_nonneg_left hu (sub_nonneg.mpr h)]

/-- Spectral upper estimate for a centered test, including the trace of
the compressed frame (hence the `n-1`, not `n`, in the trace correction). -/
private lemma upper (hd : 0 < d) (hn : 0 < (n:ℝ)) (hv : ∀ j, ‖v j‖ = 1)
    (J s : Finset (Fin m)) (y : E) (u : Fin m → E) (hy : ‖y‖ = 1)
    (hu : ∀ i, ⟪y,u i⟫ = 0) (hb : ∀ x : E, (∑ i ∈ J, ⟪x,u i⟫^2)/d ≤ ‖x‖^2)
    (k : Fin m → ℝ) {P p : ℝ} (hP : 0 ≤ P) (hP' : P ≤ 1) (hp : 0 ≤ p)
    (hk : ∀ i ∈ J, -P*p ≤ k i ∧ k i ≤ (1-P)*p) :
    (∑ i ∈ J, k i * score v s d (u i))/d ≤ p*(n * capDeficit o v d s) +
      (1-P)*p*((∑ j ∈ s, wt v y d j) - (n-1:ℝ)) := by
  rw [capDeficit,mul_div_cancel₀ _ hn.ne',shortfall,← trace o v s y hy hv d]
  simp_rw [spectral_score o,mul_sum]
  rw [sum_comm,sum_div,← sum_add_distrib]
  apply sum_le_sum
  intro a _
  let x := axes o v s a
  let b := 1-⟪x,y⟫^2
  have hx : ‖x‖ = 1 := OrthonormalBasis.norm_eq_one _ _
  have he : (∑ i ∈ J, ⟪x,u i⟫^2)/d ≤ b := by
    simpa only [hx,one_pow,b] using bessel J y u hy hu hb x
  have hlo : -P*p*b ≤ (∑ i ∈ J, k i*⟪x,u i⟫^2)/d := by
    apply (mul_le_mul_of_nonpos_left he (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hP) hp)).trans
    rw [← mul_div_assoc,mul_sum]
    exact div_le_div_of_nonneg_right (sum_le_sum fun i hi =>
      mul_le_mul_of_nonneg_right (hk i hi).1 (sq_nonneg _)) hd.le
  have hhi : (∑ i ∈ J, k i*⟪x,u i⟫^2)/d ≤ (1-P)*p*b := by
    apply le_trans _ (mul_le_mul_of_nonneg_left he (mul_nonneg (sub_nonneg.mpr hP') hp))
    rw [← mul_div_assoc,mul_sum]
    exact div_le_div_of_nonneg_right (sum_le_sum fun i hi =>
      mul_le_mul_of_nonneg_right (hk i hi).2 (sq_nonneg _)) hd.le
  have hupp := upper_scalar (spectrum o v s a/d) _ _ _ _ hp
    (sub_le_self _ (sq_nonneg _)) hlo hhi
  rw [← mul_div_assoc,mul_sum] at hupp
  simp only [x,mul_left_comm (spectrum o v s a/d-1) (k _)] at hupp
  exact hupp

/-- The clipped diagonal contribution after subtracting the linear cost,
i.e. `w * (L_a(w*C) - a)` in the signed test. -/
def saving (a C w : ℝ) := if 2*C*w ≤ a then C*w^2-a*w else -a^2/(4*C)

private lemma saving_le {a C w z : ℝ} (ha : 0 ≤ a) (hC : 0 ≤ C) (hz : z ≤ w) :
    saving a C w + a*z ≤ C*z^2 := by
  unfold saving
  split
  · rename_i h
    linarith only [mul_nonneg (sub_nonneg.mpr hz) (sub_nonneg.mpr h),
      mul_nonneg hC (sq_nonneg (w-z))]
  rename_i h
  have hp : 0 < C := hC.lt_of_ne fun hc => by simp [← hc,ha] at h
  field_simp
  nlinarith [sq_nonneg (2*C*z-a)]

/-- The hit marginal of a signed or unsigned mass on the finite pattern space. -/
def marginal (p : Finset (Fin m) → ℝ) (j : Fin m) := ∑ s, if j ∈ s then p s else 0

private lemma swap (p : Finset (Fin m) → ℝ) (f : Fin m → ℝ) :
    ∑ s, p s * ∑ j ∈ s, f j = ∑ j, marginal p j * f j := by
  simp only [marginal,sum_mul,ite_mul,zero_mul]
  rw [sum_comm (s := univ) (t := univ) (f := fun j s => if j ∈ s then p s*f j else 0)]
  apply sum_congr rfl
  intro s _
  rw [← sum_filter,filter_mem_eq_inter,univ_inter,mul_sum]

private lemma centered (k : Finset (Fin m) → ℝ) (hk : ∑ s, k s = 0) (x : E) (d : ℝ) :
    ∑ s, k s * score v s d x = ∑ j, marginal k j * (⟪v j,x⟫^2/d) := by
  simp only [score,mul_sub,sum_sub_distrib,← sum_mul,hk,zero_mul,sub_zero,sum_div]
  exact swap k _

private lemma projected_bound (hd : 0 < d) (y z x : E) (hy : ‖y‖ = 1) (hx : ‖x‖ = 1)
    (ho : ⟪y,z⟫ = 0) (hz : ‖z‖^2 ≤ ⟪x,z⟫) : ‖z‖^2/d ≤ (1-⟪x,y⟫^2)/d := by
  apply div_le_div_of_nonneg_right _ hd.le
  have h := sq_nonneg ‖x-⟪y,x⟫ • y-z‖
  rw [norm_sub_sq_real,projected _ _ hy,hx,one_pow,inner_sub_left,real_inner_smul_left,ho] at h
  linarith

private lemma lower (hd : 0 < d) (hv : ∀ j, ‖v j‖ = 1)
    (J D : Finset (Fin m)) (y : E) (u : Fin m → E) (hy : ‖y‖ = 1)
    (hu : ∀ i, ⟪y,u i⟫ = 0) (hb : ∀ x : E, (∑ i ∈ J, ⟪x,u i⟫^2)/d ≤ ‖x‖^2)
    (hdel : ∀ j ∈ D, ∀ i, ⟪v j,u i⟫ = 0) (hu' : ∀ i, ‖u i‖^2 ≤ ⟪v i,u i⟫)
    (k : Fin m → Finset (Fin m) → ℝ) {a : ℝ} (ha : 0 ≤ a) (C err : Fin m → ℝ)
    (hC : ∀ j ∈ J, 0 ≤ C j) (he : ∀ j, 0 ≤ err j)
    (hzero : ∀ i ∈ J, ∑ s, k i s = 0)
    (hpair : ∀ i ∈ J, ∀ j ∉ D, (if i = j then C j else 0) - err j ≤ marginal (k i) j) :
    (∑ i ∈ J, saving a (C i) (wt v y d i)) + a*((∑ i ∈ J, ‖u i‖^2)/d)
        - (∑ j, err j * wt v y d j) ≤
      ∑ s, (∑ i ∈ J, k i s * score v s d (u i))/d := by
  let X := fun i j => ⟪v j,u i⟫^2/d/d
  have hx (i j) : 0 ≤ X i j := div_nonneg (div_nonneg (sq_nonneg _) hd.le) hd.le
  have hk (i) (hi : i ∈ J) (j) :
      (if i = j then C j else 0)*X i j - err j*X i j ≤ marginal (k i) j*X i j := by
    by_cases hj : j ∈ D
    · simp [X,hdel j hj]
    rw [← sub_mul]
    exact mul_le_mul_of_nonneg_right (hpair i hi j hj) (hx i j)
  have hw (j) : ∑ i ∈ J, X i j ≤ wt v y d j := by
    simp only [X,← sum_div,wt]
    apply div_le_div_of_nonneg_right _ hd.le
    simpa only [hv,one_pow] using bessel J y u hy hu hb (v j)
  have hdg (i) (hi : i ∈ J) :
      saving a (C i) (wt v y d i) + a*(‖u i‖^2/d) ≤ C i*X i i := by
    apply (saving_le ha (hC _ hi) (projected_bound hd y _ _ hy (hv _) (hu i) (hu' i))).trans
    have hs := pow_le_pow_left₀ (sq_nonneg _) (hu' i) 2
    apply mul_le_mul_of_nonneg_left _ (hC _ hi)
    unfold X
    field_simp
    simpa only [← pow_mul] using hs
  have heq : (∑ s, (∑ i ∈ J, k i s * score v s d (u i))/d) =
      ∑ i ∈ J, ∑ j, marginal (k i) j * X i j := by
    rw [← sum_div,sum_comm,sum_div]
    apply sum_congr rfl
    intro i hi
    rw [centered v _ (hzero i hi)]
    simp only [X,sum_div,mul_div_assoc]
  rw [heq,sum_div,mul_sum,← sum_add_distrib]
  refine le_trans (sub_le_sub (sum_le_sum hdg) (sum_le_sum (s := univ)
    (fun j _ => mul_le_mul_of_nonneg_left (hw j) (he j)))) ?_
  simp only [mul_sum]
  rw [sum_comm (s := univ) (t := J),← sum_sub_distrib]
  apply sum_le_sum
  intro i hi
  apply le_trans _ (sum_le_sum fun j _ => hk i hi j)
  simp [sum_sub_distrib,ite_mul]

/-- Conditional probabilities of the hit patterns and centered masses of
the two-sided zonal tests, grouped by the very same hit patterns. -/
structure PairLaw (J D : Finset (Fin m)) (P : ℝ) (C err prob : Fin m → ℝ)
    (p : Finset (Fin m) → ℝ) : Prop where
  nonneg : ∀ s, 0 ≤ p s
  total : ∑ s, p s = 1
  hit : ∀ j, marginal p j = prob j
  diag : ∀ j ∈ J, 0 ≤ C j
  cost : ∀ j, 0 ≤ err j
  test : ∃ k : Fin m → Finset (Fin m) → ℝ,
    (∀ i ∈ J, ∀ s, -P*p s ≤ k i s ∧ k i s ≤ (1-P)*p s) ∧
    (∀ i ∈ J, ∑ s, k i s = 0) ∧
    ∀ i ∈ J, ∀ j ∉ D, (if i = j then C j else 0) - err j ≤ marginal (k i) j

variable {a t h P : ℝ}

/-- All coordinates in this formula are on the *unit* sphere. `prob` is
the conditional hit probability, `C` the diagonal covariance, and `err`
the off-diagonal error (zero at the deleted sites). -/
def intensity (d t h a P : ℝ) (C err prob : ℝ → ℝ) (x : ℝ) :=
  let w := (1-x^2)/d
  (if t ≤ x ∧ x < h then saving a (C x) w else 0) -
    (if h ≤ x then a else 0) - err x*w - (1-P)*(prob x*w)

def high (h : ℝ) (y : E) := univ.filter fun j => h ≤ ⟪v j,y⟫
def strip (t h : ℝ) (y : E) := high v t y \ high v h y

private lemma intensity_sum (y : E) (d t h a P : ℝ) (C err prob : ℝ → ℝ) :
    (∑ j, intensity d t h a P C err prob ⟪v j,y⟫) =
      (∑ i ∈ strip v t h y, saving a (C ⟪v i,y⟫) (wt v y d i)) -
      a*(high v h y).card - (∑ j, err ⟪v j,y⟫*wt v y d j) -
      (1-P)*(∑ j, prob ⟪v j,y⟫*wt v y d j) := by
  have he : strip v t h y = univ.filter fun j => t ≤ ⟪v j,y⟫ ∧ ⟪v j,y⟫ < h := by
    ext j
    simp [strip,high]
  rw [he]
  simp only [intensity,sum_sub_distrib,← mul_sum,← sum_filter,high,wt]
  rw [sum_const,nsmul_eq_mul,mul_comm _ a]

variable [FiniteDimensional ℝ E]

/-- Conditional test at a fixed pole. There is no spectral or clipping
assumption in the input, only the finite probability law and pair bounds. -/
theorem conditional (hd : 0 < d) (hn : 0 < (n:ℝ)) (hv : ∀ j, ‖v j‖ = 1)
    (ha : 0 ≤ a) (hP : 0 ≤ P) (hP' : P ≤ 1) (ht : t ≤ h)
    (y : E) (hy : ‖y‖ = 1) (C err prob : ℝ → ℝ) (p : Finset (Fin m) → ℝ)
    (law : PairLaw (strip v t h y) (high v h y) P (fun j => C ⟪v j,y⟫)
      (fun j => err ⟪v j,y⟫) (fun j => prob ⟪v j,y⟫) p) :
    (∑ j, intensity d t h a P C err prob ⟪v j,y⟫) + (1-P+a)*(n-1:ℝ) ≤
      (∑ s, p s*(n*capDeficit o v d s)) + a*(n*capDeficit o v d (high v t y)) := by
  let J := strip v t h y
  let D := high v h y
  have hD : D ⊆ high v t y := by
    intro i hi
    exact mem_filter.mpr ⟨mem_univ _,ht.trans (mem_filter.mp hi).2⟩
  obtain ⟨u,hu,ho,hd',hb,hclip⟩ := site_clip o v _ D hD y d hn
  obtain ⟨k,hk,hzero,hpair⟩ := law.test
  have hl := lower v hd hv J D y u hy ho hb hd' hu k ha
    (fun j => C ⟪v j,y⟫) (fun j => err ⟪v j,y⟫) law.diag law.cost hzero hpair
  have hupp := sum_le_sum (s := univ) fun s _ =>
    upper o v hd hn hv J s y u hy ho hb (fun i => k i s) hP hP' (law.nonneg s)
      (fun i hi => hk i hi s)
  have he : (∑ s, (1-P)*p s*((∑ j ∈ s, wt v y d j)-(n-1:ℝ))) =
      (1-P)*((∑ j, prob ⟪v j,y⟫ * wt v y d j)-(n-1:ℝ)) := by
    simp only [mul_assoc,← mul_sum,mul_sub,sum_sub_distrib,← sum_mul,law.total,one_mul,
      swap,law.hit]
  rw [sum_add_distrib,he] at hupp
  rw [intensity_sum]
  change (n:ℝ)-1-D.card-n*capDeficit o v d (high v t y) ≤ (∑ i ∈ J, ‖u i‖^2)/d at hclip
  have hh := hl.trans hupp
  unfold J at hh
  unfold J D at hclip
  linarith only [hh,mul_le_mul_of_nonneg_left hclip ha]

variable [MeasurableSpace E] [BorelSpace E]

def coord (u x : E) := ⟪u,NormedSpace.normalize x⟫

/-- The scalar coordinate distribution, pinned down by `zonal_tail`. -/
def zonal (u : E) := (stdGaussian E).map (coord u)

private lemma coord_meas (u : E) : Measurable (coord u) := by
  unfold coord NormedSpace.normalize
  fun_prop

private lemma ae_nz [Nontrivial E] : ∀ᵐ x ∂stdGaussian E, x ≠ 0 := by
  have h : stdGaussian E ≪ (volume : Measure E) := by
    rw [Axial.gaussian_density]
    exact withDensity_absolutelyContinuous _ _
  exact h.ae_le (show ∀ᵐ x : E ∂volume, x ≠ 0 by rw [ae_iff]; simp)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma coord_iff (u x : E) (hx : x ≠ 0) (t : ℝ) :
    t ≤ coord u x ↔ x ∈ hit t u := by
  change _ ↔ t*‖x‖ ≤ ⟪u,x⟫
  rw [coord,NormedSpace.normalize,real_inner_smul_right,inv_mul_eq_div,le_div_iff₀ (norm_pos_iff.mpr hx)]

private lemma zonal_Ici (u : E) (hu : ‖u‖ = 1) (t : ℝ) :
    zonal u (Set.Ici t) = stdGaussian E (hit t u) := by
  have : Nontrivial E := ⟨u,0,norm_ne_zero_iff.mp (by rw [hu]; norm_num)⟩
  rw [zonal,Measure.map_apply (coord_meas u) measurableSet_Ici]
  apply measure_congr
  filter_upwards [ae_nz] with x hx
  exact coord_iff u x hx t

theorem zonal_tail (hn : 3 < (n:ℝ)) (hd : finrank ℝ E = n) (u : E) (hu : ‖u‖ = 1)
    (ht : t ∈ SignedTangent.band n) :
    (zonal u).real (Set.Ici (t/√(n:ℝ))) = SignedCutoff.sphericalTail n t := by
  rw [Measure.real_def,zonal_Ici u hu]
  exact SignedCutoff.gaussian_hit hn hd hu ht

private lemma zonal_eq {u w : E} (hu : ‖u‖ = 1) (hw : ‖w‖ = 1) : zonal u = zonal w := by
  have : IsFiniteMeasure (zonal u) := by unfold zonal; infer_instance
  apply Measure.ext_of_Ici
  intro z
  rw [zonal_Ici u hu,zonal_Ici w hw,Axial.gaussian_hit_eq (hu.trans hw.symm)]

/-- Only the hit-pattern marginal of the second sphere has to agree with
the original sphere. No measurable choice of clipping matrices is needed. -/
structure Coupling (v : Fin m → E) (t h P : ℝ) (C err prob : ℝ → ℝ)
    (p : E → Finset (Fin m) → ℝ) : Prop where
  integrable : ∀ s, Integrable (fun x => p x s) (stdGaussian E)
  marginal : ∀ s, (∫ x, p x s ∂stdGaussian E) = (stdGaussian E).real {x | pattern v t x = s}
  conditional : ∀ᵐ x ∂stdGaussian E, let y := NormedSpace.normalize x
    PairLaw (strip v t h y) (high v h y) P (fun j => C ⟪v j,y⟫)
      (fun j => err ⟪v j,y⟫) (fun j => prob ⟪v j,y⟫) (p x)

private lemma marginal_mean (C err prob : ℝ → ℝ) (p : E → Finset (Fin m) → ℝ)
    (law : Coupling v t h P C err prob p) (g : Finset (Fin m) → ℝ) :
    (∫ x, ∑ s, p x s*g s ∂stdGaussian E) = ∫ x, g (pattern v t x) ∂stdGaussian E := by
  have hs := fun s => pattern_measurable v t s
  have he : (fun x => g (pattern v t x)) = fun x =>
      ∑ s, {z | pattern v t z = s}.indicator (fun _ => g s) x := by
    funext x
    simp [Set.indicator]
  rw [he,integral_finsetSum _ (fun s _ => (law.integrable s).mul_const _),
    integral_finsetSum _ (fun s _ => (integrable_const _).indicator (hs s))]
  exact sum_congr rfl fun s _ => by
    rw [integral_mul_const,law.marginal,integral_indicator (hs s),setIntegral_const,smul_eq_mul]

/-- Reduction to a single one-dimensional integral and a zonal pair law.
Here `t` and `h` are both unit-sphere thresholds. -/
theorem expectedFrame_lower (hd : 0 < d) (hn : 0 < (n:ℝ)) (hv : ∀ j, ‖v j‖ = 1)
    (ha : 0 ≤ a) (hP : 0 ≤ P) (hP' : P ≤ 1) (ht : t ≤ h)
    (u : E) (hu : ‖u‖ = 1) (C err prob : ℝ → ℝ) (p : E → Finset (Fin m) → ℝ)
    (law : Coupling v t h P C err prob p)
    (hi : Integrable (intensity d t h a P C err prob) (zonal u)) :
    m * (∫ x, intensity d t h a P C err prob x ∂zonal u) + (1-P+a)*(n-1:ℝ) ≤
      (1+a)*n*expectedFrame (stdGaussian E) o v d t := by
  have : Nontrivial E := ⟨u,0,norm_ne_zero_iff.mp (by rw [hu]; norm_num)⟩
  let f := intensity d t h a P C err prob
  let g := fun s => (n:ℝ)*capDeficit o v d s
  have hif (j : Fin m) : Integrable (fun x => f (coord (v j) x)) (stdGaussian E) := by
    have hfi : Integrable f (zonal (v j)) := (zonal_eq hu (hv j)) ▸ hi
    exact hfi.comp_measurable (coord_meas _)
  have hef (j : Fin m) : (∫ x, f (coord (v j) x) ∂stdGaussian E) = ∫ z, f z ∂zonal u := by
    rw [zonal_eq hu (hv j)]
    exact (integral_map (coord_meas _).aemeasurable
      (show Integrable f (zonal (v j)) from (zonal_eq hu (hv j)) ▸ hi).aestronglyMeasurable).symm
  have hig := pattern_integrable (μ := stdGaussian E) v t g
  have hip := integrable_finsetSum univ (fun s _ => (law.integrable s).mul_const (g s))
  have hif' := integrable_finsetSum univ (fun j _ => hif j)
  have he : ∀ᵐ x ∂stdGaussian E, (∑ j, f (coord (v j) x)) + (1-P+a)*(n-1:ℝ) ≤
      (∑ s, p x s*g s) + a*g (pattern v t x) := by
    filter_upwards [law.conditional,ae_nz] with x hx hx'
    have hs : pattern v t x = high v t (NormedSpace.normalize x) := by
      ext j
      simp only [pattern,high,mem_filter,mem_univ,true_and]
      exact (coord_iff (v j) x hx' t).symm
    rw [hs]
    exact conditional o v hd hn hv ha hP hP' ht _ (NormedSpace.norm_normalize hx') _ _ _ _ hx
  have H := integral_mono_ae (hif'.add (integrable_const ((1-P+a)*(n-1:ℝ))))
    (hip.add (hig.const_mul a)) he
  simp only [Pi.add_apply] at H
  rw [integral_add hif' (integrable_const _),integral_const,integral_add hip (hig.const_mul a),
    integral_const_mul,marginal_mean v C err prob p law g,integral_finsetSum _ (fun j _ => hif j)] at H
  simp only [hef,g,integral_const_mul,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
    probReal_univ,one_smul] at H
  unfold expectedFrame
  linarith only [H]

section Spheres
open NormedSpace Axial
local notation "normalize" => NormedSpace.normalize

omit [FiniteDimensional ℝ E] in
private lemma norm_meas : Measurable (normalize : E → E) := by unfold NormedSpace.normalize; fun_prop

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma normal_rot (e : E ≃ₗᵢ[ℝ] E) (x : E) : normalize (e x) = e (normalize x) := by
  rw [NormedSpace.normalize,NormedSpace.normalize,map_smul,e.norm_map]

private lemma sphere_unique (μ ν : Measure E) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hu : ∀ᵐ x ∂μ, ‖x‖ = 1) (hv : ∀ᵐ x ∂ν, ‖x‖ = 1)
    (hm : ∀ e : E ≃ₗᵢ[ℝ] E, μ.map e = μ) (hn : ∀ e : E ≃ₗᵢ[ℝ] E, ν.map e = ν) : μ = ν := by
  have he (ρ : Measure E) [IsProbabilityMeasure ρ] (hρ : ∀ e : E ≃ₗᵢ[ℝ] E, ρ.map e = ρ)
      {u w : E} (h : ‖u‖ = ‖w‖) : charFun ρ u = charFun ρ w := by
    let e := (ℝ ∙ (u-w))ᗮ.reflection
    have het : e u = w := Submodule.reflection_sub h
    conv_rhs => rw [← hρ e,charFun_apply,integral_map e.continuous.measurable.aemeasurable
      (by fun_prop),← het]
    simp only [e.inner_map_map,charFun_apply]
  apply Measure.ext_of_charFun
  funext z
  let f := fun x y : E => Complex.exp (↑(‖z‖*⟪x,y⟫)*Complex.I)
  have hf : Integrable (Function.uncurry f) (μ.prod ν) := by
    apply (integrable_const (1:ℝ)).mono'
    · unfold Function.uncurry f
      fun_prop
    exact Filter.Eventually.of_forall fun _ => (Complex.norm_exp_ofReal_mul_I _).le
  calc
    _ = ∫ y, ∫ x, f x y ∂μ ∂ν := by
      conv_lhs => rw [← show (∫ _ : E, charFun μ z ∂ν) = charFun μ z by simp]
      apply integral_congr_ae
      filter_upwards [hv] with y hy
      rw [he μ hm (show ‖z‖ = ‖‖z‖ • y‖ by simp [norm_smul,hy]),charFun_apply]
      simp only [f,real_inner_smul_right]
    _ = ∫ x, ∫ y, f x y ∂ν ∂μ := (integral_integral_swap hf).symm
    _ = _ := by
      conv_rhs => rw [← show (∫ _ : E, charFun ν z ∂μ) = charFun ν z by simp]
      apply integral_congr_ae
      filter_upwards [hu] with x hx
      rw [he ν hn (show ‖z‖ = ‖‖z‖ • x‖ by simp [norm_smul,hx]),charFun_apply]
      simp only [f,real_inner_smul_right,real_inner_comm x]

variable {l r : ℝ}

omit [MeasurableSpace E] [BorelSpace E] in
private lemma transverse_nontrivial (hn : 1 < finrank ℝ E) {y : E} (hy : ‖y‖ = 1) :
    Nontrivial (ℝ ∙ y)ᗮ := by
  apply (Module.finrank_pos_iff (R := ℝ)).mp
  have h := (ℝ ∙ y).finrank_add_finrank_orthogonal
  rw [finrank_span_singleton (norm_ne_zero_iff.mp (by rw [hy]; norm_num))] at h
  omega

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma direction_split {y : E} (hy : ‖y‖ = 1) (w : (ℝ ∙ y)ᗮ) (z : ℝ) :
    direction y ((w:E)+z • y) = (↑(normalize w):E) := by
  have h := Submodule.mem_orthogonal_singleton_iff_inner_right.mp w.property
  rw [direction,inner_add_right,h,real_inner_smul_right,real_inner_self_eq_norm_sq,hy,one_pow,
    mul_one,zero_add,add_sub_cancel_right]
  rfl

private lemma direction_unit (hn : 1 < finrank ℝ E) {y : E} (hy : ‖y‖ = 1) :
    ∀ᵐ w ∂stdGaussian E, ‖direction y w‖ = 1 := by
  have : Nontrivial (ℝ ∙ y)ᗮ := transverse_nontrivial hn hy
  have h := gaussian_split hy
  rw [← h.map_eq,ae_map_iff h.measurable.aemeasurable (measurableSet_eq_fun
    (show Measurable (fun w => ‖direction y w‖) by unfold direction NormedSpace.normalize; fun_prop)
    measurable_const)]
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae ae_nz] with p hp
  rw [direction_split hy]
  exact norm_normalize (x := p.1) hp

/-- Correlated pole and transverse displacement, both generated by ordinary
independent Gaussians. The coefficients obey `l²+r²=1`. -/
def rotate (l r : ℝ) (p : E × E) :=
  l • normalize p.1 + r • direction (normalize p.1) p.2

private lemma rotate_meas (l r : ℝ) : Measurable (rotate (E := E) l r) := by
  unfold rotate direction NormedSpace.normalize
  fun_prop

private lemma rotate_law [Nontrivial E] (hn : 1 < finrank ℝ E) (hl : l^2+r^2 = 1) :
    ((stdGaussian E).prod (stdGaussian E)).map (rotate l r) = (stdGaussian E).map normalize := by
  let μ := stdGaussian E
  have h := rotate_meas (E := E) l r
  have hm := norm_meas (E := E)
  have : IsProbabilityMeasure ((μ.prod μ).map (rotate l r)) :=
    ⟨by rw [Measure.map_apply h MeasurableSet.univ,Set.preimage_univ,measure_univ]⟩
  have : IsProbabilityMeasure (μ.map normalize) :=
    ⟨by rw [Measure.map_apply hm MeasurableSet.univ,Set.preimage_univ,measure_univ]⟩
  change (μ.prod μ).map (rotate l r) = μ.map normalize
  apply sphere_unique
  · rw [ae_map_iff h.aemeasurable (measurableSet_eq_fun measurable_norm measurable_const)]
    apply (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun h.norm measurable_const)).mpr
    filter_upwards [ae_nz] with x hx
    have hy := norm_normalize hx
    filter_upwards [direction_unit hn hy] with w hw
    let y := normalize x
    have ho : ⟪y,direction y w⟫ = 0 := by
      rw [direction,NormedSpace.normalize,real_inner_smul_right,inner_sub_right,real_inner_smul_right,
        real_inner_self_eq_norm_sq,show ‖y‖ = 1 from hy]
      ring
    change ‖l • y + r • direction y w‖ = 1
    rw [← sqrt_sq (norm_nonneg _),norm_add_sq_real,norm_smul,norm_smul,real_inner_smul_left,
      real_inner_smul_right,ho,Real.norm_eq_abs,Real.norm_eq_abs,show ‖y‖ = 1 from hy,
      show ‖direction y w‖ = 1 from hw,mul_one,mul_one,sq_abs,sq_abs]
    simp [hl]
  · rw [ae_map_iff hm.aemeasurable (measurableSet_eq_fun measurable_norm measurable_const)]
    exact ae_nz.mono fun _ hx => norm_normalize hx
  · intro e
    have he : (μ.prod μ).map (Prod.map e e) = μ.prod μ := by
      rw [← Measure.map_prod_map _ _ e.continuous.measurable e.continuous.measurable]
      simp only [μ,stdGaussian_map]
    have he' : e ∘ rotate l r = rotate l r ∘ Prod.map e e := by
      funext p
      simp only [Function.comp_apply,rotate,Prod.map_fst,Prod.map_snd,direction,
        normal_rot,e.inner_map_map,map_add,map_smul]
      rw [← map_smul e ⟪normalize p.1,p.2⟫,← map_sub,normal_rot]
    rw [Measure.map_map e.continuous.measurable h,he',← Measure.map_map h
      (e.continuous.measurable.prodMap e.continuous.measurable),he]
  · intro e
    have he : e ∘ normalize = normalize ∘ e := funext fun x => (normal_rot e x).symm
    rw [Measure.map_map e.continuous.measurable hm,he,← Measure.map_map hm e.continuous.measurable,
      show μ.map e = μ from stdGaussian_map e]

/-- Frequencies on a measurable finite partition. -/
private lemma events {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (B : Ω → Finset (Fin m)) (hm : ∀ s, MeasurableSet {x | B x = s})
    (S : Fin m → Set Ω) (J D : Finset (Fin m)) (P : ℝ) (C err prob : Fin m → ℝ)
    (hC : ∀ j ∈ J, 0 ≤ C j) (he : ∀ j, 0 ≤ err j)
    (hs : ∀ i ∈ J, MeasurableSet (S i)) (hp : ∀ i ∈ J, μ.real (S i) = P)
    (hq : ∀ j, μ.real {x | j ∈ B x} = prob j)
    (hk : ∀ i ∈ J, ∀ j ∉ D, (if i = j then C j else 0) - err j ≤
      μ.real (S i ∩ {x | j ∈ B x}) - P * prob j) :
    PairLaw J D P C err prob (fun s => μ.real {x | B x = s}) := by
  let p := fun s => μ.real {x | B x = s}
  let q := fun (A : Set Ω) s => μ.real (A ∩ {x | B x = s})
  have hsum (A : Set Ω) (ha : MeasurableSet A) :
      (∑ s, q A s) = μ.real A ∧ ∀ j, marginal (q A) j = μ.real (A ∩ {x | j ∈ B x}) := by
    have h (T : Finset (Finset (Fin m))) :
        (∑ s ∈ T, q A s) = μ.real (A ∩ {x | B x ∈ T}) := by
      have hd : (T : Set (Finset (Fin m))).PairwiseDisjoint (fun s => A ∩ {x | B x = s}) := by
        intro s _ t _ h
        exact Set.disjoint_left.mpr fun _ hx hy => h (hx.2.symm.trans hy.2)
      rw [← measureReal_biUnion_finset hd (fun s _ => ha.inter (hm s))]
      congr 1
      ext x
      simp [and_comm]
    constructor
    · simpa using h univ
    intro j
    rw [marginal,← sum_filter,h]
    simp
  have hpq : p = q Set.univ := by funext s; simp [p,q]
  have htot : ∑ s, p s = 1 := by rw [hpq,(hsum _ MeasurableSet.univ).1]; simp
  have hprob (j) : marginal p j = prob j := by
    rw [hpq,(hsum _ MeasurableSet.univ).2,Set.univ_inter,hq]
  refine ⟨fun _ => measureReal_nonneg,htot,hprob,hC,he,
    fun i s => q (S i) s - P*p s,?_,?_,?_⟩
  · intro i _ s
    change -P*p s ≤ _ ∧ _ ≤ (1-P)*p s
    have h0 : 0 ≤ q (S i) s := measureReal_nonneg
    have h1 : q (S i) s ≤ p s := measureReal_mono Set.inter_subset_right
    constructor <;> linarith
  · intro i hi
    rw [sum_sub_distrib,← mul_sum,htot,(hsum _ (hs i hi)).1,hp _ hi,mul_one,sub_self]
  intro i hi j hj
  have h := hk i hi j hj
  rw [← (hsum _ (hs i hi)).2,← hprob j] at h
  apply h.trans_eq
  simp only [marginal,← sum_filter,sum_sub_distrib,mul_sum]

private def kernel (l r t : ℝ) (x : E) (s : Finset (Fin m)) :=
  (stdGaussian E).real {w | pattern v t (rotate l r (x,w)) = s}

private lemma kernel_law [Nontrivial E] (hn : 1 < finrank ℝ E) (hl : l^2+r^2 = 1)
    (t : ℝ) (s : Finset (Fin m)) :
    Integrable (fun x => kernel v l r t x s) (stdGaussian E) ∧
    (∫ x, kernel v l r t x s ∂stdGaussian E) = (stdGaussian E).real {x | pattern v t x = s} := by
  let A := {x | pattern v t x = s}
  have ha : MeasurableSet A := pattern_measurable _ _ _
  have hm := rotate_meas (E := E) l r
  have hs := hm ha
  have he (x : E) : kernel v l r t x s =
      ∫ w, A.indicator (1 : E → ℝ) (rotate l r (x,w)) ∂stdGaussian E := by
    exact (integral_indicator_one (μ := stdGaussian E)
      ((measurable_const (a := x) |>.prodMk measurable_id) hs)).symm
  have hi : Integrable (fun p : E × E => A.indicator (1 : E → ℝ) (rotate l r p))
      ((stdGaussian E).prod (stdGaussian E)) := by
    exact (integrable_const (1:ℝ)).indicator hs
  simp_rw [he]
  refine ⟨hi.integral_prod_left,?_⟩
  rw [← integral_prod _ hi,← integral_map hm.aemeasurable
    (show Measurable (A.indicator (1 : E → ℝ)) from measurable_const.indicator ha).aestronglyMeasurable,
    rotate_law hn hl,integral_indicator_one ha,Measure.real_def,
    Measure.map_apply norm_meas ha]
  apply measureReal_congr
  filter_upwards [ae_nz] with x hx
  have hpat : pattern v t (normalize x) = pattern v t x := by
    ext j
    simp only [pattern,mem_filter,mem_univ,true_and,norm_normalize hx,mul_one]
    exact coord_iff (v j) x hx t
  exact iff_of_eq (congrArg (· = s) hpat)

/-- One- and two-sided caps in unit-sphere coordinates. -/
def cap (b : E) (s : ℝ) := {x | s ≤ coord b x}
def side (b : E) (s : ℝ) := {x | s ≤ |coord b x|}

private lemma cap_meas (b : E) (s : ℝ) : MeasurableSet (cap b s) :=
  measurableSet_le measurable_const (coord_meas b)

private lemma side_meas (b : E) (s : ℝ) : MeasurableSet (side b s) :=
  measurableSet_le measurable_const (continuous_abs.measurable.comp (coord_meas b))

private lemma side_twice (b : E) {s : ℝ} (hs : 0 < s) (A : Set E)
    (hA : MeasurableSet A) (he : ∀ x, -x ∈ A ↔ x ∈ A) :
    (stdGaussian E).real (A ∩ side b s) = 2*(stdGaussian E).real (A ∩ cap b s) := by
  let e := LinearIsometryEquiv.neg ℝ (E := E)
  let U := A ∩ cap b s
  have hu : MeasurableSet U := hA.inter (cap_meas b s)
  have hneg (x : E) : e x ∈ U ↔ x ∈ A ∧ s ≤ -coord b x := by
    change -x ∈ A ∧ s ≤ coord b (-x) ↔ _
    rw [he,coord,NormedSpace.normalize,norm_neg,smul_neg,inner_neg_right]
    rfl
  have hd : Disjoint U (e ⁻¹' U) := by
    apply Set.disjoint_left.mpr
    intro x hx hx'
    have h : s ≤ coord b x := hx.2
    linarith [(hneg x).mp hx' |>.2]
  have hun : A ∩ side b s = U ∪ e ⁻¹' U := by
    ext x
    change x ∈ A ∧ s ≤ |coord b x| ↔ (x ∈ A ∧ s ≤ coord b x) ∨ e x ∈ U
    rw [show |coord b x| = max (coord b x) (-coord b x) by rfl,le_max_iff,hneg,and_or_left]
  rw [hun,measureReal_union hd (hu.preimage e.continuous.measurable),Measure.real_def,
    Measure.real_def,← Measure.map_apply e.continuous.measurable hu,stdGaussian_map,two_mul]

private lemma side_eq (b : E) {s : ℝ} (hs : 0 < s) :
    (stdGaussian E).real (side b s) = 2*(stdGaussian E).real (cap b s) := by
  simpa using side_twice b hs Set.univ MeasurableSet.univ (by simp)

private lemma diag_eq (b : E) {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (hp : (stdGaussian E).real (side b s) = P) (hq : (stdGaussian E).real (cap b t) = a) :
    (stdGaussian E).real (side b s ∩ cap b t) - P*a = min ((1-P)*a) (P*(1/2-a)) := by
  have h := (side_eq b hs).symm.trans hp
  have he : side b s ∩ cap b t = cap b (max s t) := by
    ext x
    change s ≤ |coord b x| ∧ t ≤ coord b x ↔ max s t ≤ coord b x
    rw [max_le_iff]
    exact and_congr_left (by intro hx; rw [abs_of_pos (ht.trans_le hx)])
  rw [he]
  rcases le_total s t with hst|hst
  · have hle := measureReal_mono (μ := stdGaussian E)
      (show cap b t ⊆ cap b s from fun _ hz => hst.trans hz)
    rw [max_eq_right hst,hq,min_eq_left] <;> linarith
  have hle := measureReal_mono (μ := stdGaussian E)
    (show cap b s ⊆ cap b t from fun _ hz => hst.trans hz)
  rw [max_eq_left hst,min_eq_right] <;> linarith

/-- Rearrangement on a plane without disintegrating the angle: in the
region `B²+C² ≥ t²+s²` the perpendicular caps cover the region, and
outside it they have disjoint interiors. Reflection preserves this region. -/
private lemma plane (a b c : E) (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hc : ‖c‖ = 1)
    (ho : ⟪b,c⟫ = 0) (l r : ℝ) (h : a = l • b + r • c)
    {s t : ℝ} (hs : 0 < s) (ht : 0 < t) :
    (stdGaussian E).real (side c s ∩ cap b t) ≤
      (stdGaussian E).real (side a s ∩ cap b t) := by
  let e := (ℝ ∙ (a-c))ᗮ.reflection
  have he : e a = c := Submodule.reflection_sub (ha.trans hc.symm)
  have hn (w : E) : ⟪b,e w⟫^2 + ⟪c,e w⟫^2 = ⟪b,w⟫^2 + ⟪c,w⟫^2 := by
    have hnorm (p : E) : ‖p - ⟪b,p⟫ • b - ⟪c,p⟫ • c‖^2 =
        ‖p‖^2 - ⟪b,p⟫^2 - ⟪c,p⟫^2 := by
      rw [norm_sub_sq_real,norm_sub_sq_real,norm_smul,norm_smul,hb,hc,Real.norm_eq_abs,
        Real.norm_eq_abs,mul_one,mul_one,sq_abs,sq_abs,real_inner_smul_right,
        real_inner_smul_right,inner_sub_left,real_inner_smul_left,ho,real_inner_comm b p,
        real_inner_comm c p]
      ring
    have aux (p : E) : ⟪b,e p⟫^2 + ⟪c,e p⟫^2 ≤ ⟪b,p⟫^2 + ⟪c,p⟫^2 := by
      let q := p - ⟪b,p⟫ • b - ⟪c,p⟫ • c
      have hbq : ⟪b,q⟫ = 0 := by
        simp [q,inner_sub_right,real_inner_smul_right,hb,ho]
      have hcq : ⟪c,q⟫ = 0 := by
        simp [q,inner_sub_right,real_inner_smul_right,hc,
          real_inner_comm b c,ho]
      have hqe : e q = q := by
        apply Submodule.reflection_mem_subspace_eq_self
        apply Submodule.mem_orthogonal_singleton_iff_inner_right.mpr
        rw [inner_sub_left,h,inner_add_left,real_inner_smul_left,real_inner_smul_left,hbq,hcq]
        ring
      have hq : ‖q‖^2 = ‖p‖^2 - ⟪b,p⟫^2 - ⟪c,p⟫^2 := hnorm p
      have htest := sq_nonneg ‖e p - ⟪b,e p⟫ • b - ⟪c,e p⟫ • c-q‖
      rw [norm_sub_sq_real,hnorm,inner_sub_left,inner_sub_left,real_inner_smul_left,
        real_inner_smul_left,hbq,hcq,e.norm_map,← hqe,e.inner_map_map,e.norm_map] at htest
      have heq : ⟪p,q⟫ = ‖q‖^2 := by
        rw [← real_inner_self_eq_norm_sq]
        conv_rhs => lhs; unfold q
        rw [inner_sub_left,inner_sub_left,real_inner_smul_left,real_inner_smul_left,hbq,hcq]
        ring
      linarith
    have hx := aux (e w)
    rw [show e (e w) = w from Submodule.reflection_reflection _ _] at hx
    exact le_antisymm (aux w) hx
  let U := {x | t^2+s^2 ≤ coord b x ^ 2 + coord c x ^ 2}
  have hu : MeasurableSet U :=
    measurableSet_le measurable_const (((coord_meas b).pow_const 2).add ((coord_meas c).pow_const 2))
  have hu' : e ⁻¹' (side c s ∩ U) = side a s ∩ U := by
    ext x
    change s ≤ |coord c (e x)| ∧ t^2+s^2 ≤ coord b (e x)^2+coord c (e x)^2 ↔ _
    unfold coord
    rw [normal_rot,hn,← he,e.inner_map_map,he]
    exact Iff.rfl
  have hs' : (stdGaussian E).real (side a s ∩ U) = (stdGaussian E).real (side c s ∩ U) := by
    rw [← hu',Measure.real_def,← Measure.map_apply e.continuous.measurable
      ((side_meas _ _).inter hu),stdGaussian_map]; rfl
  have hcup : (side c s ∩ U) ∪ (side b t ∩ U) = U := by
    ext x
    change (s ≤ |coord c x| ∧ x ∈ U) ∨ (t ≤ |coord b x| ∧ x ∈ U) ↔ x ∈ U
    rw [← or_and_right,and_iff_right_iff_imp]
    intro hx
    change t^2+s^2 ≤ coord b x^2+coord c x^2 at hx
    by_contra! hlt
    nlinarith [sq_abs (coord b x),sq_abs (coord c x),abs_nonneg (coord b x),abs_nonneg (coord c x)]
  have hcap : (side c s ∩ U) ∩ (side b t ∩ U) = side c s ∩ side b t := by
    ext x
    refine ⟨fun h => ⟨h.1.1,h.2.1⟩,fun hx => ?_⟩
    have hux : x ∈ U := by
      change t^2+s^2 ≤ coord b x^2+coord c x^2
      simpa only [sq_abs] using add_le_add (pow_le_pow_left₀ ht.le hx.2 2)
        (pow_le_pow_left₀ hs.le hx.1 2)
    exact ⟨⟨hx.1,hux⟩,hx.2,hux⟩
  have hi (z : E) := measureReal_union_add_inter (μ := stdGaussian E)
    (s := side z s ∩ U) ((side_meas b t).inter hu)
  have hlo := hi c
  rw [hcup,hcap] at hlo
  have hhi := hi a
  rw [hs'] at hhi
  have h1 := measureReal_mono (μ := stdGaussian E)
    (show (side a s ∩ U) ∪ (side b t ∩ U) ⊆ U from
      Set.union_subset Set.inter_subset_right Set.inter_subset_right)
  have h2 := measureReal_mono (μ := stdGaussian E)
    (show (side a s ∩ U) ∩ (side b t ∩ U) ⊆ side a s ∩ side b t from
      fun _ h => ⟨h.1.1,h.2.1⟩)
  have ht' (z : E) := side_twice b ht (side z s) (side_meas _ _)
    (fun x => by simp [side,coord,NormedSpace.normalize])
  linarith only [hlo,hhi,h1,h2,ht' a,ht' c]

/-- The diagonal term is exact. -/
def diagonal (P q : ℝ) := min ((1-P)*q) (P*(1/2-q))

private lemma diag_nonneg {b : E} {t : ℝ} (ht : 0 < t) (hP : 0 ≤ P) (hP' : P ≤ 1)
    (hq : (stdGaussian E).real (cap b t) = a) : 0 ≤ diagonal P a := by
  have hh : (stdGaussian E).real (side b t) ≤ 1 := measureReal_le_one
  rw [side_eq _ ht,hq] at hh
  have h0 : 0 ≤ a := hq ▸ measureReal_nonneg
  exact le_min (mul_nonneg (sub_nonneg.mpr hP') h0) (mul_nonneg hP (by linarith))

/-- A lower bound for the single perpendicular pair suffices for every angle. -/
theorem zonal_pair (A b : E) (ha : ‖A‖ = 1) (hb : ‖b‖ = 1)
    {s t ε : ℝ} (hs : 0 < s) (ht : 0 < t) (hP : 0 ≤ P) (hP' : P ≤ 1)
    (hp : (stdGaussian E).real (side b s) = P) (hq : (stdGaussian E).real (cap b t) = a)
    (he : 0 ≤ ε)
    (hperp : ∀ c : E, ‖c‖ = 1 → ⟪b,c⟫ = 0 →
      -ε ≤ (stdGaussian E).real (side c s ∩ cap b t) - P*a) :
    -ε ≤ (stdGaussian E).real (side A s ∩ cap b t) - P*a := by
  let z := A - ⟪b,A⟫ • b
  by_cases hz : z = 0
  · have heq := sub_eq_zero.mp hz
    have hnorm : |⟪b,A⟫| = 1 := by
      have h := congrArg norm heq
      rwa [ha,norm_smul,hb,mul_one,Real.norm_eq_abs,eq_comm] at h
    have hside : side A s = side b s := by
      ext x
      change s ≤ |⟪A,normalize x⟫| ↔ s ≤ |⟪b,normalize x⟫|
      rw [heq,real_inner_smul_left,abs_mul,hnorm,one_mul]
    rw [hside,diag_eq b hs ht hp hq]
    exact (neg_nonpos.mpr he).trans (diag_nonneg ht hP hP' hq)
  have ho : ⟪b,normalize z⟫ = 0 := by
    rw [NormedSpace.normalize,real_inner_smul_right]
    simp [z,inner_sub_right,real_inner_smul_right,hb]
  have heq : A = ⟪b,A⟫ • b + ‖z‖ • normalize z := by
    rw [norm_smul_normalize]; unfold z; abel
  exact (hperp _ (norm_normalize hz) ho).trans
    (sub_le_sub (plane A b _ ha hb (norm_normalize hz) ho _ _ heq hs ht) le_rfl)

/-- Threshold in the unit transverse sphere. -/
def threshold (l r t x : ℝ) := (t-l*x)/(r*√(1-x^2))

/-- Scalar inputs. Only orthogonal directions enter the bivariate
probability, and only positive thresholds need a pair estimate. -/
structure Zonal (F : Type*) [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]
    (s P : ℝ) (Q ε : ℝ → ℝ) : Prop where
  quantile : ∀ b : F, ‖b‖ = 1 → (stdGaussian F).real (side b s) = P
  tail : ∀ b : F, ‖b‖ = 1 → ∀ t, (stdGaussian F).real (cap b t) = Q t
  cost : ∀ t, 0 ≤ ε t
  perp : ∀ b c : F, ‖b‖ = 1 → ‖c‖ = 1 → ⟪b,c⟫ = 0 → ∀ t, 0 < t →
    -ε t ≤ (stdGaussian F).real (side c s ∩ cap b t) - P*Q t

private def flags (v : Fin m → E) (u : Fin m → ℝ) (x : E) :=
  univ.filter fun i => u i ≤ coord (v i) x

private lemma flags_meas (u : Fin m → ℝ) (s : Finset (Fin m)) :
    MeasurableSet {x | flags v u x = s} := by
  simp only [Finset.ext_iff,Set.ofPred_forall]
  apply MeasurableSet.iInter
  intro i
  by_cases hi : i ∈ s
  · simpa [flags,cap,hi] using cap_meas (v i) (u i)
  simpa [flags,cap,hi,Set.compl_ofPred] using (cap_meas (v i) (u i)).compl

private lemma flags_law (hv : ∀ j, ‖v j‖ = 1) {s : ℝ} (hs : 0 < s)
    (hP : 0 ≤ P) (hP' : P ≤ 1) {Q ε : ℝ → ℝ} (Z : Zonal E s P Q ε)
    (u : Fin m → ℝ) (J D : Finset (Fin m)) (hJ : ∀ i ∈ J, 0 < u i)
    (hD : ∀ j ∉ D, 0 < u j) :
    PairLaw J D P (fun j => diagonal P (Q (u j))) (fun j => ε (u j))
      (fun j => Q (u j)) (fun S => (stdGaussian E).real {w | flags v u w = S}) := by
  have hcap (j) : {w | j ∈ flags v u w} = cap (v j) (u j) := by ext; simp [flags,cap]
  refine events (stdGaussian E) (flags v u) (flags_meas v u) (fun i => side (v i) s) J D P
    _ _ _ (fun i hi => diag_nonneg (hJ i hi) hP hP' (Z.tail _ (hv i) _))
    (fun _ => Z.cost _) (fun _ _ => side_meas _ _) (fun _ _ => Z.quantile _ (hv _)) ?_ ?_
  · intro j; rw [hcap,Z.tail _ (hv j)]
  intro i _ j hj
  rw [hcap]
  by_cases hij : i = j
  · subst i
    rw [ite_eq_left rfl,diag_eq _ hs (hD j hj) (Z.quantile _ (hv j)) (Z.tail _ (hv j) _)]
    exact sub_le_self _ (Z.cost _)
  rw [ite_eq_right hij,zero_sub]
  exact zonal_pair _ _ (hv i) (hv j) hs (hD j hj) hP hP' (Z.quantile _ (hv j))
    (Z.tail _ (hv j) _) (Z.cost _) (fun c hc ho => Z.perp _ _ (hv j) hc ho _ (hD j hj))

private lemma no_pole (hn : 1 < finrank ℝ E) {b : E} (hb : ‖b‖ = 1) :
    ∀ᵐ x ∂stdGaussian E, 0 < 1-coord b x ^ 2 := by
  filter_upwards [direction_unit hn hb] with x hx
  have hz : x - ⟪b,x⟫ • b ≠ 0 := norm_normalize_eq_one_iff.mp hx
  have hp := sq_pos_of_pos (norm_pos_iff.mpr hz)
  rw [projected _ _ hb,real_inner_comm b x] at hp
  have hx' : 0 < ‖x‖ := by nlinarith [norm_nonneg x,sq_nonneg ⟪b,x⟫]
  rw [coord,NormedSpace.normalize,real_inner_smul_right,inv_mul_eq_div,div_pow]
  field_simp
  linarith

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
private lemma transverse_site {y b : E} (hy : ‖y‖ = 1) (hb : ‖b‖ = 1)
    (hp : 0 < 1-⟪b,y⟫^2) :
    ∃ A : (ℝ ∙ y)ᗮ, ‖A‖ = 1 ∧ ∀ z : (ℝ ∙ y)ᗮ,
      ⟪b,(z:E)⟫ = √(1-⟪b,y⟫^2)*⟪A,z⟫ := by
  let w : (ℝ ∙ y)ᗮ := ⟨b-⟪y,b⟫ • y,Submodule.mem_orthogonal_singleton_iff_inner_right.mpr
    (by simp [inner_sub_right,real_inner_smul_right,hy])⟩
  have hw : ‖w‖ = √(1-⟪b,y⟫^2) := by
    change ‖b-⟪y,b⟫ • y‖ = _
    rw [← sqrt_sq (norm_nonneg _),projected _ _ hy,hb,one_pow]
  have hw' := hw.symm ▸ sqrt_pos_of_pos hp
  refine ⟨normalize w,norm_normalize (norm_pos_iff.mp hw'),fun z => ?_⟩
  rw [← hw,← real_inner_smul_left,norm_smul_normalize]
  change _ = ⟪b-⟪y,b⟫ • y,(z:E)⟫
  rw [inner_sub_left,real_inner_smul_left,Submodule.mem_orthogonal_singleton_iff_inner_right.mp
    z.property,mul_zero,sub_zero]

private lemma kernel_slice (hn : 1 < finrank ℝ E) (hl : l^2+r^2 = 1) (hr : 0 < r)
    (t : ℝ) (x : E) (hx : x ≠ 0) (hv : ∀ j, ‖v j‖ = 1)
    (hp : ∀ j, 0 < 1-coord (v j) x ^ 2) :
    let K := (ℝ ∙ normalize x)ᗮ
    let u := fun j => threshold l r t (coord (v j) x)
    ∃ A : Fin m → K, (∀ i, ‖A i‖ = 1) ∧
      kernel v l r t x = fun S => (stdGaussian K).real {w | flags A u w = S} := by
  intro K u
  let y := normalize x
  have hy := norm_normalize hx
  have : Nontrivial K := transverse_nontrivial hn hy
  choose A hA he using fun i => transverse_site hy (hv i) (hp i)
  refine ⟨A,hA,?_⟩
  have hpat (w : K) (hw : w ≠ 0) (z : ℝ) :
      pattern v t (rotate l r (x,(w:E)+z • y)) = flags A u w := by
    let W : E := ↑(normalize w)
    have ho : ⟪y,W⟫ = 0 := Submodule.mem_orthogonal_singleton_iff_inner_right.mp
      (normalize w).property
    have hw' : ‖W‖ = 1 := norm_normalize (x := w) hw
    have hn' : ‖l • y+r • W‖ = 1 := by
      rw [← sqrt_sq (norm_nonneg _),norm_add_sq_real,norm_smul,norm_smul,real_inner_smul_left,
        real_inner_smul_right,ho,Real.norm_eq_abs,Real.norm_eq_abs,show ‖y‖ = 1 from hy,hw',
        mul_one,mul_one,sq_abs,sq_abs]
      simp [hl]
    have hrot : rotate l r (x,(w:E)+z • y) = l • y+r • W := by
      change l • y + r • direction y ((w:E)+z • y) = _
      rw [direction_split hy]
    ext j
    simp only [hrot,pattern,flags,mem_filter,mem_univ,true_and,hn',mul_one,inner_add_right,
      real_inner_smul_right]
    rw [show ⟪v j,W⟫ = _ from he j (normalize w)]
    change t ≤ l*coord (v j) x + r*(√(1-coord (v j) x^2)*coord (A j) w) ↔
      (t-l*coord (v j) x)/(r*√(1-coord (v j) x^2)) ≤ coord (A j) w
    rw [div_le_iff₀ (mul_pos hr (sqrt_pos_of_pos (hp j)))]
    constructor <;> intro H <;> linarith only [H]
  funext S
  have hs : MeasurableSet ((fun w => rotate l r (x,w)) ⁻¹' {w | pattern v t w = S}) :=
    (pattern_measurable v t S).preimage
      ((rotate_meas l r).comp (measurable_const (a := x) |>.prodMk measurable_id))
  let R := {w : K | flags A u w = S}
  have hsplit := gaussian_split hy
  change (stdGaussian E).real ((fun w => rotate l r (x,w)) ⁻¹' {w | pattern v t w = S}) =
    (stdGaussian K).real R
  rw [Measure.real_def,← hsplit.map_eq,Measure.map_apply hsplit.measurable hs]
  have hprod : (stdGaussian K).real R =
      (((stdGaussian K).prod (gaussianReal 0 1)) (R ×ˢ Set.univ)).toReal := by
    rw [Measure.prod_prod,measure_univ,mul_one]; rfl
  rw [hprod]
  apply congrArg ENNReal.toReal
  apply measure_congr
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae ae_nz] with p hp'
  change pattern v t (rotate l r (x,(p.1:E)+p.2 • y)) = S ↔
    flags A u p.1 = S ∧ p.2 ∈ Set.univ
  rw [hpat _ hp',and_iff_left (Set.mem_univ _)]

/-- The scalar integrand under the fixed-angle two-sphere coupling. -/
def integrand (d t h a P l r : ℝ) (Q ε : ℝ → ℝ) :=
  let u := threshold l r t
  intensity d t h a P (fun x => diagonal P (Q (u x))) (ε ∘ u) (Q ∘ u)

variable {s : ℝ} {Q ε : ℝ → ℝ}

private lemma two_spheres [Nontrivial E] (hn : 1 < finrank ℝ E) (hv : ∀ i, ‖v i‖ = 1)
    (hl : l^2+r^2 = 1) (hl' : 0 < l) (hr : 0 < r) (ht : t = l*h)
    (hs : 0 < s) (hP : 0 ≤ P) (hP' : P ≤ 1)
    (Z : ∀ y : E, ‖y‖ = 1 → Zonal (ℝ ∙ y)ᗮ s P Q ε) :
    let u := threshold l r t
    Coupling v t h P (fun x => diagonal P (Q (u x))) (ε ∘ u) (Q ∘ u) (kernel v l r t) := by
  intro u
  refine ⟨fun S => (kernel_law v hn hl t S).1,fun S => (kernel_law v hn hl t S).2,?_⟩
  filter_upwards [ae_nz,ae_all_iff.mpr (fun i => no_pole hn (hv i))] with x hx hp
  obtain ⟨A,hA,he⟩ := kernel_slice v hn hl hr t x hx hv hp
  let y := normalize x
  have hD (j) (hj : j ∉ high v h y) : 0 < u (coord (v j) x) := by
    have hj' : coord (v j) x < h := lt_of_not_ge fun hh => hj (mem_filter.mpr ⟨mem_univ _,hh⟩)
    apply div_pos _ (mul_pos hr (sqrt_pos_of_pos (hp j)))
    rw [ht]
    exact sub_pos.mpr (mul_lt_mul_of_pos_left hj' hl')
  rw [he]
  exact flags_law A hA hs hP hP' (Z y (norm_normalize hx)) (fun i => u (coord (v i) x))
    (strip v t h y) (high v h y) (fun i hi => hD i (mem_sdiff.mp hi).2) hD

/-- `FrameTest.frame` from the one-dimensional signed intensity and a
perpendicular pair estimate. Both thresholds are on the unit sphere. -/
theorem frame (hn : 1 < n) (hd : 0 < d) (hv : ∀ j, ‖v j‖ = 1)
    (ha : 0 ≤ a) (hP : 0 ≤ P) (hP' : P ≤ 1) (ht : t ≤ h) (hs : 0 < s)
    (hl : l^2+r^2 = 1) (hl' : 0 < l) (hr : 0 < r) (ht' : t = l*h)
    (Z : ∀ y : E, ‖y‖ = 1 → Zonal (ℝ ∙ y)ᗮ s P Q ε)
    {u : E} (hu : ‖u‖ = 1) {R penalty q₀ : ℝ}
    (hi : Integrable (integrand d t h a P l r Q ε) (zonal u))
    (hscalar : let δ := delta (Fin m) n q₀
      (1+a)*n*(R*(1+δ)-penalty*δ) ≤
        m * (∫ z, integrand d t h a P l r Q ε z ∂zonal u) + (1-P+a)*(n-1:ℝ)) :
    R*(1+delta (Fin m) n q₀) - penalty*delta (Fin m) n q₀ ≤
      expectedFrame (stdGaussian E) o v d t := by
  have : Nontrivial E := ⟨u,0,norm_ne_zero_iff.mp (by rw [hu]; norm_num)⟩
  have hn' : 1 < finrank ℝ E := by rwa [finrank_eq_card_basis o.toBasis,Fintype.card_fin]
  have hp : 0 < (n:ℝ) := by exact_mod_cast (Nat.zero_lt_of_lt hn)
  have hk := two_spheres v hn' hv hl hl' hr ht' hs hP hP' Z
  exact le_of_mul_le_mul_left (hscalar.trans (expectedFrame_lower o v hd hp hv ha hP hP' ht
    u hu _ _ _ _ hk hi)) (by positivity)
end Spheres

end SphericalCovering.SignedPair
