module

public import AngularPolar

@[expose] public section

/-! # Deleted directions on a common orthant input

Deletion precedes normalization in the exit arguments. In contrast, `exitZSq`
deletes from the already normalized regular vector, without normalizing again.
All quantities use total division, including on the zero deleted vector. -/

noncomputable section
namespace SphericalCovering.AngularLoss
open Finset Real

variable {n : ℕ} {K d a : ℝ} {D : Operator (Fin n)} {w : Fin n → ℝ}

def ZeroDiagonal (D : Operator (Fin n)) : Prop := ∀ i, D (Pi.single i 1) i = 0

def deleteCoord (i : Fin n) (w : Fin n → ℝ) := w - w i • Pi.single i (1 : ℝ)

def exitT (D : Operator (Fin n)) (d a K : ℝ) (i : Fin n) (w : Fin n → ℝ) :=
  (∑ j, angularW D d a K (deleteCoord i w) j) / n

def exitX (D : Operator (Fin n)) (d a K : ℝ) (i : Fin n) (w : Fin n → ℝ) :=
  gram D d a (angularW D d a K (deleteCoord i w)) i / √K

def deformationForm (D : Operator (Fin n)) (v : Fin n → ℝ) := ∑ j, v j * D v j

def exitH (D : Operator (Fin n)) (d a : ℝ) (i : Fin n) (w : Fin n → ℝ) :=
  deformationForm D (deleteCoord i w) / gramQuadratic 0 d a (deleteCoord i w)

def exitZSq (d a K : ℝ) (i : Fin n) (w : Fin n → ℝ) :=
  gramQuadratic 0 d a (deleteCoord i (angularW 0 d a K w)) / (n*K)

theorem deleteCoord_apply (i j : Fin n) (w : Fin n → ℝ) :
    deleteCoord i w j = if j = i then 0 else w j := by
  by_cases h : j = i <;> simp [deleteCoord,h]

theorem deleteCoord_nonneg (i : Fin n) (hw : 0 ≤ w) : 0 ≤ deleteCoord i w := by
  intro j
  rw [deleteCoord_apply]
  split
  · exact le_rfl
  exact hw j

theorem deleteCoord_smul (i : Fin n) (r : ℝ) (w : Fin n → ℝ) :
    deleteCoord i (r • w) = r • deleteCoord i w := by
  funext j
  simp only [deleteCoord_apply,Pi.smul_apply,smul_eq_mul]
  split <;> simp

theorem deformationForm_smul (D : Operator (Fin n)) (r : ℝ) (v : Fin n → ℝ) :
    deformationForm D (r • v) = r^2 * deformationForm D v := by
  simp only [deformationForm,map_smul,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
  exact sum_congr rfl fun j _ => by ring

theorem exitH_smul (D : Operator (Fin n)) (d a : ℝ) (i : Fin n) (w : Fin n → ℝ)
    {r : ℝ} (hr : r ≠ 0) : exitH D d a i (r • w) = exitH D d a i w := by
  rw [exitH,exitH,deleteCoord_smul,deformationForm_smul,gramQuadratic_smul,
    mul_div_mul_left _ _ (pow_ne_zero 2 hr)]

theorem exitT_smul (D : Operator (Fin n)) (d a K : ℝ) (i : Fin n) (w : Fin n → ℝ)
    {r : ℝ} (hr : 0 < r) : exitT D d a K i (r • w) = exitT D d a K i w := by
  rw [exitT,exitT,deleteCoord_smul,angularW_smul D d a K hr]

theorem gramQuadratic_split (D : Operator (Fin n)) (d a : ℝ) (v : Fin n → ℝ) :
    gramQuadratic D d a v = deformationForm D v + d*(∑ j, v j^2) + a*(∑ j, v j)^2 := by
  rw [show a*(∑ j, v j)^2 = (a*∑ j, v j)*∑ j, v j by ring,
    Finset.mul_sum,Finset.mul_sum,deformationForm,← sum_add_distrib,← sum_add_distrib]
  exact sum_congr rfl fun j _ => by unfold gram; ring

lemma regular_quadratic (d a : ℝ) (v : Fin n → ℝ) :
    gramQuadratic 0 d a v = d*(∑ j, v j^2) + a*(∑ j, v j)^2 := by
  simp [gramQuadratic_split,deformationForm]

private lemma dim_pos (i : Fin n) : 0 < (n : ℝ) := by exact_mod_cast Nat.zero_lt_of_lt i.isLt

private lemma signed_quad (hm : Signed (gram D d a) K) (v : Fin n → ℝ) :
    K*(∑ j, v j)^2 ≤ n*gramQuadratic D d a v := by
  simpa only [Fintype.card_fin,gramQuadratic] using hm v

private lemma signed_pos (hm : Signed (gram D d a) K) (hK : 0 < K)
    {v : Fin n → ℝ} (hv : 0 ≤ v) (hv' : v ≠ 0) : 0 < gramQuadratic D d a v := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hv'
  have hp : 0 < v i := lt_of_le_of_ne (hv i) (Ne.symm hi)
  have hs := hp.trans_le (single_le_sum (f := v) (fun j _ => hv j) (mem_univ i))
  exact pos_of_mul_pos_right ((mul_pos hK (sq_pos_of_pos hs)).trans_le (signed_quad hm v))
    (dim_pos i).le

private lemma regular_M (hd : 0 ≤ d) (hk : d + (n:ℝ)*a = K) :
    Signed (gram (0 : Operator (Fin n)) d a) K :=
  regular_signed hd (by simpa only [Fintype.card_fin] using hk)

private lemma angular_quad_le (hm : Signed (gram D d a) K) (hn : 0 < (n : ℝ))
    (hK : 0 < K) (hw : 0 ≤ w) : gramQuadratic D d a (angularW D d a K w) ≤ n*K := by
  by_cases hz : w = 0
  · simpa [hz,angularW,gramQuadratic] using (mul_pos hn hK).le
  exact (angularW_quadratic hm hn hK hw hz).le

theorem exitT_bounds (hm : Signed (gram D d a) K) (hK : 0 < K) (hw : 0 ≤ w)
    (i : Fin n) : exitT D d a K i w ∈ Set.Icc (0:ℝ) 1 := by
  have hn := dim_pos i
  have hv := deleteCoord_nonneg i hw
  let W := angularW D d a K (deleteCoord i w)
  have hW : 0 ≤ W := fun j => mul_nonneg (div_nonneg (sqrt_nonneg _) (sqrt_nonneg _)) (hv j)
  refine ⟨div_nonneg (sum_nonneg (fun j _ => hW j)) hn.le, (div_le_iff₀ hn).mpr ?_⟩
  rw [one_mul]
  apply le_of_sq_le_sq _ hn.le
  apply le_of_mul_le_mul_left _ hK
  exact ((signed_quad hm W).trans (mul_le_mul_of_nonneg_left
    (angular_quad_le hm hn hK hv) hn.le)).trans_eq (by ring)

theorem regular_exitT_bounds (hd : 0 ≤ d) (hk : d + (n:ℝ)*a = K) (hK : 0 < K)
    (hw : 0 ≤ w) (i : Fin n) : exitT 0 d a K i w ∈ Set.Icc (0:ℝ) 1 :=
  exitT_bounds (regular_M hd hk) hK hw i

private lemma exitH_mul (hd : 0 ≤ d) (hk : d + (n:ℝ)*a = K) (hK : 0 < K)
    (hw : 0 ≤ w) (i : Fin n) :
    gramQuadratic 0 d a (deleteCoord i w)*exitH D d a i w = deformationForm D (deleteCoord i w) := by
  unfold exitH
  by_cases hz : deleteCoord i w = 0
  · simp [hz,deformationForm]
  exact mul_div_cancel₀ _ (signed_pos (regular_M hd hk) hK (deleteCoord_nonneg i hw) hz).ne'

/-- The two exits use exactly the same deleted input. -/
theorem exitT_scale (hm : Signed (gram D d a) K) (hd : 0 ≤ d)
    (hk : d + (n:ℝ)*a = K) (hK : 0 < K) (hw : 0 ≤ w) (i : Fin n) :
    0 < 1+exitH D d a i w ∧
    exitT 0 d a K i w = exitT D d a K i w * √(1+exitH D d a i w) := by
  by_cases hz : deleteCoord i w = 0
  · simp [exitH,exitT,hz,deformationForm,angularW]
  have hv := deleteCoord_nonneg i hw
  have hq := signed_pos hm hK hv hz
  have hq₀ := signed_pos (regular_M hd hk) hK hv hz
  have he : gramQuadratic D d a (deleteCoord i w) =
      gramQuadratic 0 d a (deleteCoord i w)*(1+exitH D d a i w) := by
    rw [mul_add,mul_one,exitH_mul hd hk hK hw,regular_quadratic,gramQuadratic_split]
    ring
  have hp := pos_of_mul_pos_right (he ▸ hq : 0 < gramQuadratic 0 d a (deleteCoord i w)*
    (1+exitH D d a i w)) hq₀.le
  refine ⟨hp,?_⟩
  simp only [exitT,angularW,he,sqrt_mul hq₀.le,Pi.smul_apply,smul_eq_mul,← Finset.mul_sum]
  have hs := sqrt_pos_of_pos hp
  field_simp

private lemma remainder {T u : ℝ} (hT : T ∈ Set.Icc (0:ℝ) 1) (hu : 0 ≤ u) :
    |T-T*u| ≤ |u^2-1| ∧ |T-T*u+T*u*(u^2-1)/2| ≤ (u^2-1)^2 := by
  constructor
  · rw [← mul_one_sub,abs_mul,abs_of_nonneg hT.1,
      show u^2-1 = (1-u)*(-(1+u)) by ring,abs_mul,abs_neg,abs_of_nonneg (by linarith : 0 ≤ 1+u),
      mul_comm]
    exact mul_le_mul_of_nonneg_left (hT.2.trans (le_add_of_nonneg_right hu)) (abs_nonneg _)
  rw [show T-T*u+T*u*(u^2-1)/2 = (u-1)^2*(T*((u+2)/2)) by ring,
    show (u^2-1)^2 = (u-1)^2*(u+1)^2 by ring,
    abs_of_nonneg (mul_nonneg (sq_nonneg _) (mul_nonneg hT.1 (by positivity)))]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  exact (mul_le_of_le_one_left (by positivity) hT.2).trans (by nlinarith)

theorem exitT_comparison (hm : Signed (gram D d a) K) (hd : 0 ≤ d)
    (hk : d + (n:ℝ)*a = K) (hK : 0 < K) (hw : 0 ≤ w) (i : Fin n) :
    |exitT D d a K i w - exitT 0 d a K i w| ≤ |exitH D d a i w| ∧
    |exitT D d a K i w - exitT 0 d a K i w + exitT 0 d a K i w*exitH D d a i w/2| ≤
      exitH D d a i w ^ 2 := by
  obtain ⟨hp,he⟩ := exitT_scale hm hd hk hK hw i
  rw [he]
  simpa only [sq_sqrt hp.le,add_sub_cancel_left] using
    remainder (exitT_bounds hm hK hw i) (sqrt_nonneg (1+exitH D d a i w))

private lemma site_dot (i : Fin n) (s : ℝ) (v : Fin n → ℝ) :
    (∑ j, (s • Pi.single i (1 : ℝ) : Fin n → ℝ) j * v j) = s*v i := by
  simp [Pi.single_apply,mul_ite,ite_mul]
private lemma shifted_form (hs : SymmetricDeformation D) (hz : ZeroDiagonal D)
    (i : Fin n) (s : ℝ) (v : Fin n → ℝ) :
    deformationForm D (v-s • Pi.single i 1) = deformationForm D v - 2*s*D v i := by
  let e : Fin n → ℝ := s • Pi.single i 1
  have he : D e i = 0 := by simp [e,hz i]
  change (∑ j, (v-e) j * D (v-e) j) = _
  simp only [map_sub,Pi.sub_apply,sub_mul,mul_sub,sum_sub_distrib]
  rw [hs v e]
  unfold e at he ⊢
  rw [site_dot,site_dot,he]
  unfold deformationForm
  ring

/-- Reflection preserves the Euclidean length even if some coordinates vanish. -/
def reflectCoord (i : Fin n) (v : Fin n → ℝ) := v - (2*v i) • Pi.single i (1 : ℝ)

lemma reflectCoord_sq (i : Fin n) (v : Fin n → ℝ) :
    (∑ j, reflectCoord i v j ^ 2) = ∑ j, v j ^ 2 := by
  apply sum_congr rfl
  intro j _
  by_cases h : j = i
  · subst j; simp [reflectCoord]; ring
  simp [reflectCoord,h]

theorem deleted_reflection (hs : SymmetricDeformation D) (hz : ZeroDiagonal D)
    (i : Fin n) (v : Fin n → ℝ) :
    deformationForm D (deleteCoord i v) = ∑ j, reflectCoord i v j * D v j := by
  rw [deleteCoord,shifted_form hs hz]
  simp only [reflectCoord,Pi.sub_apply,sub_mul,sum_sub_distrib,site_dot,deformationForm]

/-- The deleted quadratic perturbation on `W_*` is `nK Z_i² h_i^D`,
including at `w = 0` and on the deleted coordinate axis. -/
theorem exit_reflection (hs : SymmetricDeformation D) (hz : ZeroDiagonal D)
    (hd : 0 ≤ d) (hk : d + (n:ℝ)*a = K) (hK : 0 < K) (hw : 0 ≤ w) (i : Fin n) :
    let W := angularW 0 d a K w
    (n*K)*exitZSq d a K i w * exitH D d a i w = ∑ j, reflectCoord i W j * D W j := by
  intro W
  rw [← deleted_reflection hs hz,exitZSq,mul_div_cancel₀ _ (mul_pos (dim_pos i) hK).ne']
  unfold W angularW
  rw [deleteCoord_smul,gramQuadratic_smul,deformationForm_smul,mul_assoc,exitH_mul hd hk hK hw]

theorem exit_reflection_sq (hs : SymmetricDeformation D) (hz : ZeroDiagonal D)
    (hd : 0 < d) (ha : 0 ≤ a) (hk : d + (n:ℝ)*a = K) (hK : 0 < K)
    (hw : 0 ≤ w) (i : Fin n) :
    ((n*K)*exitZSq d a K i w * exitH D d a i w)^2 ≤
      (n*K/d)*deformationSq D (angularW 0 d a K w) := by
  let W := angularW 0 d a K w
  rw [exit_reflection hs hz hd.le hk hK hw i]
  apply (sum_mul_sq_le_sq_mul_sq univ (reflectCoord i W) (D W)).trans
  rw [reflectCoord_sq]
  apply mul_le_mul_of_nonneg_right _ (deformationSq_nonneg D W)
  rw [le_div_iff₀' hd]
  have h := angular_quad_le (regular_M hd.le hk) (dim_pos i) hK hw
  rw [regular_quadratic] at h
  exact (le_add_of_nonneg_right (mul_nonneg ha (sq_nonneg _))).trans h

private lemma shifted_sum (v : Fin n → ℝ) (i : Fin n) (s : ℝ) :
    (∑ j, (v-s • Pi.single i 1 : Fin n → ℝ) j) = (∑ j, v j)-s := by
  simp [Pi.single_apply,sum_sub_distrib]

private lemma shifted_gram (hs : SymmetricDeformation D) (hz : ZeroDiagonal D)
    (hda : d+a = 1) (i : Fin n) (s : ℝ) (v : Fin n → ℝ) :
    gramQuadratic D d a (v-s • Pi.single i 1) =
      gramQuadratic D d a v - 2*s*gram D d a v i + s^2 := by
  have hq : (∑ j, (v-s • Pi.single i 1 : Fin n → ℝ) j ^ 2) = (∑ j, v j^2)-2*s*v i+s^2 := by
    have he : (∑ j, (s • Pi.single i (1 : ℝ) : Fin n → ℝ) j ^ 2) = s^2 := by
      simp [Pi.single_apply,ite_pow]
    simp only [Pi.sub_apply,sub_sq,sum_add_distrib,sum_sub_distrib]
    rw [he]
    simp [Pi.single_apply,mul_ite]
    ring
  rw [gramQuadratic_split,gramQuadratic_split,shifted_form hs hz,hq,shifted_sum,gram]
  linarith only [congrArg (fun c => c*s^2) hda]

/-- The signed inequality on `v - s e_i` controls both residual projections.
There is no need to choose an ambient realization of the Gram. -/
private lemma signed_residual (hm : Signed (gram D d a) K) (hs : SymmetricDeformation D)
    (hz : ZeroDiagonal D) (hda : d+a = 1) (hK : 0 < K)
    (v : Fin n → ℝ) (hv : gramQuadratic D d a v ≤ n*K) (i : Fin n) :
    K ≤ n ∧ (gram D d a v i)^2 ≤ n*K ∧
    K*((∑ j, v j)-gram D d a v i)^2 ≤ (n-K)*(n*K-(gram D d a v i)^2) := by
  have hn := dim_pos i
  let g := gram D d a v i
  let S := ∑ j, v j
  have he (s : ℝ) : K*(S-s)^2 ≤ n*(n*K-2*s*g+s^2) := by
    have h := signed_quad hm (v-s • Pi.single i 1)
    rw [shifted_sum,shifted_gram hs hz hda] at h
    exact h.trans (mul_le_mul_of_nonneg_left (by unfold g; linarith only [hv]) hn.le)
  have hk := signed_quad hm (Pi.single i 1)
  have hdiag : gramQuadratic D d a (Pi.single i 1) = 1 := by
    simp [gramQuadratic,Pi.single_apply,ite_mul,gram,hz i,hda]
  rw [hdiag] at hk
  have hk' : K ≤ n := by simpa [Pi.single_apply] using hk
  have hg : g^2 ≤ n*K := by
    have h := (mul_nonneg hK.le (sq_nonneg _)).trans (he g)
    apply le_of_mul_le_mul_left _ hn
    linarith only [h]
  refine ⟨hk',hg,?_⟩
  have hd : ∀ s : ℝ, 0 ≤ ((n:ℝ)-K)*(s*s) + 2*(K*S-n*g)*s + ((n:ℝ)^2*K-K*S^2) := by
    intro s
    linarith only [he s]
  have h := discrim_le_zero hd
  unfold discrim at h
  change K*(S-g)^2 ≤ (n-K)*(n*K-g^2)
  apply le_of_mul_le_mul_left _ hn
  linarith only [h]

theorem exit_projection (hm : Signed (gram D d a) K) (hs : SymmetricDeformation D)
    (hz : ZeroDiagonal D) (hda : d+a = 1) (hK : 0 < K) (hw : 0 ≤ w) (i : Fin n) :
    let T := exitT D d a K i w
    let x := exitX D d a K i w
    x^2 ≤ n ∧
    T ≤ √K*x/n + √((1-K/n)*(1-x^2/n)) ∧
    √K*x/n + √((1-K/n)*(1-x^2/n)) ≤ 1-(√K-x)^2/(2*n) := by
  intro T x
  have hn := dim_pos i
  have hr := sqrt_pos_of_pos hK
  let W := angularW D d a K (deleteCoord i w)
  let g := gram D d a W i
  obtain ⟨hk,hg,h⟩ := signed_residual hm hs hz hda hK W
    (angular_quad_le hm hn hK (deleteCoord_nonneg i hw)) i
  have he : √K*x = g := mul_div_cancel₀ _ hr.ne'
  have he2 : x^2 = g^2/K := by
    change (g/√K)^2 = _
    rw [div_pow,sq_sqrt hK.le]
  have hx : x^2 ≤ n := by rw [he2,div_le_iff₀ hK]; exact hg
  refine ⟨hx,?_ ,?_⟩
  · rw [add_comm,← sub_le_iff_le_add,he,he2]
    apply Real.le_sqrt_of_sq_le
    change ((∑ j, W j)/n-g/n)^2 ≤ _
    field_simp
    rw [mul_comm _ K]
    exact h
  have ham : √((1-K/n)*(1-x^2/n)) ≤ ((1-K/n)+(1-x^2/n))/2 := by
    apply Real.sqrt_le_iff.mpr
    constructor
    · apply div_nonneg _ (by norm_num)
      exact add_nonneg (sub_nonneg.mpr (div_le_one_of_le₀ hk hn.le))
        (sub_nonneg.mpr (div_le_one_of_le₀ hx hn.le))
    nlinarith only [sq_nonneg ((1-K/n)-(1-x^2/n))]
  rw [sub_sq,sq_sqrt hK.le]
  apply (add_le_add_right ham (√K*x/n)).trans
  exact le_of_eq (by ring)

lemma exit_coordinate_zero (D : Operator (Fin n)) (d a K : ℝ) (i : Fin n) (w : Fin n → ℝ) :
    angularW D d a K (deleteCoord i w) i = 0 := by
  simp [angularW,deleteCoord_apply]

/-- The residual `v = R(x-bT)` with `R = √K` and `b = na/R`. -/
theorem exit_residual (D : Operator (Fin n)) (d a : ℝ) (hK : 0 < K)
    (i : Fin n) (w : Fin n → ℝ) :
    D (angularW D d a K (deleteCoord i w)) i =
      √K*(exitX D d a K i w - (n*a/√K)*exitT D d a K i w) := by
  have hn := dim_pos i
  have hr := sqrt_pos_of_pos hK
  rw [exitX,gram,exit_coordinate_zero,exitT]
  field_simp
  ring

theorem regular_exitX (d a : ℝ) (hK : 0 < K) (i : Fin n) (w : Fin n → ℝ) :
    exitX 0 d a K i w = (n*a/√K)*exitT 0 d a K i w := by
  have h := exit_residual 0 d a hK i w
  rw [LinearMap.zero_apply,Pi.zero_apply,eq_comm,mul_eq_zero] at h
  exact sub_eq_zero.mp (h.resolve_left (sqrt_pos_of_pos hK).ne')

/-- Positive definiteness rules out endpoint directions. The zero deleted
vector has `x = 0` by the total-division convention. -/
theorem exitX_strict (hm : Signed (gram D d a) K) (hs : SymmetricDeformation D)
    (hz : ZeroDiagonal D) (hda : d+a = 1) (hK : 0 < K)
    (hpd : ∀ v ≠ 0, 0 < gramQuadratic D d a v) (hw : 0 ≤ w) (i : Fin n) :
    |exitX D d a K i w| < √n := by
  have hn := dim_pos i
  let W := angularW D d a K (deleteCoord i w)
  let g := gram D d a W i
  rw [Real.lt_sqrt (abs_nonneg _),sq_abs,exitX,div_pow,sq_sqrt hK.le,
    div_lt_iff₀ hK]
  change g^2 < n*K
  by_cases hg : g = 0
  · rw [hg,zero_pow (by decide : 2 ≠ 0)]
    exact mul_pos hn hK
  have hne : W-g • Pi.single i 1 ≠ 0 := by
    intro he
    have h := congrFun he i
    simp [W,exit_coordinate_zero] at h
    exact hg h
  have h := hpd _ hne
  rw [shifted_gram hs hz hda] at h
  have hb : gramQuadratic D d a W ≤ n*K := angular_quad_le hm hn hK (deleteCoord_nonneg i hw)
  unfold g at h ⊢
  linarith only [h,hb]

open Module
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {B : Basis (Fin n) ℝ E}

theorem chamber_zero_diagonal (hu : ∀ i, ‖B i‖ = 1) (hda : d+a = 1) :
    ZeroDiagonal (chamberDeformation B d a) := by
  intro i
  have he : Pi.single i (1 : ℝ) = B.equivFun (B i) := by
    funext j
    simp only [Pi.single_apply,Basis.equivFun_self,eq_comm (a := j) (b := i)]
  have h := chamber_gram B d a (Pi.single i 1) i
  rw [show B.equivFun.symm (Pi.single i 1) = B i by rw [he,LinearEquiv.symm_apply_apply],
    real_inner_self_eq_norm_sq,hu,gram] at h
  simp [Pi.single_apply] at h
  linarith only [h,hda]

theorem chamber_quadratic_pos (B : Basis (Fin n) ℝ E) (d a : ℝ) :
    ∀ v ≠ 0, 0 < gramQuadratic (chamberDeformation B d a) d a v := by
  intro v hv
  have he : gramQuadratic (chamberDeformation B d a) d a v = ‖B.equivFun.symm v‖^2 := by
    simp only [gramQuadratic,chamber_gram,← real_inner_self_eq_norm_sq]
    conv_rhs => lhs; rw [Basis.equivFun_symm_apply B v]
    rw [sum_inner]
    simp only [real_inner_smul_left]
  rw [he]
  exact sq_pos_of_pos (norm_pos_iff.mpr (fun h =>
    hv (B.equivFun.symm.injective (h.trans (map_zero B.equivFun.symm).symm))))

end SphericalCovering.AngularLoss
