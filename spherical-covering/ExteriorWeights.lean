module

public import ExteriorHigh
public import ChartHermite

@[expose] public section

/-! The index classes for the half-angle link and volume integrals.
All required weights are functions of the squared simplex radius alone;
the chamber enters only in the finite contractions proved below. -/

noncomputable section
namespace SphericalCovering.ExteriorHigh.Weights
open Module MeasureTheory Real Finset ChartGaussian ChartGaussian.Dirichlet
open scoped RealInnerProductSpace Classical

variable {n d : ℕ} {K r : ℝ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

abbrev Fun (n : ℕ) := C(Vec n, ℝ)
abbrev Tensor (n : ℕ) := Fun n →ₗ[ℝ] ℝ
abbrev Mat (n : ℕ) := Fin n → Fin n → ℝ

def coord (i : Fin n) : Fun n := ⟨fun x => x i,continuous_apply _⟩

def law (hn : 0 < n) (w : Fun n) : Tensor n where
  toFun f := uniform (fun z => w z * f z)
  map_add' f g := by
    let F : Bool → Vec n → ℝ := fun b z => if b then w z * f z else w z * g z
    have h (b : Bool) (_ : b ∈ univ) : Continuous (F b) := by cases b <;> simp [F] <;> fun_prop
    simpa only [F,Fintype.sum_bool,ite_true,Bool.false_eq_true,ite_false,ContinuousMap.add_apply,mul_add]
      using uniform_sum hn univ F h
  map_smul' c f := by
    simp only [RingHom.id_apply,ContinuousMap.smul_apply,smul_eq_mul,mul_left_comm (w _ ) c,
      uniform_const_mul]

def δ (i j : Fin n) : ℝ := if j = i then 1 else 0

def One (M : Tensor n) (u : ℝ) := ∀ i, M (coord i) = u

def Two (M : Tensor n) (a b : ℝ) :=
  ∀ i j, M (coord i * coord j) = a * δ i j + b

def Pair (M : Tensor n) (u : ℝ) := ∀ i j, i ≠ j → M (coord i * coord j) = u

def Three (M : Tensor n) (a b c : ℝ) :=
  ∀ i j k, M (coord i * coord j * coord k) =
    a*δ i j*δ i k + b*(δ i j+δ i k+δ j k) + c

/-- Only edge pairs with distinct endpoints on each edge occur. The
three free entries correspond to coincident, incident and disjoint pairs. -/
def Four (M : Tensor n) (a b c : ℝ) :=
  ∀ i j k l, i ≠ j → k ≠ l → M (coord i * coord j * (coord k * coord l)) =
    a*(δ i k*δ j l+δ i l*δ j k) + b*(δ i k+δ i l+δ j k+δ j l) + c

def lin (v : Vec n) : Fun n := ∑ i, v i • coord i
def quad (U : Mat n) : Fun n := ∑ i, ∑ j, U i j • (coord i * coord j)

def R (U : Mat n) (i : Fin n) := ∑ j, U i j
def F (U : Mat n) := ∑ i, ∑ j, U i j^2
def J (U : Mat n) := ∑ i, R U i^2

structure Array (U : Mat n) : Prop where
  symm : ∀ i j, U i j = U j i
  diag : ∀ i, U i i = 0

variable {M : Tensor n} {a b c : ℝ} {U : Mat n}

private lemma Array.col (h : Array U) (i : Fin n) : ∑ j, U j i = R U i :=
  sum_congr rfl fun j _ => h.symm j i

lemma One.lin (h : One M a) (v : Vec n) : M (lin v) = a*∑ i, v i := by
  unfold One at h
  simp only [Weights.lin,map_sum,map_smul,smul_eq_mul,h,mul_sum,mul_comm]

lemma Pair.quad (h : Pair M a) (hU : Array U) : M (quad U) = a * ∑ i, R U i := by
  simp only [Weights.quad,map_sum,map_smul,smul_eq_mul,R,mul_sum]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  by_cases hij : i = j
  · simp [hij,hU.diag]
  rw [h i j hij,mul_comm]

lemma Two.sq (h : Two M a b) (v : Vec n) :
    M (lin v ^ 2) = a*(∑ i, v i^2)+b*(∑ i, v i)^2 := by
  have he (i j) : v i * (v j * M (coord i * coord j)) =
      a*(v i*v j*δ i j)+b*(v i*v j) := by rw [h];ring
  conv_lhs =>
    simp only [lin,pow_two,sum_mul]
    simp only [mul_sum,smul_mul_assoc]
    simp only [mul_smul_comm,map_sum,map_smul,smul_eq_mul,he]
  simp only [sum_add_distrib,← mul_sum,δ,mul_ite,mul_one,mul_zero,sum_ite_eq',mem_univ,
    ite_true,pow_two,← sum_mul]

lemma Three.cube (h : Three M a b c) (v : Vec n) :
    M (lin v ^ 3) = a*(∑ i, v i^3) + 3*b*(∑ i, v i^2)*(∑ i,v i) + c*(∑ i,v i)^3 := by
  have he (i j k) : v i * (v j * (v k * M (coord i * coord j * coord k))) =
      a*(v i*v j*v k*δ i j*δ i k)+b*(v i*v j*v k*δ i j+v i*v j*v k*δ i k+v i*v j*v k*δ j k)+
      c*(v i*v j*v k) := by rw [h];ring
  conv_lhs =>
    rw [pow_succ,pow_two]
    simp only [lin,sum_mul]
    simp only [mul_sum]
    simp only [sum_mul]
    simp only [show ∀ (x y z : ℝ) (f g l : Fun n), x • f * (y • g) * (z • l) =
      x • y • z • (f * g * l) from fun _ _ _ _ _ _ => by
        ext; simp only [ContinuousMap.mul_apply,ContinuousMap.smul_apply,smul_eq_mul]; ring,
      map_sum,map_smul,smul_eq_mul,he]
  simp only [sum_add_distrib,← mul_sum,← sum_mul]
  simp only [δ,mul_ite,mul_one,mul_zero,sum_ite_eq',sum_ite_eq,mem_univ,ite_true]
  simp only [← sum_mul,← mul_sum,pow_succ,pow_zero,one_mul]
  ring_nf
  simp only [← mul_sum,← sum_mul]
  ring

lemma Three.mixed (h : Three M a b c) (v : Vec n) (hU : Array U) :
    M (lin v * quad U) = 2*b*(∑ i, v i*R U i) + c*(∑ i,v i)*(∑ i,R U i) := by
  have he (i j k) : v i * (U j k * M (coord i * (coord j * coord k))) =
      b*(v i*(U j k*δ i j)+v i*(U j k*δ i k))+c*(v i*U j k) := by
    by_cases hjk : j = k
    · simp [hjk,hU.diag]
    rw [← mul_assoc (coord i),h,show δ j k = 0 by simp [δ,Ne.symm hjk]]
    by_cases hij : j = i
    · rw [show δ i k = 0 by simp [δ,← hij,Ne.symm hjk]];ring
    rw [show δ i j = 0 by simp [δ,hij]];ring
  conv_lhs =>
    simp only [lin,quad,sum_mul]
    simp only [mul_sum,smul_mul_assoc]
    simp only [mul_smul_comm,map_sum,map_smul,smul_eq_mul,he]
  simp only [sum_add_distrib,← mul_sum,← sum_mul]
  simp only [δ,mul_ite,mul_one,mul_zero,sum_ite_eq',mem_univ,ite_true,hU.col]
  unfold R
  ring

lemma Four.sq (h : Four M a b c) (hU : Array U) :
    M (quad U ^ 2) = 2*a*F U+4*b*J U+c*(∑ i,R U i)^2 := by
  have he (i j k l) : U i j * (U k l * M (coord i * coord j * (coord k * coord l))) =
      a*(U i j*(U k l*δ i k*δ j l+U k l*δ i l*δ j k)) +
      b*(U i j*(U k l*δ i k+U k l*δ i l+U k l*δ j k+U k l*δ j l))+c*(U i j*U k l) := by
    by_cases hij : i = j
    · simp [hij,hU.diag]
    by_cases hkl : k = l
    · simp [hkl,hU.diag]
    rw [h i j k l hij hkl];ring
  have hr : (∑ i, ∑ j, U i j*R U i) = J U := by simp only [J,R,← sum_mul,pow_two]
  have hc : (∑ i, ∑ j, U i j*R U j) = J U := by
    rw [sum_comm,← hr]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [hU.symm j]
  have hk (i j) : (∑ k, ∑ l, U i j * (U k l * M (coord i * coord j * (coord k * coord l)))) =
      2*a*U i j^2+2*b*(U i j*R U i+U i j*R U j)+c*(U i j*(∑ k,R U k)) := by
    simp only [he,sum_add_distrib,← mul_sum,← sum_mul]
    simp only [δ,mul_ite,mul_one,mul_zero,sum_ite_eq',mem_univ,ite_true,hU.col]
    unfold R
    rw [hU.symm j i];ring
  conv_lhs =>
    simp only [quad,pow_two,sum_mul]
    simp only [mul_sum,smul_mul_assoc]
    simp only [mul_smul_comm,map_sum,map_smul,smul_eq_mul]
  simp only [hk]
  simp only [sum_add_distrib,← mul_sum,hr,hc]
  simp only [← sum_mul,F,R,pow_two]
  ring

def rowVec (U : Mat (d+1)) (i : Fin (d+1)) : Vec d := fun j => U i (i.succAbove j)
def minor (U : Mat (d+1)) (i : Fin (d+1)) : Mat d :=
  fun j k => U (i.succAbove j) (i.succAbove k)

def sqRow (U : Mat n) (i : Fin n) := ∑ j, U i j^2

section Deletion
variable {A : Mat (d+1)} (h : Array A) (i : Fin (d+1))

include h
lemma Array.faceArray : Array (minor A i) :=
  ⟨fun _ _ => h.symm _ _,fun _ => h.diag _⟩

lemma Array.rows : ∑ j, rowVec A i j = R A i := by
  rw [R,Fin.sum_univ_succAbove _ i,h.diag,zero_add];rfl

lemma Array.sqRows : ∑ j, rowVec A i j^2 = sqRow A i := by
  rw [sqRow,Fin.sum_univ_succAbove _ i,h.diag,zero_pow (by decide),zero_add];rfl

lemma Array.cut (j : Fin d) :
    R (minor A i) j = R A (i.succAbove j)-rowVec A i j := by
  rw [R,R,Fin.sum_univ_succAbove (A (i.succAbove j)) i,h.symm (i.succAbove j) i,rowVec,
    add_sub_cancel_left];rfl

lemma Array.total (h₀ : ∑ j,R A j = 0) : ∑ j,R (minor A i) j = -2*R A i := by
  simp only [h.cut,sum_sub_distrib,h.rows]
  rw [Fin.sum_univ_succAbove _ i] at h₀
  linarith only [h₀]

lemma Array.Fcut : F (minor A i) = F A-2*sqRow A i := by
  have hc (j : Fin d) : sqRow (minor A i) j = sqRow A (i.succAbove j)-rowVec A i j^2 := by
    unfold sqRow
    rw [Fin.sum_univ_succAbove (fun k => A (i.succAbove j) k^2) i,h.symm (i.succAbove j) i,
      rowVec,add_sub_cancel_left];rfl
  change ∑ j,sqRow _ j = (∑ j,sqRow A j) - _
  rw [Fin.sum_univ_succAbove (sqRow A) i]
  simp only [hc,sum_sub_distrib,h.sqRows]
  ring

lemma Array.cross : ∑ i, ∑ j,rowVec A i j * R (minor A i) j = J A-F A := by
  have hr (k : Fin (d+1)) :
      ∑ j, rowVec A k j * R A (k.succAbove j) = ∑ j,A k j * R A j := by
    rw [Fin.sum_univ_succAbove (fun j => A k j * R A j) k,h.diag,zero_mul,zero_add];rfl
  simp only [h.cut,mul_sub,sum_sub_distrib,hr,← pow_two,h.sqRows]
  congr 1
  rw [sum_comm]
  simp only [← sum_mul,h.col,J,pow_two]

lemma Array.Jcut : ∑ i,J (minor A i) = ((d:ℝ)-2)*J A+F A := by
  have he (k : Fin (d+1)) :
      J (minor A k) = J A-R A k^2-2*(∑ j,rowVec A k j*R (minor A k) j)-sqRow A k := by
    have hh (j : Fin d) : R A (k.succAbove j)^2 = R (minor A k) j^2 +
        2*(rowVec A k j*R (minor A k) j) + rowVec A k j^2 := by rw [h.cut];ring
    rw [J,J,Fin.sum_univ_succAbove (fun j => R A j^2) k]
    simp only [hh,sum_add_distrib,← mul_sum,h.sqRows]
    ring
  simp only [he,sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_add,
    Nat.cast_one,← mul_sum,h.cross]
  unfold F sqRow J
  ring

end Deletion

variable (B : Basis (Fin n) ℝ E)
def matrix (i j : Fin n) := -Y B (parameter B) i j

lemma matrix_array (hb : ∀ i, ‖B i‖ = 1) : Array (matrix B) := by
  constructor
  · intro i j
    simp only [matrix,Y,real_inner_comm (B j) (B i),eq_comm (a := j)]
  intro i
  simp [matrix,Y,hb]

lemma matrix_total (hn : 1 < n) : ∑ i, R (matrix B) i = 0 := by
  simp only [matrix,R,sum_neg_distrib,Y_sum B hn rfl,neg_zero]

lemma matrix_R (hn : 1 < n) (i : Fin n) : R (matrix B) i = ((n:ℝ)-1)*err B i := by
  have hd : (n:ℝ)-1 ≠ 0 := (sub_pos.mpr (show (1:ℝ) < n by exact_mod_cast hn)).ne'
  let A := ExteriorHigh.a n (parameter B)
  have he (j : Fin n) : matrix B i j = ⟪B i,B j⟫ - A - (if j = i then 1-A else 0) := by
    by_cases h : j = i
    · simp [matrix,Y,h]
    simp [matrix,Y,A,ExteriorHigh.a,Ne.symm h,h]
  simp only [R,he,sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,sum_ite_eq',
    mem_univ,ite_true,err,mul_div_cancel₀ _ hd]
  unfold A ExteriorHigh.a
  field_simp
  ring

lemma matrix_F (hn : 1 < n) : F (matrix B) = (n:ℝ)*(n-1)*σ B^2 := by
  have hn' : (1:ℝ) < n := by exact_mod_cast hn
  have hp : 0 < (n:ℝ)*(n-1) := mul_pos (by linarith) (by linarith)
  rw [σ,sq_sqrt (div_nonneg (sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _) hp.le),
    mul_div_cancel₀ _ hp.ne']
  simp [F,matrix]

lemma matrix_J (hn : 1 < n) : J (matrix B) = (n:ℝ)*(n-1)^2*ρ B^2 := by
  have hp : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  rw [ρ,sq_sqrt (div_nonneg (sum_nonneg fun _ _ => sq_nonneg _) hp.le)]
  simp only [J,matrix_R B hn,mul_pow,← mul_sum]
  field_simp

lemma quad_apply (z : Vec n) :
    quad (matrix B) z = basisForm B z-regularForm n (parameter B) z := by
  simp only [quad,ContinuousMap.sum_apply,ContinuousMap.smul_apply,ContinuousMap.mul_apply,
    coord,ContinuousMap.coe_mk,smul_eq_mul,matrix,neg_mul,sum_neg_distrib,form_difference,neg_sub]

/-- The parameter `u` is the regular parameter at the *actual* mean. -/
structure Range (n : ℕ) (K u : ℝ) : Prop where
  dim : 1 < n
  lower : 1 < K
  order : K ≤ u
  upper : u < n

variable {u : ℝ} (h : Range n K u)

lemma Range.dim0 (h : Range n K u) : 0 < n := by have := h.dim;omega
lemma Range.pos (h : Range n K u) : 0 < ExteriorHigh.a n K := by
  have hd : (1:ℝ) < n := by exact_mod_cast h.dim
  exact div_pos (sub_pos.mpr h.lower) (sub_pos.mpr hd)
lemma Range.lt_one (h : Range n K u) : ExteriorHigh.a n u < 1 := by
  have hd : (1:ℝ) < n := by exact_mod_cast h.dim
  exact (div_lt_one (sub_pos.mpr hd)).mpr (sub_lt_sub_right h.upper 1)
lemma Range.mono (h : Range n K u) : ExteriorHigh.a n K ≤ ExteriorHigh.a n u := by
  have hd : (1:ℝ) < n := by exact_mod_cast h.dim
  exact div_le_div_of_nonneg_right (sub_le_sub_right h.order _) (sub_pos.mpr hd).le

def sqNorm (z : Vec n) := ∑ j,z j^2
def normAt (n : ℕ) (u : ℝ) (z : Vec n) :=
  ExteriorHigh.a n u + (1-ExteriorHigh.a n u)*sqNorm z

private lemma norm_eq (u : ℝ) (z : Vec n) (hz : total z = 1) :
    regularForm n u z = normAt n u z := by
  simp only [regularForm,normAt,ExteriorHigh.a,sqNorm,show ∑ i, z i = 1 from hz,
    one_pow,mul_one,add_comm]

def volPower (h : Range n K u) (p : ℝ) : Fun n :=
  ⟨fun z => normAt n u z ^ p, by
    have ha := h.pos.trans_le h.mono
    have hd := sub_pos.mpr h.lt_one
    have hc : Continuous (normAt n u) := by unfold normAt sqNorm;fun_prop
    apply hc.rpow_const
    intro z
    left
    unfold normAt sqNorm
    positivity⟩

def volLinear (h : Range n K u) := (-(n:ℝ)/2) • volPower h (-(n:ℝ)/2-1)

def volSecond (h : Range n K u) : Fun n :=
  let p := -(n:ℝ)/2
  (p*(p-1)) • ((1/3:ℝ) • volPower h (p-2) + ((K/n)^(p-2)/6) • (1 : Fun n))

private lemma law_eval (hn : 0 < n) (w f : Fun n) :
    law hn w f = uniform (fun z => w z * f z) := rfl

private lemma unweighted (hn : 0 < n) (f : Fun n) :
    law hn 1 f = uniform f := by simp [law_eval]

private lemma weighted (hn : 0 < n) (w f : Fun n) :
    law hn 1 (w*f) = law hn w f := by rw [unweighted,law_eval];rfl

lemma volume_decomposition (h : Range n K u) (he : u = parameter B) :
    volumeMoment B K = uniform (volPower h (-(n:ℝ)/2)) +
      law h.dim0 (volLinear h) (quad (matrix B)) + law h.dim0 (volSecond h) (quad (matrix B)^2) := by
  rw [← unweighted h.dim0 (volPower _ _),← weighted h.dim0 (volLinear h),
    ← weighted h.dim0 (volSecond h),← map_add,← map_add,unweighted]
  unfold volumeMoment uniform
  congr 1
  apply angular_congr h.dim0
  intro z hz
  subst u
  simp only [volLinear,volSecond,ContinuousMap.add_apply,ContinuousMap.mul_apply,
    ContinuousMap.smul_apply,ContinuousMap.pow_apply,ContinuousMap.one_apply,smul_eq_mul,quad_apply,
    norm_eq _ z hz,volPower,ContinuousMap.coe_mk,quadratic]
  ring

/-- Reference moments for the constant, linear and quadratic terms of
the volume expansion. The last tensor has just the three edge-pair classes. -/
structure Volume (h : Range n K u) (k : Coeff) where
  linear : ℝ
  same : ℝ
  incident : ℝ
  disjoint : ℝ
  pair : Pair (law h.dim0 (volLinear h)) linear
  four : Four (law h.dim0 (volSecond h)) same incident disjoint
  base : uniform (volPower h (-(n:ℝ)/2)) ≤ regularVolume n K*k.V
  variance : 2*same*n*(n-1) ≤ regularVolume n K*k.Vσ
  rows : 4*incident*(n-1)^2 ≤ regularVolume n K*k.Vρ

theorem Volume.bound {k : Coeff} {h : Range n K u} (p : Volume h k)
    (he : u = parameter B) (hb : ∀ i, ‖B i‖ = 1) :
    volumeMoment B K ≤ regularVolume n K * k.upper n (σ B) (ρ B) := by
  rw [volume_decomposition B h he,p.pair.quad (matrix_array B hb),p.four.sq (matrix_array B hb),
    matrix_total B h.dim,matrix_F B h.dim,matrix_J B h.dim,Coeff.upper]
  linarith only [p.base,mul_le_mul_of_nonneg_right p.variance (sq_nonneg (σ B)),
    mul_le_mul_of_nonneg_right p.rows (mul_nonneg (Nat.cast_nonneg n) (sq_nonneg (ρ B)))]

lemma mono (hn : 0 < n) {f g : Fun n}
    (h : ∀ z ∈ positiveCone n, total z = 1 → f z ≤ g z) : uniform f ≤ uniform g := by
  rw [← unweighted hn f,← unweighted hn g,← sub_nonneg,← map_sub,unweighted,uniform]
  apply mul_nonneg (by positivity)
  apply integral_nonneg
  intro z
  dsimp only
  split
  · next hz =>
    have hp := total_pos hn hz
    exact mul_nonneg (by positivity) (sub_nonneg.mpr (h _ (fun i => mul_pos (inv_pos.mpr hp) (hz i))
      (simplex_total hn hz)))
  exact le_rfl

private lemma entries (hn : 1 < n) (hs : SignedCondition B r) (hk : K = capParameter n r)
    (hb : ∀ i, ‖B i‖ = 1) (i j : Fin n) :
    1-2*s n K ≤ ⟪B i,B j⟫ ∧ ⟪B i,B j⟫ ≤ 1 := by
  have h := hs (B.equivFun (B i) + B.equivFun (B j))
  have hn₀ : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  rw [basisForm,map_add,LinearEquiv.symm_apply_apply,LinearEquiv.symm_apply_apply,
    norm_add_sq_real,hb,hb] at h
  simp [sum_add_distrib] at h
  rw [s,hk,capParameter,mul_div_cancel_left₀ _ hn₀.ne']
  exact ⟨by linarith only [h],by simpa [hb] using real_inner_le_norm (B i) (B j)⟩

section Face

variable (B : Basis (Fin (d+1)) ℝ E) (i : Fin (d+1))
local notation "A" => matrix B

private lemma line_eq (z : Vec d) (hz : total z = 1) :
    lin (rowVec A i) z = row B i z - ExteriorHigh.a (d+1) (parameter B) := by
  rw [row,face,Basis.equivFun_symm_apply,Fin.sum_univ_succAbove _ i]
  simp only [AngularLoss.insertAt_self,zero_smul,zero_add,AngularLoss.insertAt_other,
    inner_sum,real_inner_smul_right]
  have h (j : Fin d) : rowVec A i j = ⟪B i,B (i.succAbove j)⟫ - ExteriorHigh.a (d+1) (parameter B) := by
    simp [rowVec,matrix,Y,ExteriorHigh.a,Ne.symm (Fin.succAbove_ne i j)]
  simp only [lin,ContinuousMap.sum_apply,ContinuousMap.smul_apply,smul_eq_mul,coord,ContinuousMap.coe_mk,
    h,sub_mul,sum_sub_distrib,← mul_sum,show ∑ j,z j = 1 from hz,mul_one]
  exact congrArg (· - _) (sum_congr rfl fun _ _ => mul_comm _ _)

private lemma line_lower (hs : SignedCondition B r) (hk : K = capParameter (d+1) r)
    (hb : ∀ i, ‖B i‖ = 1) (hn : 1 < d+1) {z : Vec d} (hz : z ∈ positiveCone d)
    (ht : total z = 1) :
    1-2*s (d+1) K-ExteriorHigh.a (d+1) (parameter B) ≤ lin (rowVec A i) z := by
  rw [line_eq B i z ht]
  apply sub_le_sub_right
  rw [row,face,Basis.equivFun_symm_apply,Fin.sum_univ_succAbove _ i]
  simp only [AngularLoss.insertAt_self,zero_smul,zero_add,AngularLoss.insertAt_other,
    inner_sum,real_inner_smul_right]
  have h := sum_le_sum (s := univ) fun j _ => mul_le_mul_of_nonneg_left
    (entries B hn hs hk hb i (i.succAbove j)).1 (hz j).le
  rwa [← sum_mul,show ∑ j,z j = 1 from ht,one_mul] at h

private lemma minor_eq (z : Vec d) (hz : total z = 1) :
    quad (minor A i) z = ‖face B i z‖^2 - (ExteriorHigh.a (d+1) (parameter B) +
        (1-ExteriorHigh.a (d+1) (parameter B))*sqNorm z) := by
  let x := AngularLoss.insertAt i 0 z
  have h₁ : quad (matrix B) x = quad (minor A i) z := by
    simp only [quad,ContinuousMap.sum_apply,ContinuousMap.smul_apply,smul_eq_mul,coord,
      ContinuousMap.mul_apply,ContinuousMap.coe_mk]
    rw [Fin.sum_univ_succAbove _ i]
    simp only [x,AngularLoss.insertAt_self,zero_mul,mul_zero,sum_const_zero,zero_add]
    apply sum_congr rfl
    intro j _
    rw [Fin.sum_univ_succAbove _ i]
    simp [minor]
  have h₂ : total x = 1 := by
    rw [total,Fin.sum_univ_succAbove _ i];simpa [x,total] using hz
  have h₃ : sqNorm x = sqNorm z := by
    rw [sqNorm,Fin.sum_univ_succAbove _ i];simp [x,sqNorm]
  rw [← h₁,quad_apply,norm_eq _ x h₂,normAt,h₃]
  rfl

def offset (d : ℕ) (K u : ℝ) (z : Vec d) :=
  regularZ (d+1) K z + ExteriorHigh.a (d+1) u ^ 2 - (ExteriorHigh.a (d+1) u +
    (1-ExteriorHigh.a (d+1) u)*sqNorm z)

private lemma projected_eq (K : ℝ) (z : Vec d) (hz : total z = 1) :
    regularZ (d+1) K z - projected B i z =
      offset d K (parameter B) z + 2*ExteriorHigh.a (d+1) (parameter B)*lin (rowVec A i) z +
      (lin (rowVec A i) z)^2 - quad (minor A i) z := by
  rw [line_eq B i z hz,minor_eq B i z hz,offset,projected]
  ring

end Face

/-! Polynomial minorant for the link. `t` specifies how much of the cubic
coefficient to absorb into the quadratic term by the signed endpoint
bound. Set `t=2q` for `.reciprocal q` and `t=0` for `.entropy`. -/

def slope : Trial → ℝ
  | .reciprocal q => 2*q
  | .entropy h _ _ => 2*h
def square : Trial → ℝ
  | .reciprocal _ => 0
  | .entropy h _ _ => h^2
def penalty : Trial → ℝ
  | .reciprocal q => q^2
  | .entropy _ _ _ => 0
def charge : Trial → ℝ
  | .reciprocal _ => 0
  | .entropy h H _ => H*h^2

section Link
variable (g : Range (d+1) K u) (P : Trial) (t : ℝ)
local notation "m" => ExteriorHigh.a (d+1) u

lemma Range.dpos (g : Range (d+1) K u) : 0 < d := by have := g.dim;omega
lemma Range.zpos (g : Range (d+1) K u) (z : Vec d) : 0 < regularZ (d+1) K z := by
  have hp := g.pos
  have hh := sub_pos.mpr (g.mono.trans_lt g.lt_one)
  unfold regularZ
  positivity

def weight (g : Range (d+1) K u) : Fun d :=
  ⟨fun z => power d (regularZ (d+1) K z), by
    unfold power
    apply Continuous.rpow_const
    · unfold regularZ;fun_prop
    exact fun z => Or.inl (g.zpos z).ne'⟩

def derivative (g : Range (d+1) K u) : Fun d :=
  ⟨fun z => weight g z * (d/2:ℝ) / regularZ (d+1) K z, by
    apply Continuous.div
    · fun_prop
    · unfold regularZ;fun_prop
    exact fun z => (g.zpos z).ne'⟩

def shift (g : Range (d+1) K u) (P : Trial) : Fun d :=
  derivative g * ⟨offset d K u,by unfold offset regularZ sqNorm;fun_prop⟩ + P.shift • weight g

def first (g : Range (d+1) K u) (P : Trial) : Fun d :=
  slope P • shift g P + (2*m) • derivative g

def second (g : Range (d+1) K u) (P : Trial) (t : ℝ) : Fun d :=
  square P • shift g P + (1+2*m*slope P-penalty P+t*(1-2*s (d+1) K-m)) • derivative g -
    charge P • weight g

def minorant (g : Range (d+1) K u) (P : Trial) (t : ℝ) (v : Vec d) (U : Mat d) : Fun d :=
  weight g + shift g P + first g P * lin v - derivative g * quad U + second g P t * lin v^2 +
    (slope P+2*m*square P-t) • (derivative g * lin v^3) -
    slope P • (derivative g * (lin v*quad U)) - (square P/4) • (derivative g * quad U^2)

private lemma support_identity (w z f M v X s : ℝ) :
    let L := w * (d/2:ℝ) / z
    let T := L*f + P.shift*w
    w * P.poly d z (f+2*M*v+v^2-X) v =
      w + T + (slope P*T + 2*M*L)*v - L*X +
      (square P*T+(1+2*M*slope P-penalty P+t*(1-2*s-M))*L-charge P*w)*v^2 +
      (slope P+2*M*square P-t)*(L*v^3) -
      slope P*(L*(v*X))-(square P/4)*(L*X^2) +
      L*(t*(v-(1-2*s-M))*v^2 + square P*(v^2-X/2)^2) := by
  cases P <;> simp only [Trial.poly,slope,square,charge,penalty,Trial.shift] <;> ring

private lemma minorant_bound (B : Basis (Fin (d+1)) ℝ E) (hs : SignedCondition B r)
    (hk : K = capParameter (d+1) r) (hb : ∀ i, ‖B i‖ = 1) (ht : 0 ≤ t)
    (g : Range (d+1) K (parameter B)) (i : Fin (d+1)) :
    uniform (minorant g P t (rowVec (matrix B) i) (minor (matrix B) i)) ≤
      uniform fun z => let z₀ := regularZ (d+1) K z
        power d z₀*P.poly d z₀ (z₀-projected B i z) (row B i z-ExteriorHigh.a (d+1) (parameter B)) := by
  let f : Fun d := ⟨fun z => let z₀ := regularZ (d+1) K z
      power d z₀*P.poly d z₀ (z₀-projected B i z) (row B i z-ExteriorHigh.a (d+1) (parameter B)), by
    have hz : ∀ z : Vec d,regularZ (d+1) K z ≠ 0 := fun z => (g.zpos z).ne'
    have hw : Continuous (fun z : Vec d => power d (regularZ (d+1) K z)) := (weight g).continuous
    have hc : Continuous (fun z : Vec d => regularZ (d+1) K z) := by unfold regularZ;fun_prop
    have hf : Continuous (face B i) := by
      have hl : Continuous B.equivFun.symm := B.equivFun.symm.toLinearMap.continuous_of_finiteDimensional
      apply hl.comp (f := AngularLoss.insertAt i (0:ℝ))
      · apply continuous_pi;intro j
        by_cases hj : j = i
        · simp [hj];exact continuous_const
        obtain ⟨k,rfl⟩ := Fin.exists_succAbove_eq hj
        simp;fun_prop
    cases P <;> simp only [Trial.poly,projected,row] <;> fun_prop (disch := aesop)⟩
  change _ ≤ uniform f
  apply mono g.dpos
  intro z hz hc
  have h₁ := g.zpos z
  have h₂ := sub_nonneg.mpr (line_lower B i hs hk hb g.dim hz hc)
  have h₃ : 0 ≤ square P := by cases P <;> simp [square,sq_nonneg]
  have h₄ : 0 < power d (regularZ (d+1) K z) := Real.rpow_pos_of_pos h₁ _
  simp only [f,ContinuousMap.coe_mk,projected_eq B i K z hc,← line_eq B i z hc,
    support_identity (d := d) P t _ _ _ _ _ _ (s (d+1) K)]
  apply le_add_of_le_of_nonneg
  · simp only [minorant,first,second,shift,derivative,weight,ContinuousMap.add_apply,
      ContinuousMap.sub_apply,ContinuousMap.smul_apply,ContinuousMap.mul_apply,
      ContinuousMap.pow_apply,ContinuousMap.coe_mk,smul_eq_mul,le_refl]
  positivity

end Link

/-! Recenter each omitted row before estimating the third moment.
This separates the within-row skew, the covariance with the row mean,
and the skew of the row means themselves. -/

def gap (n : ℕ) (K u : ℝ) := (u-K)/(n-1:ℝ)
def spread (n : ℕ) (K u : ℝ) := √(s n K * gap n K u / D n)
def width (n : ℕ) (K u : ℝ) := 1-ExteriorHigh.a n K+spread n K u
def drift (n : ℕ) (K u : ℝ) := spread n K u + gap n K u

lemma Range.spos (h : Range n K u) : 0 < s n K :=
  sub_pos.mpr ((div_lt_one (by exact_mod_cast h.dim0 : (0:ℝ) < n)).mpr (h.order.trans_lt h.upper))

lemma Range.width (h : Range n K u) : 0 ≤ width n K u :=
  add_nonneg (sub_nonneg.mpr (h.mono.trans h.lt_one.le)) (Real.sqrt_nonneg _)

lemma Range.gap (h : Range n K u) : 0 ≤ gap n K u :=
  div_nonneg (sub_nonneg.mpr h.order) (sub_nonneg.mpr (by exact_mod_cast h.dim.le))

private theorem cubic_abs {ι : Type*} [Fintype ι] (x : ι → ℝ) (cap : ℝ)
    (h : ∀ i, |x i| ≤ cap) :
    |∑ i, x i^3| ≤ cap * ∑ i, x i^2 := by
  refine (abs_sum_le_sum_abs _ _).trans ?_
  rw [mul_sum]
  apply sum_le_sum
  intro i _
  simpa [pow_succ,abs_mul,abs_of_nonneg (sq_nonneg (x i)),mul_comm] using
    mul_le_mul_of_nonneg_right (h i) (sq_nonneg (x i))

section Centered

variable (B : Basis (Fin (d+1)) ℝ E) (i : Fin (d+1))
local notation "A" => matrix B
local notation "N" => (d+1:ℕ)

def centered (j : Fin d) := rowVec A i j - err B i
def residual := ∑ j, centered B i j^2

variable (g : Range (d+1) K (parameter B)) (hs : SignedCondition B r)
    (hk : K = capParameter (d+1) r) (hb : ∀ i, ‖B i‖ = 1)

include g hb

private lemma rowSum : ∑ j,rowVec A i j = (d:ℝ)*err B i := by
  rw [(matrix_array B hb).rows,matrix_R B g.dim]
  simp

private lemma centered_sum : ∑ j, centered B i j = 0 := by
  simp only [centered,sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,rowSum B i g hb,
    sub_self]

private lemma split_variance : sqRow A i = residual B i + d*err B i^2 := by
  have h (j : Fin d) : rowVec A i j^2 =
      centered B i j^2 + 2*err B i*centered B i j + err B i^2 := by unfold centered;ring
  rw [← (matrix_array B hb).sqRows]
  simp only [h,sum_add_distrib,← mul_sum,centered_sum B i g hb,mul_zero,add_zero,
    sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,residual]

private lemma split_cube :
    ∑ j,rowVec A i j^3 = (∑ j, centered B i j^3) + 3*err B i*residual B i + d*err B i^3 := by
  have h (j : Fin d) : rowVec A i j^3 =
      centered B i j^3 + 3*err B i*centered B i j^2 +
        3*err B i^2*centered B i j + err B i^3 := by unfold centered;ring
  simp only [h,sum_add_distrib,← mul_sum,centered_sum B i g hb,mul_zero,add_zero,
    sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,residual]

omit g hb in
private lemma err_energy : ∑ j,err B j^2 = (N:ℝ)*ρ B^2 := by
  have hn : (0:ℝ) < N := by positivity
  rw [ρ,sq_sqrt (div_nonneg (sum_nonneg fun _ _ => sq_nonneg _) hn.le),mul_div_cancel₀ _ hn.ne']

private lemma residual_sum : ∑ i,residual B i ≤ (N:ℝ)*d*σ B^2 := by
  have h : F A = (N:ℝ)*d*σ B^2 := by rw [matrix_F B g.dim];simp
  rw [← h]
  change _ ≤ ∑ i,sqRow A i
  apply sum_le_sum
  intro j _
  rw [split_variance B j g hb]
  exact le_add_of_nonneg_right (by positivity)

include hs hk

private lemma err_abs : |Q B K+err B i| ≤ spread N K (parameter B) :=
  Real.abs_le_sqrt (row_sq B g.dim hs hk hb i)

private lemma err_cube :
    |∑ j,err B j^3| ≤ drift N K (parameter B) * ((N:ℝ)*ρ B^2) := by
  rw [← err_energy B]
  apply cubic_abs
  intro j
  have h := abs_le.mp (err_abs B j g hs hk hb)
  have hq : 0 ≤ Q B K := g.gap
  change |err B j| ≤ spread N K (parameter B) + Q B K
  exact abs_le.mpr ⟨by linarith only [h.1],by linarith only [h.2,hq]⟩

omit g hs hk hb in
private lemma raw_centered (j : Fin d) :
    centered B i j = ⟪B i,B (i.succAbove j)⟫-ExteriorHigh.a N K-(Q B K+err B i) := by
  simp only [centered,rowVec,matrix,Y,ite_eq_right (Ne.symm (Fin.succAbove_ne i j)),ExteriorHigh.a,Q]
  ring

private lemma centered_abs (j : Fin d) : |centered B i j| ≤ width N K (parameter B) := by
  have hc : s N K ≤ 1-ExteriorHigh.a N K := by
    have hd : (1:ℝ) < N := by exact_mod_cast g.dim
    have hn : (0:ℝ) < N := by linarith
    have he : 0 < (N:ℝ)-1 := by linarith
    unfold s ExteriorHigh.a
    field_simp
    linarith only [g.order,g.upper]
  rw [raw_centered B i j]
  refine (abs_sub _ _).trans (add_le_add ?_ (err_abs B i g hs hk hb))
  obtain ⟨hl,hh⟩ := entries B g.dim hs hk hb i (i.succAbove j)
  exact abs_le.mpr ⟨by linarith only [hl,hc],by linarith only [hh]⟩

private lemma centered_cube :
    |∑ i, ∑ j,centered B i j^3| ≤ width N K (parameter B) * ((N:ℝ)*d*σ B^2) := by
  refine (abs_sum_le_sum_abs _ _).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (residual_sum B g hb) g.width)
  rw [mul_sum]
  exact sum_le_sum fun j _ => cubic_abs _ _ (centered_abs B j g hs hk hb)

private lemma residual_le : residual B i ≤ d*s N K^2 := by
  let c := ExteriorHigh.a N K+(Q B K+err B i)-(1-s N K)
  have he (j : Fin d) : centered B i j^2 + 2*c*centered B i j + c^2 ≤ s N K^2 := by
    have hu := entries B g.dim hs hk hb i (i.succAbove j)
    have h : |centered B i j+c| ≤ s N K := by
      rw [raw_centered B i j]
      unfold c
      exact abs_le.mpr ⟨by linarith only [hu.1],by linarith only [hu.2]⟩
    linarith only [sq_le_sq.mpr (h.trans (le_abs_self _))]
  have hh := sum_le_sum (s := univ) fun j _ => he j
  simp only [sum_add_distrib,← mul_sum,centered_sum B i g hb,mul_zero,add_zero,
    sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at hh
  exact (le_add_of_nonneg_right (by positivity)).trans hh

private lemma covariance :
    |∑ i,err B i * residual B i| ≤ (N:ℝ)*d*s N K*σ B*ρ B := by
  have hp : 0 ≤ σ B := Real.sqrt_nonneg _
  have hq : 0 ≤ ρ B := Real.sqrt_nonneg _
  have h₀ := g.spos
  have h : ∑ i,residual B i ^ 2 ≤ (d*s N K^2)*((N:ℝ)*d*σ B^2) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (residual_sum B g hb) (by positivity))
    rw [mul_sum]
    apply sum_le_sum
    intro j _
    rw [pow_two]
    exact mul_le_mul_of_nonneg_right (residual_le B j g hs hk hb)
      (sum_nonneg fun _ _ => sq_nonneg _)
  apply le_of_sq_le_sq _ (by positivity)
  rw [sq_abs]
  refine (sum_mul_sq_le_sq_mul_sq univ (err B) (residual B)).trans ?_
  rw [err_energy B]
  exact (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ (N:ℝ)*ρ B^2)).trans_eq (by ring)

end Centered

/-- Coefficients of the third moment in the two centered error
coordinates and of the quadratic and fourth moments before centering. -/
structure Index where
  t : ℝ
  lin₁ : ℝ
  lin₂ : ℝ
  two₁ : ℝ
  two₂ : ℝ
  three₁ : ℝ
  three₂ : ℝ
  three₃ : ℝ
  four₁ : ℝ
  four₂ : ℝ
  four₃ : ℝ

namespace Index

variable (x : Index)

/-- All tensor entries refer to the regular `d`-simplex law. -/
structure Matches (g : Range (d+1) K u) (P : Trial) : Prop where
  pos : 0 ≤ x.t
  one : One (law g.dpos (first g P)) x.lin₁
  pair : Pair (law g.dpos (derivative g)) x.lin₂
  two : Two (law g.dpos (second g P x.t)) x.two₁ x.two₂
  three : Three (law g.dpos (derivative g)) x.three₁ x.three₂ x.three₃
  four : Four (law g.dpos (derivative g)) x.four₁ x.four₂ x.four₃

def cubeCoeff (n : ℕ) (u : ℝ) (P : Trial) :=
  slope P + 2*ExteriorHigh.a n u*square P-x.t

def skew (d : ℕ) := 3*x.three₁+3*d*x.three₂
def mean (d : ℕ) := d*x.three₁+3*(d:ℝ)^2*x.three₂+(d:ℝ)^3*x.three₃

/-- Aggregate of the quadratic terms after deleting all rows in turn.
`f` is the squared matrix norm and `j` the squared row-sum norm. -/
def quadTerm (d : ℕ) (P : Trial) (f j : ℝ) :=
  x.two₁*f+x.two₂*j -
    slope P*(2*x.three₂*(j-f)-2*x.three₃*j) -
    square P/4*(2*x.four₁*(d-1:ℝ)*f+4*x.four₂*(((d:ℝ)-2)*j+f)+4*x.four₃*j)

/-- Unnormalized `σ²`, `ρ²` and `sσρ` coefficients for the scalar link
comparison, respectively. The row coefficient compares to `n Lρ` times
the regular link, not `Lρ` alone. -/
def variance (d : ℕ) (K u : ℝ) (P : Trial) :=
  x.quadTerm d P d 0 - |x.cubeCoeff (d+1) u P*x.three₁| *width (d+1) K u*d
def rows (d : ℕ) (K u : ℝ) (P : Trial) :=
  x.quadTerm d P 0 ((d:ℝ)^2) - |x.cubeCoeff (d+1) u P*x.mean d| *drift (d+1) K u
def mixed (d : ℕ) (u : ℝ) (P : Trial) :=
  |x.cubeCoeff (d+1) u P*x.skew d| *d

section Sum
local notation "N" => (d+1:ℕ)

variable {x} {g : Range (d+1) K u} {P : Trial} (hx : x.Matches g P)
  {A : Mat (d+1)} (ha : Array A) (h₀ : ∑ i,R A i = 0)
local notation "L" => law g.dpos (derivative g)

include hx ha h₀

private lemma mixed_sum :
    (∑ i, L (lin (rowVec A i)*quad (minor A i))) =
      2*x.three₂*(J A-F A)-2*x.three₃*J A := by
  have he (i : Fin N) :
      L (lin (rowVec A i)*quad (minor A i)) =
      2*x.three₂*(∑ j,rowVec A i j*R (minor A i) j)-2*x.three₃*R A i^2 := by
    rw [hx.three.mixed _ (ha.faceArray i),ha.rows,ha.total i h₀]
    ring
  simp only [he,sum_sub_distrib,← mul_sum,ha.cross,J]

private lemma fourth_sum :
    (∑ i, L (quad (minor A i)^2)) =
      2*x.four₁*(d-1:ℝ)*F A+4*x.four₂*(((d:ℝ)-2)*J A+F A)+4*x.four₃*J A := by
  have he (i : Fin N) :
      L (quad (minor A i)^2) =
        2*x.four₁*(F A-2*sqRow A i)+4*x.four₂*J (minor A i)+4*x.four₃*R A i^2 := by
    rw [hx.four.sq (ha.faceArray i),ha.Fcut,ha.total i h₀];ring
  simp only [he,sum_add_distrib,← mul_sum,sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,
    nsmul_eq_mul,Nat.cast_add,Nat.cast_one,ha.Jcut]
  unfold J F sqRow
  ring

private lemma sum_formula :
    (∑ i, uniform (minorant g P x.t (rowVec A i) (minor A i))) =
      (N:ℝ)*uniform (weight g + shift g P) + x.quadTerm d P (F A) (J A) +
        x.cubeCoeff N u P * ∑ i, L (lin (rowVec A i)^3) := by
  have he (i : Fin N) :
      uniform (minorant g P x.t (rowVec A i) (minor A i)) =
      uniform (weight g + shift g P) + (x.lin₁+2*x.lin₂)*R A i +
        x.two₁*sqRow A i + x.two₂*R A i^2 +
        x.cubeCoeff N u P * L (lin (rowVec A i)^3) -
        slope P * L (lin (rowVec A i)*quad (minor A i)) -
        square P/4 * L (quad (minor A i)^2) := by
    rw [← unweighted g.dpos (minorant _ _ _ _ _),minorant,map_sub,map_sub,map_add,map_add,
      map_sub,map_add,unweighted]
    simp only [map_smul,smul_eq_mul,weighted,hx.one.lin,hx.pair.quad (ha.faceArray i),
      hx.two.sq,ha.rows,ha.sqRows,ha.total i h₀,cubeCoeff]
    ring
  simp only [he,sum_sub_distrib,sum_add_distrib,← mul_sum,sum_const,card_univ,Fintype.card_fin,
    nsmul_eq_mul,h₀,mixed_sum hx ha h₀,fourth_sum hx ha h₀]
  unfold quadTerm J F sqRow
  ring

end Sum
end Index

private lemma negative_part {x y : ℝ} (c : ℝ) (h : |x| ≤ y) : -(|c| *y) ≤ c*x := by
  refine le_trans ?_ (neg_abs_le (c*x))
  rw [abs_mul]
  exact neg_le_neg (mul_le_mul_of_nonneg_left h (abs_nonneg _))

section LinkBound

local notation "N" => (d+1:ℕ)
variable (B : Basis (Fin (d+1)) ℝ E)
local notation "A" => matrix B
variable {x : Index} {P : Trial} {g : Range (d+1) K (parameter B)} (hx : x.Matches g P)
  (hb : ∀ i, ‖B i‖ = 1)
local notation "L" => law g.dpos (derivative g)

include hx hb
private lemma cube_sum :
    (∑ i, L (lin (rowVec A i)^3)) =
      x.three₁*(∑ i, ∑ j, centered B i j^3) + x.skew d*(∑ i,err B i*residual B i) +
      x.mean d*(∑ i,err B i^3) := by
  rw [mul_sum,mul_sum,mul_sum,← sum_add_distrib,← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  rw [hx.three.cube,split_cube B i g hb,rowSum B i g hb,(matrix_array B hb).sqRows,
    split_variance B i g hb,Index.skew,Index.mean]
  ring

/-- The entire third- and fourth-degree loss, reduced to three scalar
coefficients with no entrywise hypotheses on the chamber. -/
theorem link_bound (hs : SignedCondition B r) (hk : K = capParameter (d+1) r) :
    (N:ℝ)*(uniform (weight g + shift g P) +
      x.variance d K (parameter B) P*σ B^2 + x.rows d K (parameter B) P*ρ B^2 -
      x.mixed d (parameter B) P*s N K*σ B*ρ B) ≤ linkMoment B K P := by
  have h₁ := negative_part (x.cubeCoeff N (parameter B) P*x.three₁) (centered_cube B g hs hk hb)
  have h₂ := negative_part (x.cubeCoeff N (parameter B) P*x.skew d) (covariance B g hs hk hb)
  have h₃ := negative_part (x.cubeCoeff N (parameter B) P*x.mean d) (err_cube B g hs hk hb)
  refine le_trans ?_ (sum_le_sum (s := univ) fun i _ => minorant_bound P x.t B hs hk hb hx.pos g i)
  rw [Index.sum_formula hx (matrix_array B hb) (matrix_total B g.dim),cube_sum B hx hb,
    matrix_F B g.dim,matrix_J B g.dim,show (N:ℝ)-1 = d by simp]
  unfold Index.variance Index.rows Index.mixed Index.quadTerm
  linarith only [h₁,h₂,h₃]

end LinkBound

/-- Scalar certificate for the link at a fixed `n=d+1,K,u`. All
inequalities are undivided, including at zero mean excess. -/
structure Link (g : Range (d+1) K u) (k : Coeff) where
  index : Index
  matchesLaw : index.Matches g k.P
  base : regularLink d K*k.L ≤ uniform (weight g + shift g k.P)
  variance : regularLink d K*k.Lσ ≤ index.variance d K u k.P
  rows : regularLink d K*k.Lρ*(d+1:ℕ) ≤ index.rows d K u k.P
  mixed : index.mixed d u k.P*s (d+1) K ≤ regularLink d K*k.J

theorem Link.bound {B : Basis (Fin (d+1)) ℝ E} {g : Range (d+1) K (parameter B)}
    {k : Coeff} (p : Link g k) (hs : SignedCondition B r)
    (hk : K = capParameter (d+1) r) (hb : ∀ i, ‖B i‖ = 1) :
    ((d+1:ℕ):ℝ)*regularLink d K*k.lower (d+1) (σ B) (ρ B) ≤ linkMoment B K k.P := by
  refine le_trans ?_ (link_bound B p.matchesLaw hb hs hk)
  rw [mul_assoc,Coeff.lower]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have h₀ : 0 ≤ σ B := Real.sqrt_nonneg _
  have h₁ : 0 ≤ ρ B := Real.sqrt_nonneg _
  linarith only [p.base,mul_le_mul_of_nonneg_right p.variance (sq_nonneg (σ B)),
    mul_le_mul_of_nonneg_right p.rows (sq_nonneg (ρ B)),
    mul_le_mul_of_nonneg_right p.mixed (mul_nonneg h₀ h₁)]

/-- Checks at one regular reference parameter `u=K+(n-1)q`.
Only the regular reference laws and real arithmetic occur. -/
def Checks : {n : ℕ} → {K u : ℝ} → Range n K u → Prop
  | 0, _, _, _ => False
  | d+1, K, u, g =>
    ∃ k : Coeff, k.P.Valid (d+1) K ∧ Nonempty (Link g k) ∧ Nonempty (Volume g k) ∧
      k.Pass (d+1) K (gap (d+1) K u)

theorem Checks.test {B : Basis (Fin n) ℝ E} {g : Range n K (parameter B)}
    (hc : Checks g) (hs : SignedCondition B r) (hk : K = capParameter n r)
    (hb : ∀ i, ‖B i‖ = 1) : Test B K := by
  cases n with
  | zero => exact False.elim hc
  | succ d =>
    obtain ⟨k,hv,⟨l⟩,⟨v⟩,hp⟩ := hc
    exact ⟨k,hv,⟨l.bound hs hk hb,v.bound B rfl hb⟩,hp⟩

/-- Scalar input for the finite table, `41 ≤ n ≤ 399` and
`(exteriorCut n)*n ≤ 1000*K`. In both branches `K ≤ u < n` includes
zero excess `q=(u-K)/(n-1)=0`. The reciprocal strip includes `s=.52`
and excludes `(n-1)q=2.18`. The extended strip includes both its
table cutoff and its radius endpoint, and excludes `s=.52`. -/
structure Inputs (n : ℕ) (K : ℝ) : Prop where
  small : s n K ≤ 0.52 → ∀ u (g : Range n K u), ((n:ℝ)-1)*gap n K u < 2.18 → Checks g
  large : 0.52 < s n K → s n K ≤ upper n → ∀ u (g : Range n K u),
    (n:ℝ)*gap n K u ≤ Localization.radius n K → Checks g

theorem Inputs.localized {B : Basis (Fin n) ℝ E} (p : Inputs n K) (hn : 41 ≤ n)
    (he : (exteriorCut n : ℝ)*n ≤ 1000*K) (hs : SignedCondition B r)
    (hk : K = capParameter n r) (hk₁ : 1 < K) (hb : ∀ i, ‖B i‖ = 1) :
    Localized B K := by
  obtain ⟨hl,hu⟩ := parameter_bounds B (by omega) hb hs
  have g : Range n K (parameter B) := ⟨by omega,hk₁,hk.trans_le hl,hu⟩
  exact Localized.of_strips hn (g.order.trans_lt hu) he
    (fun h₁ h₂ => (p.small h₁ _ g h₂).test hs hk hb)
    (fun h₁ h₂ h₃ => (p.large h₁ h₂ _ g h₃).test hs hk hb)

/-- No chamber-dependent moment or price assumptions. The implication
works above 399 too if the corresponding scalar tests are supplied. -/
theorem Inputs.strict [FiniteDimensional ℝ E] {B : Basis (Fin n) ℝ E}
    (p : Inputs n K) (hn : 41 ≤ n) (he : (exteriorCut n : ℝ)*n ≤ 1000*K)
    (hs : SignedCondition B r) (hk : K = capParameter n r) (hk₁ : 1 < K)
    (hb : ∀ i, ‖B i‖ = 1) (hne : ¬RegularChamber B K) :
    regularPrice n K < price (basisForm B) :=
  (p.localized hn he hs hk hk₁ hb).strict hn hs hk hk₁ hb hne

end SphericalCovering.ExteriorHigh.Weights
