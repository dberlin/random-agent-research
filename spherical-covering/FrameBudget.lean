module

public import Mathlib.Analysis.Matrix.Spectrum
public import SignedScore

@[expose] public section

/-! # Spectral budget of a supporting chamber

The sites lie on a supporting hyperplane. Write `k = K/n` and
`d = (1-k)/(1-1/n)`. We use the genuine eigenbasis of the compression
`L = P₁(G-dI)P₁/d`, including its zero eigenvalues. -/

noncomputable section

namespace SphericalCovering.FrameBudget

open Real Matrix
open scoped RealInnerProductSpace

variable {ι E : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]

local notation "n" => (Fintype.card ι : ℝ)

/-- The height is constant, not merely a lower bound on individual projections. -/
structure Chamber (ι E : Type*) [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E] where
  v : ι → E
  normal : E
  h : ℝ
  k : ℝ
  d : ℝ
  unit : ∀ i, ‖v i‖ = 1
  norm_normal : ‖normal‖ = 1
  height : ∀ i, ⟪normal, v i⟫ = h
  support : k ≤ h^2
  hd : 0 < d
  scale : k + (1 - (Fintype.card ι : ℝ)⁻¹)*d = 1

namespace Chamber

variable (C : Chamber ι E)

def mean : E := n⁻¹ • ∑ i, C.v i

def centered (i : ι) : E := C.v i - C.mean

def x : ℝ := (‖C.mean‖^2 - C.k)/C.d

def drift (i : ι) : ℝ := ⟪C.centered i, C.mean⟫/C.d

def L : Matrix ι ι ℝ := Matrix.of fun i j =>
  ⟪C.centered i, C.centered j⟫/C.d + n⁻¹ - (if i = j then 1 else 0)

omit [Nonempty ι] in
lemma L_apply (i j : ι) : C.L i j = ⟪C.centered i, C.centered j⟫/C.d + n⁻¹ -
    (if i = j then 1 else 0) := rfl

omit [Nonempty ι] in
lemma symm (i j : ι) : C.L i j = C.L j i := by
  by_cases h : i = j
  · rw [h]
  rw [L_apply, L_apply, real_inner_comm]
  simp [h, Ne.symm h]

omit [Nonempty ι] in
lemma hermitian : C.L.IsHermitian := Matrix.IsHermitian.ext fun i j => by
  simpa using C.symm j i

omit [DecidableEq ι] in
lemma mean_height : ⟪C.normal, C.mean⟫ = C.h := by
  have hn : n ≠ 0 := by positivity
  unfold mean
  rw [real_inner_smul_right, inner_sum]
  simp [C.height, hn]

omit [DecidableEq ι] in
lemma centered_sum : ∑ i, C.centered i = 0 := by
  have hn : n ≠ 0 := by positivity
  unfold centered mean
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℝ,
    smul_smul, mul_inv_cancel₀ hn, one_smul, sub_self]

omit [DecidableEq ι] [Nonempty ι] in
lemma normal_residual (v : E) (h : ⟪C.normal, v⟫ = C.h) :
    ‖v - C.h • C.normal‖^2 = ‖v‖^2 - C.h^2 := by
  rw [norm_sub_sq_real, real_inner_smul_right, real_inner_comm, h,
    norm_smul, C.norm_normal, Real.norm_eq_abs, mul_one, sq_abs]
  ring

omit [DecidableEq ι] in
lemma x_nonneg : 0 ≤ C.x := by
  apply div_nonneg _ C.hd.le
  linarith only [C.normal_residual C.mean C.mean_height, C.support,
    sq_nonneg ‖C.mean - C.h • C.normal‖]

lemma row_zero (i : ι) : ∑ j, C.L i j = 0 := by
  have hn : n ≠ 0 := by positivity
  simp only [L_apply, div_eq_mul_inv, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    ← Finset.sum_mul, ← inner_sum, C.centered_sum]
  simp [hn]

omit [DecidableEq ι] in
lemma drift_sum : ∑ i, C.drift i = 0 := by
  simp only [drift, div_eq_mul_inv, ← Finset.sum_mul, ← sum_inner, C.centered_sum,
    inner_zero_left, zero_mul]

lemma diagonal (i : ι) : C.L i i = -C.x - 2*C.drift i := by
  have hd := C.hd.ne'
  rw [L_apply, ite_eq_left rfl, real_inner_self_eq_norm_sq]
  unfold x drift centered
  rw [norm_sub_sq_real, C.unit, inner_sub_left, real_inner_self_eq_norm_sq]
  have hs := C.scale
  field_simp at hs ⊢
  linarith only [hs]

lemma signed_trace : C.L.trace = -(n*C.x) := by
  simp only [Matrix.trace, Matrix.diag_apply, diagonal, Finset.sum_sub_distrib,
    ← Finset.mul_sum, C.drift_sum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  ring

omit [DecidableEq ι] in
lemma drift_sq (i : ι) : C.drift i ^ 2 ≤ C.x * (‖C.centered i‖^2 / C.d) := by
  have h : ⟪C.centered i, C.mean - C.h • C.normal⟫ = ⟪C.centered i, C.mean⟫ := by
    rw [inner_sub_right, real_inner_smul_right, real_inner_comm C.normal,
      centered, inner_sub_right, C.height, C.mean_height]
    ring
  have hcs := norm_inner_le_norm (𝕜 := ℝ) (C.centered i) (C.mean - C.h • C.normal)
  rw [h, Real.norm_eq_abs] at hcs
  have hs := (sq_le_sq₀ (abs_nonneg _) (by positivity)).2 hcs
  rw [sq_abs, mul_pow, C.normal_residual C.mean C.mean_height] at hs
  unfold drift x
  rw [div_pow, div_mul_div_comm, sq C.d]
  apply div_le_div_of_nonneg_right _ (mul_nonneg C.hd.le C.hd.le)
  linarith only [hs, mul_le_mul_of_nonneg_left C.support (sq_nonneg ‖C.centered i‖)]

lemma drift_energy : ∑ i, C.drift i ^ 2 ≤ n*C.x := by
  have hd : ∑ i, ‖C.centered i‖^2 / C.d ≤ n := by
    have h (i) : ‖C.centered i‖^2 / C.d = C.L i i + (1 - n⁻¹) := by
      rw [L_apply, ite_eq_left rfl, real_inner_self_eq_norm_sq]
      ring
    simp_rw [h]
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have htr : ∑ i, C.L i i = -(n*C.x) := C.signed_trace
    linarith only [htr, mul_nonneg (by positivity : 0 ≤ n) C.x_nonneg,
      mul_nonneg (by positivity : 0 ≤ n) (by positivity : 0 ≤ n⁻¹)]
  refine (Finset.sum_le_sum fun i _ => C.drift_sq i).trans ?_
  rw [← Finset.mul_sum, mul_comm n]
  exact mul_le_mul_of_nonneg_left hd C.x_nonneg

omit [DecidableEq ι] [Nonempty ι] in
lemma distance_sq (i j : ι) : ‖C.v i - C.v j‖^2 ≤ 4*C.d := by
  have h (a) : ‖C.v a - C.h • C.normal‖^2 ≤ C.d := by
    rw [C.normal_residual _ (C.height a), C.unit]
    linarith only [C.support, C.scale, mul_nonneg (by positivity : 0 ≤ n⁻¹) C.hd.le]
  have ht := norm_sub_le (C.v i - C.h • C.normal) (C.v j - C.h • C.normal)
  rw [sub_sub_sub_cancel_right] at ht
  have hs := (sq_le_sq₀ (norm_nonneg _) (by positivity)).2 ht
  linarith only [hs, h i, h j, sq_nonneg (‖C.v i - C.h • C.normal‖ - ‖C.v j - C.h • C.normal‖)]

omit [Nonempty ι] in
/-- The compressed Gram shifted by `I` is a sum of two squares. -/
lemma quadratic (y : ι → ℝ) :
    ∑ i, y i * (∑ j, C.L i j * y j) =
      ‖∑ i, y i • C.centered i‖^2 / C.d + n⁻¹*(∑ i, y i)^2 - ∑ i, y i ^ 2 := by
  have row (i) : ∑ j, C.L i j * y j =
      ⟪C.centered i, ∑ j, y j • C.centered j⟫ / C.d + n⁻¹*(∑ j, y j) - y i := by
    simp only [L_apply, sub_mul, add_mul, Finset.sum_sub_distrib, Finset.sum_add_distrib,
      inner_sum, real_inner_smul_right, ← Finset.mul_sum, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    rw [div_eq_mul_inv, Finset.sum_mul]
    congr 2
    exact Finset.sum_congr rfl fun j _ => by ring
  simp_rw [row, mul_sub, mul_add]
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_mul,
    ← real_inner_self_eq_norm_sq, sum_inner, div_eq_mul_inv, Finset.sum_mul _ _ C.d⁻¹]
  simp only [real_inner_smul_left, sq]
  congr 2
  · exact Finset.sum_congr rfl fun i _ => by ring
  · ring

/-! ## Spectral calculus in the actual orthogonal eigenbasis -/

section Spectral

omit [Nonempty ι]

def ev : ι → ℝ := C.hermitian.eigenvalues

def Q : Matrix ι ι ℝ := C.hermitian.eigenvectorUnitary

def op (f : ι → ℝ) : Matrix ι ι ℝ := C.Q * Matrix.diagonal f * star C.Q

def H : Matrix ι ι ℝ := C.op fun a => |C.ev a|

def B (i j : ι) : ℝ := C.H i i + C.H j j - 2*C.H i j

def t : ℝ := C.H.trace / n

def U : ℝ := (∑ i, C.H i i ^ 2) / n

def pairMoment : ℝ := (∑ i, ∑ j, C.B i j ^ 2) / n^2

lemma QtQ : star C.Q * C.Q = 1 := Unitary.coe_star_mul_self C.hermitian.eigenvectorUnitary

lemma QQt : C.Q * star C.Q = 1 := Unitary.coe_mul_star_self C.hermitian.eigenvectorUnitary

lemma row_orth (i j : ι) : ∑ a, C.Q i a * C.Q j a = if i = j then 1 else 0 := by
  simpa only [Matrix.mul_apply, Matrix.star_apply, star_trivial, Matrix.one_apply]
    using congrArg (fun M : Matrix ι ι ℝ => M i j) C.QQt

lemma col_norm (a : ι) : ∑ i, C.Q i a ^ 2 = 1 := by
  simpa only [Matrix.mul_apply, Matrix.star_apply, star_trivial, Matrix.one_apply,
    ite_true, sq] using congrArg (fun M : Matrix ι ι ℝ => M a a) C.QtQ

lemma row_norm (i : ι) : ∑ a, C.Q i a ^ 2 = 1 := by
  simpa only [sq, ite_true] using C.row_orth i i

lemma op_apply (f : ι → ℝ) (i j : ι) :
    C.op f i j = ∑ a, C.Q i a * f a * C.Q j a := by
  rw [op, Matrix.mul_apply]
  simp only [Matrix.mul_diagonal, Matrix.star_apply, star_trivial]

lemma op_trace (f : ι → ℝ) : (C.op f).trace = ∑ a, f a := by
  rw [op, Matrix.trace_mul_cycle, C.QtQ, Matrix.one_mul, Matrix.trace_diagonal]

lemma op_mul (f g : ι → ℝ) : C.op f * C.op g = C.op (fun a => f a * g a) := by
  unfold op
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_assoc (C.Q * Matrix.diagonal f),
    C.QtQ, Matrix.mul_one, Matrix.mul_assoc C.Q, Matrix.diagonal_mul_diagonal]

lemma op_ev : C.op C.ev = C.L := by
  simpa only [op, ev, Q, Unitary.conjStarAlgAut_apply, RCLike.ofReal_real_eq_id,
    Function.id_comp] using C.hermitian.spectral_theorem.symm

lemma eigen (a i : ι) : ∑ j, C.L i j * C.Q j a = C.ev a * C.Q i a := by
  have h := congrFun (C.hermitian.mulVec_eigenvectorBasis a) i
  simpa only [ev, Q, Matrix.IsHermitian.eigenvectorUnitary_apply, Matrix.mulVec,
    dotProduct, Pi.smul_apply, smul_eq_mul] using h

lemma eigen_lower (a : ι) : -1 ≤ C.ev a := by
  have h := C.quadratic (fun i => C.Q i a)
  simp_rw [C.eigen a, C.col_norm a] at h
  have hsum : ∑ i, C.Q i a * (C.ev a * C.Q i a) = C.ev a := by
    simp_rw [mul_left_comm (C.Q _ a) (C.ev a), ← sq, ← Finset.mul_sum, C.col_norm a, mul_one]
  rw [hsum] at h
  have hd := C.hd
  rw [h]
  exact le_sub_iff_add_le.mpr (by rw [neg_add_cancel]; positivity)

lemma op_pair (f : ι → ℝ) (i j : ι) :
    C.op f i i + C.op f j j - 2*C.op f i j =
      ∑ a, f a * (C.Q i a - C.Q j a)^2 := by
  simp only [op_apply, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring

lemma H_symm (i j : ι) : C.H i j = C.H j i := by
  unfold H
  rw [op_apply, op_apply]
  exact Finset.sum_congr rfl fun _ _ => by ring

lemma H_diag_nonneg (i : ι) : 0 ≤ C.H i i := by
  rw [H, op_apply]
  refine Finset.sum_nonneg fun a _ => ?_
  rw [mul_right_comm, ← sq]
  positivity

lemma H_diag_upper (i : ι) : C.H i i ≤ 2 + C.L i i := by
  have h (a) : |C.ev a| ≤ 2 + C.ev a :=
    abs_le.mpr ⟨by linarith only [C.eigen_lower a], by linarith⟩
  rw [H, ← C.op_ev, op_apply, op_apply]
  nth_rw 1 [← mul_one (2:ℝ), ← C.row_norm i]
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun a _ => by
    linarith only [mul_le_mul_of_nonneg_right (h a) (sq_nonneg (C.Q i a))]

lemma B_nonneg (i j : ι) : 0 ≤ C.B i j := by
  rw [B, H, op_pair]
  exact Finset.sum_nonneg fun _ _ => by positivity

lemma B_upper (i j : ι) : C.B i j ≤ 6 := by
  by_cases h : i = j
  · rw [h, B]
    linarith
  have hdist : C.L i i + C.L j j - 2*C.L i j ≤ 2 := by
    have h' : ‖C.centered i - C.centered j‖^2 ≤ 4*C.d := by
      unfold centered
      rw [sub_sub_sub_cancel_right]
      exact C.distance_sq i j
    rw [norm_sub_sq_real] at h'
    simp only [L_apply, ite_true, h, ite_false, real_inner_self_eq_norm_sq]
    have hd := C.hd
    field_simp
    linarith only [h']
  have hq : ∑ a, (C.Q i a - C.Q j a)^2 = 2 := by
    have ho := C.row_orth i j
    rw [ite_eq_right h] at ho
    simp_rw [sub_sq, mul_assoc (2:ℝ), Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, C.row_norm i, C.row_norm j, ho]
    norm_num
  have hbound : C.B i j ≤ 2*(∑ a, (C.Q i a - C.Q j a)^2) +
      (C.L i i + C.L j j - 2*C.L i j) := by
    rw [B, H, op_pair, ← C.op_ev, op_pair, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun a _ => ?_
    have h' : |C.ev a| ≤ 2 + C.ev a :=
      abs_le.mpr ⟨by linarith only [C.eigen_lower a], by linarith⟩
    linarith only [mul_le_mul_of_nonneg_right h' (sq_nonneg (C.Q i a - C.Q j a))]
  linarith only [hbound, hq, hdist]

lemma t_nonneg : 0 ≤ C.t :=
  div_nonneg (Finset.sum_nonneg fun i _ => C.H_diag_nonneg i) (by positivity)

lemma U_nonneg : 0 ≤ C.U :=
  div_nonneg (Finset.sum_nonneg fun i _ => sq_nonneg _) (by positivity)

lemma Frobenius : ∑ i, ∑ j, C.H i j ^ 2 = ∑ a, C.ev a ^ 2 := by
  have h : (C.H * C.H).trace = ∑ a, C.ev a ^ 2 := by
    rw [H, C.op_mul, C.op_trace]
    simp only [← sq, sq_abs]
  rw [← h]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
    rw [C.H_symm j i, sq]

lemma nuclear_sum : C.H.trace = ∑ a, |C.ev a| := C.op_trace _

end Spectral

lemma ev_sum : ∑ a, C.ev a = -(n*C.x) := by rw [← C.op_trace, C.op_ev, C.signed_trace]

lemma H_row_zero (i : ι) : ∑ j, C.H i j = 0 := by
  have hz (a) : C.ev a * ∑ j, C.Q j a = 0 := by
    rw [Finset.mul_sum]
    simp_rw [← C.eigen a]
    rw [Finset.sum_comm]
    simp only [← Finset.sum_mul, C.symm _ _, C.row_zero, zero_mul, Finset.sum_const_zero]
  simp only [H, op_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun a _ => ?_
  rw [← Finset.mul_sum, mul_assoc]
  rcases mul_eq_zero.mp (hz a) with h | h <;> simp [h]

lemma t_upper : C.t ≤ 2 := by
  have h : (∑ i, C.H i i) ≤ ∑ i, (2 + C.L i i) :=
    Finset.sum_le_sum fun i _ => C.H_diag_upper i
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h
  have htr : ∑ i, C.L i i = -(n*C.x) := C.signed_trace
  rw [t, div_le_iff₀ (by positivity)]
  change (∑ i, C.H i i) ≤ _
  linarith only [h, htr, mul_nonneg (by positivity : 0 ≤ n) C.x_nonneg]

lemma positive_sum :
    ∑ a, (|C.ev a| + C.ev a)/2 = (C.H.trace - n*C.x)/2 := by
  simp only [div_eq_mul_inv, ← Finset.sum_mul, Finset.sum_add_distrib, ← C.nuclear_sum, C.ev_sum]
  ring

lemma trace_square : (∑ i, ∑ j, C.H i j ^ 2) ≤ C.H.trace^2/4 + C.H.trace := by
  let f := fun a => (|C.ev a| + C.ev a)/2
  have hf (a) : 0 ≤ f a := by unfold f; linarith only [neg_le_abs (C.ev a)]
  have hsum : ∑ a, f a ≤ C.H.trace / 2 := by
    unfold f
    rw [C.positive_sum]
    linarith only [mul_nonneg (by positivity : 0 ≤ n) C.x_nonneg]
  have hsq (a) : C.ev a ^ 2 ≤ f a * (∑ b, f b) + |C.ev a| := by
    have hle : f a ≤ ∑ b, f b := Finset.single_le_sum (fun b _ => hf b) (Finset.mem_univ a)
    have hmul := mul_le_mul_of_nonneg_left hle (hf a)
    unfold f at *
    rcases le_total 0 (C.ev a) with ha | ha
    · rw [abs_of_nonneg ha] at hmul ⊢
      linarith only [hmul, ha]
    · rw [abs_of_nonpos ha] at hmul ⊢
      linarith only [hmul, mul_nonpos_of_nonpos_of_nonneg ha (sub_nonneg.mpr (C.eigen_lower a))]
  rw [C.Frobenius]
  refine (Finset.sum_le_sum fun a _ => hsq a).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← C.nuclear_sum]
  have hp := Finset.sum_nonneg (s := Finset.univ) (fun a _ => hf a)
  linarith only [(sq_le_sq₀ hp (hp.trans hsum)).2 hsum]

lemma pair_mean : (∑ i, ∑ j, C.B i j) / n^2 = 2*C.t := by
  have ht : ∑ i, C.H i i = C.H.trace := rfl
  simp only [B, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    C.H_row_zero, mul_zero, sub_zero, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ht]
  unfold t
  field_simp
  ring

lemma pair_expansion :
    (∑ i, ∑ j, C.B i j ^ 2) = 2*n*(∑ i, C.H i i ^ 2) + 2*C.H.trace^2 +
      4*(∑ i, ∑ j, C.H i j ^ 2) := by
  have cross : (∑ i, ∑ j, C.H i i * C.H i j) = 0 := by
    simp only [← Finset.mul_sum, C.H_row_zero, mul_zero, Finset.sum_const_zero]
  have cross' : (∑ i, ∑ j, C.H j j * C.H i j) = 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [← Finset.mul_sum]
    simp_rw [C.H_symm _ j, C.H_row_zero, mul_zero]
  have h (i j) : C.B i j ^ 2 =
      C.H i i ^ 2 + C.H j j ^ 2 + 2*(C.H i i*C.H j j) -
      4*(C.H i i*C.H i j) - 4*(C.H j j*C.H i j) + 4*C.H i j ^ 2 := by
    unfold B
    ring
  simp only [h, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  simp only [← Finset.mul_sum (a := (4:ℝ)), ← Finset.mul_sum (a := (2:ℝ)), cross, cross',
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have ht : ∑ i, C.H i i = C.H.trace := rfl
  simp only [← Finset.mul_sum, ← Finset.sum_mul, ht]
  ring

lemma pair_moment_le : C.pairMoment ≤ 2*C.U + 3*C.t^2 + 4*C.t/n := by
  have hn : 0 < n := by positivity
  rw [pairMoment, C.pair_expansion, U, t]
  field_simp
  linarith only [C.trace_square]

lemma diagonal_budget : C.U ≤ 2*C.t + 2*√(C.U*C.x) := by
  have hn : 0 < n := by positivity
  have h (i) : C.H i i ^ 2 ≤ 2*C.H i i + 2*(C.H i i * (-C.drift i)) := by
    have hd := C.H_diag_upper i
    rw [C.diagonal] at hd
    linarith only [mul_le_mul_of_nonneg_right hd (C.H_diag_nonneg i),
      mul_nonneg C.x_nonneg (C.H_diag_nonneg i)]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i => C.H i i)
    (fun i => -C.drift i)
  simp only [neg_sq] at hcs
  have hs : (∑ i, C.H i i * -C.drift i) / n ≤ √(C.U*C.x) := by
    apply Real.le_sqrt_of_sq_le
    have hh := hcs.trans (mul_le_mul_of_nonneg_left C.drift_energy
      (Finset.sum_nonneg fun _ _ => sq_nonneg _))
    rw [U, div_pow, div_mul_eq_mul_div, div_le_div_iff₀ (pow_pos hn 2) hn]
    linarith only [mul_le_mul_of_nonneg_right hh hn.le]
  have hu := Finset.sum_le_sum (s := Finset.univ) fun i _ => h i
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hu
  have ht : ∑ i, C.H i i = C.H.trace := rfl
  rw [ht] at hu
  calc
    C.U ≤ (2*C.H.trace + 2*∑ i, C.H i i * -C.drift i) / n :=
      div_le_div_of_nonneg_right hu hn.le
    _ = 2*C.t + 2*((∑ i, C.H i i * -C.drift i)/n) := by unfold t; ring
    _ ≤ _ := add_le_add (le_refl _) (mul_le_mul_of_nonneg_left hs (by norm_num))

/-- In a single cone the actual spectral pair second moment fits the score
envelope as soon as its two scalar budget tests hold. -/
theorem score_second_moment (p : SignedScore.Envelope) (hx : C.x ≤ p.x)
    (ht : C.t^2 ≤ 36*p.Z) (hr : 1/n ≤ p.r) : C.pairMoment ≤ p.V C.t := by
  refine p.second_moment C.U_nonneg (C.diagonal_budget.trans ?_) ht
    (C.pair_moment_le.trans ?_)
  · exact add_le_add (le_refl _) (mul_le_mul_of_nonneg_left
      (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hx C.U_nonneg)) (by norm_num))
  · rw [div_eq_mul_inv]
    rw [one_div] at hr
    linarith only [mul_le_mul_of_nonneg_right hr C.t_nonneg]

/-! ## Removing the common direction without a dimension toll

The proof uses the eigenvectors of the original Gram matrix directly.
Instead of inverting a Schur complement, a single vector represents the
off-diagonal functional on the ambient space. Bessel on the low singular
directions then pays the rank-one charge. -/

section Original

omit [Nonempty ι]

def G : Matrix ι ι ℝ := Matrix.of fun i j => ⟪C.v i, C.v j⟫

omit [DecidableEq ι] in
lemma G_hermitian : C.G.IsHermitian := Matrix.IsHermitian.ext fun i j => by
  simp only [G, of_apply, star_trivial, real_inner_comm (C.v i)]

def g : ι → ℝ := C.G_hermitian.eigenvalues

def R : Matrix ι ι ℝ := C.G_hermitian.eigenvectorUnitary

def image (a : ι) : E := ∑ i, C.R i a • C.v i

def total (a : ι) : ℝ := ∑ i, C.R i a

def shifted (a : ι) : E := C.image a - C.total a • C.mean

def compressed (a : ι) : ℝ := (star C.R * C.L * C.R) a a

def low : Finset ι := Finset.univ.filter fun a => C.g a ≤ C.d

/-- Normalized trace of the deficit `(dI-G)₊`. -/
def deficit : ℝ := (∑ a ∈ C.low, (1 - C.g a/C.d)) / n

def witness : E := C.mean - (‖C.mean‖^2 / C.h) • C.normal

def A : ℝ := C.k - C.d*n⁻¹

def D : ℝ := ‖C.mean‖^2 - C.d*n⁻¹

lemma RtR : star C.R * C.R = 1 := Unitary.coe_star_mul_self C.G_hermitian.eigenvectorUnitary

lemma RRt : C.R * star C.R = 1 := Unitary.coe_mul_star_self C.G_hermitian.eigenvectorUnitary

lemma R_orth (a b : ι) : ∑ i, C.R i a * C.R i b = if a = b then 1 else 0 := by
  simpa only [Matrix.mul_apply, Matrix.star_apply, star_trivial, Matrix.one_apply]
    using congrArg (fun M : Matrix ι ι ℝ => M a b) C.RtR

lemma image_inner (a b : ι) : ⟪C.image a, C.image b⟫ = if a = b then C.g b else 0 := by
  have h (i) : ⟪C.v i, C.image b⟫ = C.g b * C.R i b := by
    have hg := congrFun (C.G_hermitian.mulVec_eigenvectorBasis b) i
    simp only [image, inner_sum, real_inner_smul_right]
    simpa only [G, of_apply, g, R, Matrix.IsHermitian.eigenvectorUnitary_apply,
      Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, mul_comm] using hg
  unfold image at *
  simp only [sum_inner, real_inner_smul_left, h, mul_left_comm (C.R _ a) (C.g b),
    ← Finset.mul_sum, C.R_orth, mul_ite, mul_one, mul_zero]

lemma image_norm (a : ι) : ‖C.image a‖^2 = C.g a := by
  rw [← real_inner_self_eq_norm_sq, C.image_inner, ite_eq_left rfl]

lemma image_low_bessel (u : E) :
    ∑ a ∈ C.low, ⟪C.image a, u⟫^2 ≤ C.d * ‖u‖^2 := by
  let y := ∑ a ∈ C.low, ⟪C.image a, u⟫ • C.image a
  have hy : ⟪y, u⟫ = ∑ a ∈ C.low, ⟪C.image a, u⟫^2 := by
    simp only [y, sum_inner, real_inner_smul_left, sq]
  have hy' : ‖y‖^2 ≤ C.d * ∑ a ∈ C.low, ⟪C.image a, u⟫^2 := by
    rw [← real_inner_self_eq_norm_sq, Finset.mul_sum]
    unfold y
    rw [sum_inner]
    refine Finset.sum_le_sum fun a ha => ?_
    rw [real_inner_smul_left, inner_sum]
    simp only [real_inner_smul_right, C.image_inner, mul_ite, mul_zero, Finset.sum_ite_eq, ha,
      ite_true]
    have hle := (Finset.mem_filter.mp ha).2
    linarith only [mul_le_mul_of_nonneg_right hle (sq_nonneg ⟪C.image a, u⟫)]
  have h := norm_sub_sq_real y (C.d • u)
  rw [real_inner_smul_right, hy, norm_smul, Real.norm_eq_abs, abs_of_pos C.hd] at h
  apply le_of_mul_le_mul_left _ C.hd
  linarith only [h, hy', sq_nonneg ‖y - C.d • u‖]

lemma compressed_eq (a : ι) : C.compressed a =
    ‖C.shifted a‖^2/C.d + n⁻¹*(C.total a)^2 - 1 := by
  have hy : ∑ i, C.R i a ^ 2 = 1 := by simpa only [sq, ite_true] using C.R_orth a a
  have hs : ∑ i, C.R i a • C.centered i = C.shifted a := by
    simp only [shifted, image, total, centered, smul_sub, Finset.sum_sub_distrib, Finset.sum_smul]
  have h := C.quadratic fun i => C.R i a
  rw [hs, hy] at h
  rw [compressed, Matrix.mul_assoc, Matrix.mul_apply]
  simp only [Matrix.mul_apply, Matrix.star_apply, star_trivial]
  exact h

lemma compressed_decomposition (a : ι) :
    C.compressed a = ∑ b, C.ev b * ((star C.R * C.Q) a b)^2 := by
  have h : star C.R * C.L * C.R =
      (star C.R * C.Q) * Matrix.diagonal C.ev * star (star C.R * C.Q) := by
    rw [← C.op_ev, op, star_mul, star_star]
    simp only [Matrix.mul_assoc]
  rw [compressed, h, Matrix.mul_apply]
  simp only [Matrix.mul_diagonal, Matrix.star_apply, star_trivial]
  exact Finset.sum_congr rfl fun _ _ => by ring

lemma rotated_norm (b : ι) : ∑ a, ((star C.R * C.Q) a b)^2 = 1 := by
  have h : star (star C.R * C.Q) * (star C.R * C.Q) = 1 := by
    rw [star_mul, star_star, Matrix.mul_assoc, ← Matrix.mul_assoc C.R, C.RRt, Matrix.one_mul,
      C.QtQ]
  have aux (M : Matrix ι ι ℝ) (hM : star M * M = 1) : ∑ a, M a b ^ 2 = 1 := by
    simpa only [Matrix.mul_apply, Matrix.star_apply, star_trivial, Matrix.one_apply, ite_true, sq]
      using congrArg (fun N : Matrix ι ι ℝ => N b b) hM
  exact aux _ h

end Original

lemma negative_trace :
    (∑ a ∈ C.low, -C.compressed a) ≤ (C.H.trace + n*C.x) / 2 := by
  let f := fun b => (|C.ev b| - C.ev b)/2
  have hf (b) : 0 ≤ f b := by unfold f; linarith only [le_abs_self (C.ev b)]
  have h (a) : -C.compressed a ≤ ∑ b, f b * ((star C.R * C.Q) a b)^2 := by
    rw [C.compressed_decomposition, ← Finset.sum_neg_distrib]
    exact Finset.sum_le_sum fun b _ => by
      rw [← neg_mul]
      exact mul_le_mul_of_nonneg_right (by unfold f; linarith only [neg_le_abs (C.ev b)])
        (sq_nonneg _)
  refine (Finset.sum_le_sum fun a _ => h a).trans ?_
  rw [Finset.sum_comm]
  have hsum : (∑ b, f b) = (C.H.trace + n*C.x)/2 := by
    simp only [f, div_eq_mul_inv, ← Finset.sum_mul, Finset.sum_sub_distrib,
      ← C.nuclear_sum, C.ev_sum]
    ring
  rw [← hsum]
  refine Finset.sum_le_sum fun b _ => ?_
  rw [← Finset.mul_sum]
  have hnorm := Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.subset_univ C.low) (fun a _ _ => sq_nonneg ((star C.R * C.Q) a b))
  rw [C.rotated_norm b] at hnorm
  exact mul_le_of_le_one_right (hf b) hnorm

omit [DecidableEq ι] in
lemma D_pos (ha : 0 < C.A) : 0 < C.D := by
  have h := C.x_nonneg
  unfold x at h
  have h' := (le_div_iff₀ C.hd).mp h
  unfold A at ha
  unfold D
  linarith only [ha, h']

omit [DecidableEq ι] in
lemma h_sq_pos (ha : 0 < C.A) : 0 < C.h^2 := by
  unfold A at ha
  linarith only [ha, C.support, mul_nonneg C.hd.le (by positivity : 0 ≤ n⁻¹)]

omit [DecidableEq ι] in
lemma witness_norm (ha : 0 < C.A) :
    ‖C.witness‖^2 * C.A ≤ C.d*C.x*C.D := by
  have hh := C.h_sq_pos ha
  have hh' : C.h ≠ 0 := by intro he; rw [he] at hh; norm_num at hh
  have hs : ‖C.witness‖^2 * C.h^2 = ‖C.mean‖^2 * (‖C.mean‖^2 - C.h^2) := by
    rw [witness, norm_sub_sq_real, real_inner_smul_right, real_inner_comm, C.mean_height,
      norm_smul, C.norm_normal, Real.norm_eq_abs, mul_one, sq_abs]
    field_simp
    ring
  have hd : C.d*C.x = ‖C.mean‖^2 - C.k := mul_div_cancel₀ _ C.hd.ne'
  have hdiff : 0 ≤ ‖C.mean‖^2 - C.k := hd ▸ mul_nonneg C.hd.le C.x_nonneg
  have haux : ‖C.mean‖^2*C.A ≤ C.h^2*C.D := by
    have hd' := C.D_pos ha
    have he := mul_le_mul_of_nonneg_right C.support hd'.le
    unfold A D at *
    linarith only [he, mul_nonneg hdiff (mul_nonneg C.hd.le (by positivity : 0 ≤ n⁻¹))]
  apply le_of_mul_le_mul_right _ hh
  rw [hd]
  linarith only [congrArg (fun t : ℝ => t*C.A) hs, mul_le_mul_of_nonneg_right haux hdiff,
    mul_le_mul_of_nonneg_right C.support (mul_nonneg (sq_nonneg ‖C.mean‖) ha.le)]

lemma schur_column (ha : 0 < C.A) (a : ι) :
    1 - C.g a/C.d ≤ -C.compressed a + ⟪C.image a, C.witness⟫^2/(C.d*C.D) := by
  have hh := C.h_sq_pos ha
  have hh' : C.h ≠ 0 := by intro he; rw [he] at hh; norm_num at hh
  have hu : ⟪C.image a, C.normal⟫ = C.total a * C.h := by
    rw [real_inner_comm]
    simp only [image, total, inner_sum, real_inner_smul_right, C.height, Finset.sum_mul]
  have hc : ⟪C.image a, C.witness⟫ = ⟪C.image a, C.mean⟫ - C.total a * ‖C.mean‖^2 := by
    rw [witness, inner_sub_right, real_inner_smul_right, hu]
    field_simp
  have hs : C.compressed a = C.g a/C.d - 1 -
      (2*C.total a * ⟪C.image a, C.witness⟫ + (C.total a)^2*C.D)/C.d := by
    rw [compressed_eq, shifted, norm_sub_sq_real, norm_smul, Real.norm_eq_abs, mul_pow,
      sq_abs, real_inner_smul_right, hc, C.image_norm, D]
    have hd := C.hd.ne'
    field_simp
    ring
  rw [hs]
  have hD := C.D_pos ha
  have hd := C.hd
  suffices 0 ≤ (2*C.total a*⟪C.image a, C.witness⟫ + (C.total a)^2*C.D)/C.d +
      ⟪C.image a, C.witness⟫^2/(C.d*C.D) by linarith only [this]
  rw [← div_div, div_right_comm, ← add_div, le_div_iff₀ hd, zero_mul]
  field_simp
  linarith only [sq_nonneg (⟪C.image a, C.witness⟫ + C.total a*C.D)]

/-- No loss of a row in the Schur estimate. `k₀` is any lower bound on
the unnormalized parameter `K = n*k` when `d ≤ 1`. -/
theorem deficit_le {k₀ : ℝ} (hk : 1 < k₀) (hk' : k₀*C.d ≤ n*C.k) :
    C.deficit ≤ C.t/2 + (1/2 + 1/(k₀-1))*C.x := by
  have hn : 0 < n := by positivity
  have hd := C.hd
  have hka : (k₀-1)*C.d ≤ n*C.A := by
    unfold A
    rw [mul_sub, ← mul_assoc n C.d, mul_comm n C.d, mul_assoc, mul_inv_cancel₀ hn.ne']
    linarith only [hk']
  have hkp := sub_pos.mpr hk
  have ha : 0 < C.A := pos_of_mul_pos_right ((mul_pos hkp hd).trans_le hka) hn.le
  have hD := C.D_pos ha
  have hw : (∑ a ∈ C.low, ⟪C.image a, C.witness⟫^2) / (C.d*C.D) ≤ n*C.x/(k₀-1) := by
    refine (div_le_div_of_nonneg_right (C.image_low_bessel C.witness)
      (mul_pos hd hD).le).trans ?_
    rw [mul_div_mul_left _ _ hd.ne', div_le_div_iff₀ hD hkp]
    apply le_of_mul_le_mul_left _ hd
    linarith only [mul_le_mul_of_nonneg_left hka (sq_nonneg ‖C.witness‖),
      mul_le_mul_of_nonneg_left (C.witness_norm ha) hn.le]
  have h := Finset.sum_le_sum (s := C.low) fun a _ => C.schur_column ha a
  rw [Finset.sum_add_distrib] at h
  simp only [div_eq_mul_inv, ← Finset.sum_mul] at h hw
  have hsum := h.trans (add_le_add C.negative_trace hw)
  rw [deficit, t, div_le_iff₀ hn]
  simp only [div_eq_mul_inv] at *
  linarith only [hsum, congrArg (fun y : ℝ => C.H.trace*y) (inv_mul_cancel₀ hn.ne')]

end Chamber

/-! ## Compression and deletion of missed sites

For any real symmetric matrix `M`, `shortfall h d` is the (unnormalized)
sum of `max (1 - λ/d) 0`. A coordinate compression costs at most the
number of deleted coordinates. Adding arbitrary sites cannot increase it. -/

section Compression

omit [Nonempty ι]

variable {M : Matrix ι ι ℝ}

def shortfall (h : M.IsHermitian) (d : ℝ) : ℝ :=
  ∑ i, max (1 - h.eigenvalues i / d) 0

omit [DecidableEq ι] in
private lemma column_energy (R : Matrix ι ι ℝ) (a : ι) :
    (star R * R) a a = ∑ i, R i a ^ 2 := by
  simp only [Matrix.mul_apply, Matrix.star_apply, star_trivial, sq]

omit [DecidableEq ι] in
private lemma row_energy (R : Matrix ι ι ℝ) (a : ι) :
    (R * star R) a a = ∑ i, R a i ^ 2 := by
  simp only [Matrix.mul_apply, Matrix.star_apply, star_trivial, sq]

private lemma conjugate_diag (h : M.IsHermitian) (W : Matrix ι ι ℝ) (a : ι) :
    (star W * M * W) a a = ∑ j, h.eigenvalues j *
      ((star W * (h.eigenvectorUnitary : Matrix ι ι ℝ)) a j)^2 := by
  let R : Matrix ι ι ℝ := h.eigenvectorUnitary
  have he : M = R * Matrix.diagonal h.eigenvalues * star R := by
    simpa only [R, Unitary.conjStarAlgAut_apply, RCLike.ofReal_real_eq_id,
      Function.id_comp] using h.spectral_theorem
  have he' : star W * M * W =
      (star W * R) * Matrix.diagonal h.eigenvalues * star (star W * R) := by
    conv_lhs => rw [he]
    rw [star_mul, star_star]
    simp only [Matrix.mul_assoc]
  rw [he', Matrix.mul_apply]
  simp only [Matrix.mul_diagonal, Matrix.star_apply, star_trivial, R]
  exact Finset.sum_congr rfl fun _ _ => by ring

private lemma unitary_column {Q : Matrix ι ι ℝ} (hQ : star Q * Q = 1) (i : ι) :
    ∑ j, Q j i ^ 2 = 1 := by rw [← column_energy, hQ, Matrix.one_apply, ite_eq_left rfl]

private lemma eigen_diag (h : M.IsHermitian) (i : ι) :
    (star (h.eigenvectorUnitary : Matrix ι ι ℝ) * M *
      (h.eigenvectorUnitary : Matrix ι ι ℝ)) i i = h.eigenvalues i := by
  rw [conjugate_diag h, Unitary.coe_star_mul_self]
  simp [Matrix.one_apply, ite_pow]

/-- Trace variational inequality, with an explicit charge for lost mass. -/
private lemma compressed_shortfall (h : M.IsHermitian) (d : ℝ) (W : Matrix ι ι ℝ)
    (hcol : ∀ a, ∑ i, W i a ^ 2 ≤ 1)
    (hrow : ∀ j, ∑ a, ((star W * (h.eigenvectorUnitary : Matrix ι ι ℝ)) a j)^2 ≤ 1) :
    ∑ a, max (1 - (star W * M * W) a a / d) 0 ≤ shortfall h d +
      ∑ a, (1 - ∑ i, W i a ^ 2) := by
  let R : Matrix ι ι ℝ := h.eigenvectorUnitary
  let Y := star W * R
  have hr : R * star R = 1 := Unitary.coe_mul_star_self h.eigenvectorUnitary
  have hmass (a) : ∑ j, Y a j ^ 2 = ∑ i, W i a ^ 2 := by
    rw [← row_energy, ← column_energy, show Y = star W * R from rfl, star_mul, star_star,
      ← Matrix.mul_assoc, Matrix.mul_assoc (star W), hr, Matrix.mul_one]
  let f := fun j => max (1 - h.eigenvalues j / d) 0
  have hf (j) : 0 ≤ f j := le_max_right _ _
  have ha (a) : max (1 - (star W * M * W) a a / d) 0 ≤
      (∑ j, f j * Y a j ^ 2) + (1 - ∑ i, W i a ^ 2) := by
    apply max_le
    · have hsum := Finset.sum_le_sum (s := Finset.univ) fun j _ =>
        mul_le_mul_of_nonneg_right (show 1 - h.eigenvalues j/d ≤ f j from le_max_left _ _)
          (sq_nonneg (Y a j))
      simp only [sub_mul, one_mul, div_mul_eq_mul_div, Finset.sum_sub_distrib, hmass] at hsum
      simp only [div_eq_mul_inv, ← Finset.sum_mul] at hsum
      rw [conjugate_diag h, div_eq_mul_inv]
      unfold Y R at hsum
      linarith only [hsum]
    · exact add_nonneg (Finset.sum_nonneg fun j _ => mul_nonneg (hf j) (sq_nonneg _))
        (sub_nonneg.mpr (hcol a))
  refine (Finset.sum_le_sum fun a _ => ha a).trans ?_
  rw [Finset.sum_add_distrib, Finset.sum_comm]
  refine add_le_add (Finset.sum_le_sum fun j _ => ?_) (le_refl _)
  rw [← Finset.mul_sum]
  exact mul_le_of_le_one_right (hf j) (hrow j)

private lemma unitary_shortfall (h : M.IsHermitian) (d : ℝ) (V : Matrix ι ι ℝ)
    (hv : star V * V = 1) (hv' : V * star V = 1) :
    ∑ a, max (1 - (star V * M * V) a a / d) 0 ≤ shortfall h d := by
  let R : Matrix ι ι ℝ := h.eigenvectorUnitary
  have hu : star (star V * R) * (star V * R) = 1 := by
    rw [star_mul, star_star, Matrix.mul_assoc, ← Matrix.mul_assoc V, hv', Matrix.one_mul]
    exact Unitary.coe_star_mul_self h.eigenvectorUnitary
  have hb := compressed_shortfall h d V (fun a => (unitary_column hv a).le)
    (fun j => (unitary_column hu j).le)
  simpa only [unitary_column hv, sub_self, Finset.sum_const_zero, add_zero] using hb

/-- Monotonicity under adding a family of rank-one sites, expressed using
the quadratic form and requiring no simultaneous diagonalization. -/
lemma shortfall_mono {N : Matrix ι ι ℝ} (h : M.IsHermitian) (g : N.IsHermitian)
    {d : ℝ} (hd : 0 < d)
    (hdom : ∀ (V : Matrix ι ι ℝ) (a : ι), (star V * M * V) a a ≤ (star V * N * V) a a) :
    shortfall g d ≤ shortfall h d := by
  let V : Matrix ι ι ℝ := g.eigenvectorUnitary
  refine le_trans ?_ (unitary_shortfall h d V (Unitary.coe_star_mul_self g.eigenvectorUnitary)
    (Unitary.coe_mul_star_self g.eigenvectorUnitary))
  refine Finset.sum_le_sum fun a _ => max_le_max ?_ (le_refl _)
  have h' := hdom V a
  rw [show (star V * N * V) a a = g.eigenvalues a from eigen_diag g a] at h'
  exact sub_le_sub_left (div_le_div_of_nonneg_right h' hd.le) _

def keep (s : Finset ι) : Matrix ι ι ℝ :=
  Matrix.diagonal fun i => if i ∈ s then 1 else 0

omit [Fintype ι] in
lemma keep_star (s : Finset ι) : star (keep s) = keep s := by
  ext i j
  simp only [Matrix.star_apply, star_trivial, keep, Matrix.diagonal_apply]
  by_cases h : i = j
  · rw [h]
  simp [h, Ne.symm h]

private lemma keep_norm (s : Finset ι) (V : Matrix ι ι ℝ) (a : ι) :
    ∑ i, ((keep s * V) i a)^2 = ∑ i ∈ s, V i a ^ 2 := by
  simp [keep, Matrix.diagonal_mul, ite_pow]

private lemma keep_le (s : Finset ι) {V : Matrix ι ι ℝ} (hv : star V * V = 1) (a : ι) :
    ∑ i, ((keep s * V) i a)^2 ≤ 1 := by
  rw [keep_norm]
  exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ s)
    (fun i _ _ => sq_nonneg (V i a))).trans_eq (unitary_column hv a)

lemma shortfall_keep (h : M.IsHermitian) (d : ℝ) (s : Finset ι)
    (g : (keep s * M * keep s).IsHermitian) :
    shortfall g d ≤ shortfall h d + (n - s.card) := by
  let V : Matrix ι ι ℝ := g.eigenvectorUnitary
  let R : Matrix ι ι ℝ := h.eigenvectorUnitary
  have hv : star V * V = 1 := Unitary.coe_star_mul_self g.eigenvectorUnitary
  have hv' : V * star V = 1 := Unitary.coe_mul_star_self g.eigenvectorUnitary
  have hr : star R * R = 1 := Unitary.coe_star_mul_self h.eigenvectorUnitary
  have hrow (j) : ∑ a, ((star (keep s * V) * R) a j)^2 ≤ 1 := by
    rw [star_mul (keep s) V, keep_star, Matrix.mul_assoc, ← column_energy]
    let Y := keep s * R
    change (star (star V * Y) * (star V * Y)) j j ≤ 1
    rw [star_mul, star_star, Matrix.mul_assoc, ← Matrix.mul_assoc V, hv', Matrix.one_mul,
      column_energy]
    exact keep_le s hr j
  have hmass : ∑ a, (1 - ∑ i, ((keep s * V) i a)^2) = n - s.card := by
    simp_rw [keep_norm]
    rw [Finset.sum_sub_distrib, Finset.sum_comm]
    have hy (i) : ∑ a, V i a ^ 2 = 1 := by
      rw [← row_energy, hv', Matrix.one_apply, ite_eq_left rfl]
    simp [hy]
  have he (a) : (star (keep s * V) * M * (keep s * V)) a a = g.eigenvalues a := by
    rw [star_mul, keep_star]
    have eq : star V * keep s * M * (keep s * V) = star V * (keep s * M * keep s) * V := by
      simp only [Matrix.mul_assoc]
    rw [eq]
    exact eigen_diag g a
  have hu := compressed_shortfall h d (keep s * V) (keep_le s hv) hrow
  simp only [hmass, he] at hu
  exact hu

end Compression

namespace Chamber

variable (C : Chamber ι E) {τ : Type*} [Fintype τ]

/-- Site matrix in any orthonormal basis of the ambient space. -/
def columns (o : OrthonormalBasis ι ℝ E) : Matrix ι ι ℝ :=
  Matrix.of fun i j => ⟪o i, C.v j⟫

omit [Nonempty ι] [DecidableEq ι] in
lemma columns_gram (o : OrthonormalBasis ι ℝ E) : star (C.columns o) * C.columns o = C.G := by
  ext i j
  rw [Matrix.mul_apply]
  simp only [Matrix.star_apply, star_trivial, columns, G, Matrix.of_apply]
  simp_rw [real_inner_comm (C.v i)]
  exact o.sum_inner_mul_inner _ _

/-- Frame of the surviving active sites, plus any further tested sites.
The columns of `Z` are expressed in the same basis. -/
def tested (o : OrthonormalBasis ι ℝ E) (s : Finset ι) (Z : Matrix ι τ ℝ) : Matrix ι ι ℝ :=
  let B := C.columns o * keep s
  B * Bᴴ + Z * Zᴴ

omit [Nonempty ι] in
lemma tested_hermitian (o : OrthonormalBasis ι ℝ E) (s : Finset ι) (Z : Matrix ι τ ℝ) :
    (C.tested o s Z).IsHermitian :=
  (Matrix.isHermitian_mul_conjTranspose_self _).add (Matrix.isHermitian_mul_conjTranspose_self _)

def frame (o : OrthonormalBasis ι ℝ E) (s : Finset ι) (Z : Matrix ι τ ℝ) : ℝ :=
  shortfall (C.tested_hermitian o s Z) C.d / n

omit [Nonempty ι] in
lemma raw_shortfall : shortfall C.G_hermitian C.d = ∑ a ∈ C.low, (1 - C.g a/C.d) := by
  rw [shortfall, low, Finset.sum_filter]
  refine Finset.sum_congr rfl fun a _ => ?_
  change max (1 - C.g a/C.d) 0 = _
  by_cases h : C.g a ≤ C.d
  · rw [ite_eq_left h, max_eq_left (sub_nonneg.mpr ((div_le_one C.hd).mpr h))]
  · rw [ite_eq_right h, max_eq_right (sub_nonpos.mpr ((one_le_div C.hd).mpr (le_of_not_ge h)))]

/-- The exceptional positive trace is determined by the negative trace:
`tr G = n` because the sites are unit vectors. -/
def excess : ℝ := (∑ a, max (C.g a - C.d) 0)/n

lemma excess_eq : C.excess = 1 - C.d + C.d*C.deficit := by
  have hn : 0 < n := by positivity
  have hg : ∑ a, C.g a = n := by
    have hs := C.G_hermitian.trace_eq_sum_eigenvalues
    simpa [Matrix.trace, G, Matrix.diag_apply, real_inner_self_eq_norm_sq, C.unit, g]
      using hs.symm
  have hd := C.hd
  have h (a) : max (C.g a - C.d) 0 = C.g a - C.d + C.d * max (1 - C.g a/C.d) 0 := by
    rcases le_total (C.g a) C.d with hle | hle
    · rw [max_eq_right (sub_nonpos.mpr hle), max_eq_left
        (sub_nonneg.mpr ((div_le_one hd).mpr hle))]
      field_simp
      ring
    · rw [max_eq_left (sub_nonneg.mpr hle), max_eq_right
        (sub_nonpos.mpr ((one_le_div hd).mpr hle)), mul_zero, add_zero]
  rw [excess, deficit, ← C.raw_shortfall, shortfall]
  change _ = 1 - C.d + C.d*((∑ a, max (1 - C.g a/C.d) 0)/n)
  simp only [h, Finset.sum_add_distrib, Finset.sum_sub_distrib, hg, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum]
  rw [div_eq_iff hn.ne', add_mul, mul_assoc C.d _ n, div_mul_cancel₀ _ hn.ne']
  ring

/-- The Schur bound already controls the positive trace without any
additional `√x` charge once the lower band edge is at least three. -/
lemma excess_bound {k₀ : ℝ} (hk : 3 ≤ k₀) (hk' : k₀*C.d ≤ n*C.k) :
    C.excess ≤ 1 - C.d + C.d*(C.t/2 + C.x) := by
  rw [C.excess_eq]
  apply add_le_add (le_refl _)
  apply mul_le_mul_of_nonneg_left _ C.hd.le
  have hk₁ : 1 < k₀ := by linarith only [hk]
  have hc : 1/2 + 1/(k₀-1) ≤ 1 := by
    have hi : 1/(k₀-1) ≤ 1/2 := div_le_div_of_nonneg_left (by norm_num)
      (by norm_num) (by linarith only [hk])
    linarith only [hi]
  exact (C.deficit_le hk₁ hk').trans
    (add_le_add (le_refl _) (mul_le_of_le_one_left C.x_nonneg hc))

lemma exceptional_charge {k₀ r u : ℝ} (hk : 3 ≤ k₀) (hk' : k₀*C.d ≤ n*C.k)
    (hd : C.d ≤ 1) (hband : 1 - C.d ≤ (u-1)/(1/r-1)) :
    C.excess ≤ (u-1)/(1/r-1) + C.t/2 + C.x + √C.x := by
  have ht := C.t_nonneg
  have hx := C.x_nonneg
  have h := mul_le_of_le_one_left (show 0 ≤ C.t/2 + C.x by positivity) hd
  linarith only [C.excess_bound hk hk', hband, h, Real.sqrt_nonneg C.x]

omit [Nonempty ι] in
lemma frame_deletion (o : OrthonormalBasis ι ℝ E) (s : Finset ι) (Z : Matrix ι τ ℝ) :
    C.frame o s Z ≤ C.deficit + (n - s.card)/n := by
  let B := C.columns o * keep s
  have hB := Matrix.isHermitian_mul_conjTranspose_self B
  have hB' := Matrix.isHermitian_conjTranspose_mul_self B
  have hdom (V : Matrix ι ι ℝ) (a : ι) :
      (star V * (B * Bᴴ) * V) a a ≤ (star V * C.tested o s Z * V) a a := by
    change _ ≤ (star V * (B * Bᴴ + Z * Zᴴ) * V) a a
    rw [Matrix.mul_add, Matrix.add_mul, Matrix.add_apply]
    apply le_add_of_nonneg_right
    have he : star V * (Z * Zᴴ) * V = (Zᴴ * V)ᴴ * (Zᴴ * V) := by
      simp only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_mul,
        Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
    rw [he, Matrix.mul_apply]
    simp only [Matrix.conjTranspose_apply, star_trivial]
    exact Finset.sum_nonneg fun _ _ => mul_self_nonneg _
  have ht := shortfall_mono hB (C.tested_hermitian o s Z) C.hd hdom
  have he : hB.eigenvalues = hB'.eigenvalues :=
    (hB.eigenvalues_eq_eigenvalues_iff hB').mpr (Matrix.charpoly_mul_comm B Bᴴ)
  have hswap : shortfall hB C.d = shortfall hB' C.d := by unfold shortfall; rw [he]
  have hg : Bᴴ * B = keep s * C.G * keep s := by
    change star (C.columns o * keep s) * (C.columns o * keep s) = _
    rw [star_mul, keep_star, ← Matrix.mul_assoc, Matrix.mul_assoc (keep s), C.columns_gram]
  have hkeep : shortfall hB' C.d ≤ shortfall C.G_hermitian C.d + (n - s.card) := by
    have hG : (keep s * C.G * keep s).IsHermitian := hg ▸ hB'
    have heq := (hB'.eigenvalues_eq_eigenvalues_iff hG).mpr (congrArg Matrix.charpoly hg)
    unfold shortfall
    rw [heq]
    exact shortfall_keep C.G_hermitian C.d s hG
  rw [frame, deficit, ← C.raw_shortfall, ← add_div]
  exact div_le_div_of_nonneg_right (ht.trans (hswap.le.trans hkeep)) (by positivity)

theorem frame_penalty {k₀ : ℝ} (hk : 1 < k₀) (hk' : k₀*C.d ≤ n*C.k)
    (o : OrthonormalBasis ι ℝ E) (s : Finset ι) (Z : Matrix ι τ ℝ) :
    C.frame o s Z ≤ (n - s.card)/n + C.t/2 + (1/2 + 1/(k₀-1))*C.x := by
  linarith only [C.frame_deletion o s Z, C.deficit_le hk hk']

end Chamber

/-- The two tests at `0.15` give a square bound for a chamber without
assuming that it individually satisfies the global mean budget. -/
theorem chamber_test (C : Chamber ι E) (p : SignedScore.Band)
    (ξ ψ σ : ι × ι → ℝ) {a b z : ℝ} (ha : 0 ≤ a) (hb : 0 < b) (hz : 0 ≤ z)
    (hξ : ∀ i, 0 ≤ ξ i) (hψ : ∀ i, 0 ≤ ψ i)
    (hcross : ∀ i, C.B i.1 i.2 ≤ σ i * ξ i)
    (hσ : ∀ i, σ i ^ 2 ≤ ψ i * (2 + 2.67*p.ν*σ i))
    (hloss : ∑ i, (n^2)⁻¹ * ψ i ≤ 2*p.Z a b z)
    (hscore : ∑ i, (n^2)⁻¹ * ξ i ^ 2 ≤ p.M z)
    (h₁ : p.M 0.15 + 1.335*p.ν*√(24*p.M 0.15) ≤ 36)
    (h₂ : 4 ≤ 36*p.Z a b 0.15) : C.t^2 ≤ 36*p.Z a b z := by
  let w : ι × ι → ℝ := fun _ => (n^2)⁻¹
  let f := fun i : ι × ι => C.B i.1 i.2
  have hw (i) : 0 ≤ w i := by unfold w; positivity
  have hf (i) : 0 ≤ f i := C.B_nonneg _ _
  have hf' (i) : f i ≤ 6 := C.B_upper _ _
  have hm : ∑ i, w i * f i = 2*C.t := by
    rw [Fintype.sum_prod_type]
    simp only [f, w, ← Finset.mul_sum]
    rw [← C.pair_mean, div_eq_inv_mul]
  have hp (i) := SignedScore.pair_inequality (hψ i) (hf i) (hcross i) (hσ i)
  have h := SignedScore.averaged_pair_score w f ξ ψ hw hf hξ hψ p.hν hm hp hloss hscore
  have hmixed := SignedScore.cone_mixed w f ξ hw hf hf' hm C.t_upper hscore
  have ht : C.t^2 ≤ 4 := by
    linarith only [(sq_le_sq₀ C.t_nonneg (by norm_num : (0:ℝ) ≤ 2)).mpr C.t_upper]
  exact p.cone_test ha hb hz ht h hmixed h₁ h₂

/-! ## Averaging over the chambers

The cone weights are arbitrary nonnegative weights. In particular no uniform
distribution of the cones, and no cone-wise upper bound on `x`, is needed. -/

section Family

variable {κ : Type*} [Fintype κ] (F : κ → Chamber ι E) (w : κ → ℝ)

/-- The order of the pair matters. Equal indices are retained with charge zero. -/
def pairWeight (a : κ × ι × ι) : ℝ := w a.1 / n^2

def pair (a : κ × ι × ι) : ℝ := (F a.1).B a.2.1 a.2.2

def nuclear : ℝ := ∑ a, w a * (F a).t

def signed : ℝ := ∑ a, w a * (F a).x

def diagonalEnergy : ℝ := ∑ a, w a * (F a).U

lemma pair_mean :
    ∑ a : κ × ι × ι, pairWeight w a * pair F a = 2*nuclear F w := by
  rw [Fintype.sum_prod_type, nuclear, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Fintype.sum_prod_type]
  simp only [pairWeight, pair, ← Finset.mul_sum]
  rw [div_mul_eq_mul_div, mul_div_assoc, (F a).pair_mean]
  ring

omit [Nonempty ι] in
lemma pair_second :
    ∑ a : κ × ι × ι, pairWeight w a * pair F a ^ 2 = ∑ a, w a * (F a).pairMoment := by
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Fintype.sum_prod_type]
  simp only [pairWeight, pair, ← Finset.mul_sum, Chamber.pairMoment]
  ring

lemma diagonal_budget (hw : ∀ a, 0 ≤ w a) :
    diagonalEnergy F w ≤ 2*nuclear F w + 2*√(diagonalEnergy F w * signed F w) := by
  have hu (a) := mul_nonneg (hw a) (F a).U_nonneg
  have hx (a) := mul_nonneg (hw a) (F a).x_nonneg
  have hcs := Real.sum_sqrt_mul_sqrt_le Finset.univ hu hx
  rw [← Real.sqrt_mul (Finset.sum_nonneg fun a _ => hu a)] at hcs
  refine le_trans ?_ (add_le_add (le_refl _) (mul_le_mul_of_nonneg_left hcs (by norm_num)))
  rw [diagonalEnergy, nuclear, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun a _ => ?_
  rw [← Real.sqrt_mul (hu a),
    show w a * (F a).U * (w a * (F a).x) = w a ^ 2 * ((F a).U * (F a).x) by ring,
    Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (hw a)]
  linarith only [mul_le_mul_of_nonneg_left (F a).diagonal_budget (hw a)]

lemma mean_pair_bound (p : SignedScore.Envelope) (hw : ∀ a, 0 ≤ w a)
    (hr : 1/n ≤ p.r) (hx : signed F w ≤ p.x)
    (ht : ∑ a, w a * (F a).t ^ 2 ≤ 36*p.Z) :
    ∑ a : κ × ι × ι, pairWeight w a * pair F a ^ 2 ≤ p.V (nuclear F w) := by
  have hU : 0 ≤ diagonalEnergy F w :=
    Finset.sum_nonneg fun a _ => mul_nonneg (hw a) (F a).U_nonneg
  have hdiag := (diagonal_budget F w hw).trans (add_le_add (le_refl _)
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hx hU))
      (by norm_num)))
  rw [pair_second]
  refine p.second_moment hU hdiag ht ?_
  rw [diagonalEnergy, nuclear, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun a _ => ?_
  have h := (F a).pair_moment_le
  rw [div_eq_mul_inv] at h
  rw [one_div] at hr
  have h' : (F a).pairMoment ≤ 2*(F a).U + 3*(F a).t^2 + 4*p.r*(F a).t := by
    linarith only [h, mul_le_mul_of_nonneg_right hr (F a).t_nonneg]
  linarith only [mul_le_mul_of_nonneg_left h' (hw a)]

/-- Score bound for a finite family of genuine Euclidean chambers. The
remaining pair inputs concern the Gaussian/cone law, not the spectrum of
the chamber or any of the mixed-moment estimates. -/
theorem score (p : SignedScore.Envelope) (ξ ψ e σ : κ × ι × ι → ℝ)
    (hw : ∀ a, 0 ≤ w a) (hr : 1/n ≤ p.r) (hx : signed F w ≤ p.x)
    (ht : ∑ a, w a * (F a).t ^ 2 ≤ 36*p.Z)
    (hξ : ∀ i, 0 ≤ ξ i) (hψ : ∀ i, 0 ≤ ψ i) (he : ∀ i, 0 ≤ e i)
    (hcross : ∀ i, pair F i ≤ σ i * ξ i)
    (hσ : ∀ i, σ i ^ 2 ≤ ψ i * (2 + 2.67*p.ν*σ i))
    (hloss : ∑ i, pairWeight w i * ψ i ≤ 2*p.Z)
    (hscore : ∑ i, pairWeight w i * ξ i ^ 2 ≤ p.M)
    (hsplit : ∀ i, ξ i ^ 2 ≤ p.base + e i)
    (hE : ∑ i, pairWeight w i * e i ≤ p.E (nuclear F w)) :
    nuclear F w ^ 2 ≤ p.rhs (nuclear F w) := by
  have hb (i) : 0 ≤ pair F i := (F i.1).B_nonneg _ _
  have hb₆ (i) : pair F i ≤ 6 := (F i.1).B_upper _ _
  have hpair (i) := SignedScore.pair_inequality (hψ i) (hb i) (hcross i) (hσ i)
  exact p.of_pairs (pairWeight w) (pair F) ξ ψ e
    (fun i => div_nonneg (hw i.1) (sq_nonneg _)) hb hb₆ hξ hψ he (pair_mean F w)
    hpair hloss hscore hsplit (mean_pair_bound F w p hw hr hx ht) hE

omit [Nonempty ι] in
lemma mean_trace_square (p : SignedScore.Band) (z : κ → ℝ) {a b : ℝ}
    (ha : 0 ≤ a) (hw : ∀ i, 0 ≤ w i) (h₁ : ∑ i, w i = 1)
    (hμ : ∑ i, w i * z i ≤ p.μ)
    (hc : ∀ i, (F i).t^2 ≤ 36*p.Z a b (z i)) :
    ∑ i, w i * (F i).t^2 ≤ 36*p.Z a b p.μ := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (p.avg_Z w z ha h₁ hμ) (by norm_num))
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [mul_left_comm (36:ℝ)]
  exact mul_le_mul_of_nonneg_left (hc i) (hw i)

variable {τ : Type*} [Fintype τ]
  (o : OrthonormalBasis ι ℝ E) (s : κ → Finset ι) (Z : κ → Matrix ι τ ℝ)

def frameAverage : ℝ := ∑ i, w i * (F i).frame o (s i) (Z i)

def missedAverage : ℝ := ∑ i, w i * ((n - (s i).card)/n)

lemma mean_frame_penalty {k₀ : ℝ} (hw : ∀ i, 0 ≤ w i) (hk : 1 < k₀)
    (hk' : ∀ i, k₀*(F i).d ≤ n*(F i).k) :
    frameAverage F w o s Z ≤ missedAverage w s + nuclear F w/2 +
      (1/2 + 1/(k₀-1))*signed F w := by
  rw [frameAverage, missedAverage, nuclear, signed, div_eq_mul_inv, Finset.sum_mul,
    Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ => by
    linarith only [mul_le_mul_of_nonneg_left ((F i).frame_penalty hk (hk' i) o (s i) (Z i)) (hw i)]

/-- Direct signed score exclusion using the actual tested frames, chamber
spectra, and weighted pair moments. The analytic frame lower bound, missed
fraction, trace and Gaussian estimates, and numerical gate remain explicit. -/
theorem frame_contradiction (p : SignedScore.Envelope)
    (ξ ψ e σ : κ × ι × ι → ℝ) {k₀ B P δ δ₀ m₀ : ℝ}
    (hw : ∀ i, 0 ≤ w i) (hk : 1 < k₀) (hk' : ∀ i, k₀*(F i).d ≤ n*(F i).k)
    (hr : 1/n ≤ p.r) (hx : signed F w ≤ p.x)
    (ht : ∑ i, w i * (F i).t^2 ≤ 36*p.Z)
    (hP : 1/2 + B ≤ P) (hδ : δ ≤ δ₀)
    (hframe : B*(1+δ) - P*δ ≤ frameAverage F w o s Z)
    (hmiss : missedAverage w s ≤ m₀ - δ/2)
    (hξ : ∀ i, 0 ≤ ξ i) (hψ : ∀ i, 0 ≤ ψ i) (he : ∀ i, 0 ≤ e i)
    (hcross : ∀ i, pair F i ≤ σ i * ξ i)
    (hσ : ∀ i, σ i ^ 2 ≤ ψ i * (2 + 2.67*p.ν*σ i))
    (hloss : ∑ i, pairWeight w i * ψ i ≤ 2*p.Z)
    (hscore : ∑ i, pairWeight w i * ξ i ^ 2 ≤ p.M)
    (hsplit : ∀ i, ξ i ^ 2 ≤ p.base + e i)
    (hE : ∑ i, pairWeight w i * e i ≤ p.E (nuclear F w))
    (hpos : 0 < SignedScore.threshold B P δ₀ m₀ k₀ p.x)
    (hgate : p.rhs (SignedScore.threshold B P δ₀ m₀ k₀ p.x) <
      (SignedScore.threshold B P δ₀ m₀ k₀ p.x)^2) : False := by
  have hpen := (mean_frame_penalty F w o s Z hw hk hk').trans
    (add_le_add (add_le_add hmiss (le_refl _)) (le_refl _))
  have hT := SignedScore.frame_lower hk hP hδ hx hframe hpen
  exact p.excluded hpos hT hgate
    (score F w p ξ ψ e σ hw hr hx ht hξ hψ he hcross hσ hloss hscore hsplit hE)

end Family

end SphericalCovering.FrameBudget
