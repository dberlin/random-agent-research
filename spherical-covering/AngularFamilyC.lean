module

public import AngularFamilyJet
public import AngularFamilyProof

@[expose] public section
namespace SphericalCovering.AngularLoss.AngularRoot.Cell.Family46
open AngularBands Exterior Exterior.Diagonal IntegerMatrix Set Real
open Expansion (speed)
open Finset (range sum_range_succ' sum_congr sum_mul mul_sum)

/-! The normalized table represents `√K C(S)` at `r = speed 46 K * S`.
Centering a derivative table before its radial transform certifies both
signs of its range with one scan, including a positive lower bound. -/

private def center (v : ℤ) (p : List (List ℤ)) :=
  let row := p.headD []
  ((row.headD 0 - v) :: row.tail) :: p.tail

private def slopeTable := FamilyJet.first 30 22 c
private def bendTable := FamilyJet.second 30 22 c

set_option maxRecDepth 6000 in
set_option maxHeartbeats 2000000 in
private theorem slope_check : FamilyBox.scan 29 22 den 13044 1000
    (center (den*13065/1000) slopeTable) = true := by decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 2000000 in
private theorem bend_check : FamilyBox.scan 28 22 den 52076 1000
    (center (den*52077/1000) bendTable) = true := by decide +kernel

variable {r z K S : ℝ}

private lemma eval_center (d : ℕ) (p : List (List ℤ)) (v : ℤ) (r z : ℝ) :
    Transform.eval d 22 (coeff₂ den (center v p)) r z =
      Transform.eval d 22 (coeff₂ den p) r z - (v:ℝ)/den := by
  unfold Transform.eval
  rw [sum_range_succ' (n := d),sum_range_succ' (n := d),add_sub_assoc]
  congr 1
  · refine sum_congr rfl fun i _ => ?_
    simp only [coeff₂,center,List.getElem?_cons_succ,List.getElem?_tail]
  rw [sum_range_succ' (n := 22),sum_range_succ' (n := 22),add_sub_assoc]
  congr 1
  · refine sum_congr rfl fun j _ => ?_
    simp [coeff₂,center,List.headD_eq_head?_getD,List.head?_eq_getElem?]
  simp [coeff₂,center,List.headD_eq_head?_getD,List.head?_eq_getElem?,sub_div]

/-- Normalized C as a function of the radius, with the signed parameter fixed. -/
noncomputable def normalizedC (z r : ℝ) := Transform.eval 30 22 (coeff₂ den c) r z

private lemma slope_eq (z r : ℝ) : deriv (normalizedC z) r =
    Transform.eval 29 22 (coeff₂ den slopeTable) r z :=
  (FamilyJet.hasDerivAt_first 30 22 den c r z).deriv

private lemma bend_eq (z r : ℝ) : deriv (deriv (normalizedC z)) r =
    Transform.eval 28 22 (coeff₂ den bendTable) r z :=
  (FamilyJet.hasDerivAt_second 30 22 den c r z).deriv

/-- Signed radial bounds, uniform on the entire rectangle, not just at
admissible physical arguments. -/
theorem normalizedC_jet (hr : r ∈ Icc (0:ℝ) 2.33) (hz : z ∈ Icc (-1:ℝ) 1) :
    deriv (normalizedC z) r ∈ Icc (0.0209:ℝ) 26.109 ∧
    deriv (deriv (normalizedC z)) r ∈ Icc (0.0009:ℝ) 104.153 := by
  have hs := FamilyBox.sound slope_check hr hz
  have hb := FamilyBox.sound bend_check hr hz
  rw [eval_center,← slope_eq,abs_le] at hs
  rw [eval_center,← bend_eq,abs_le] at hb
  norm_num [den] at hs hb
  exact ⟨⟨by linarith only [hs.1],by linarith only [hs.2]⟩,
    ⟨by linarith only [hb.1],by linarith only [hb.2]⟩⟩

/-! The full rectangular upper bound loses the relation between `r` and K.
Monotonicity reduces the upper tests to a single affine majorant of the
moving endpoint. Substitute it by integer Horner steps in the power basis. -/

namespace Edge

def project (a b : ℤ) : ℕ → List (List ℤ) → List ℤ
  | 0, p => (p.headD []).take 23
  | k+1, p =>
    let v := project a b k p.tail
    axpy (10000^(k+1)) ((p.headD []).take 23) (axpy a v (0 :: v.map (b * ·)))

def mass : List ℤ → ℤ
  | [] => 0
  | x::xs => |x| + mass xs

/-- Compare the substituted polynomial with `v*z/1000`, allowing an
absolute error `u/1000`. -/
def check (d : ℕ) (p : List (List ℤ)) (a b u v : ℤ) :=
  let D := den*10000^d
  decide (mass (axpy 1000 (project a b d p) [0,-v*D]) ≤ u*D)

private noncomputable def atZ (z : ℝ) : List ℤ → ℝ
  | [] => 0
  | x::xs => x+z*atZ z xs

private lemma atZ_map (a : ℤ) (v : List ℤ) : atZ z (v.map (a * ·)) = a * atZ z v := by
  induction v with
  | nil => simp [atZ]
  | cons x xs ih => simp only [List.map_cons,atZ,Int.cast_mul,ih]; ring

private lemma atZ_axpy (a : ℤ) (v w : List ℤ) :
    atZ z (axpy a v w) = a * atZ z v + atZ z w := by
  induction v generalizing w with
  | nil => simp [axpy,atZ]
  | cons x xs ih =>
    cases w with
    | nil => rw [axpy,atZ_map,atZ,add_zero]
    | cons y ys => rw [axpy,atZ,atZ,atZ,ih,Int.cast_add,Int.cast_mul]; ring

private lemma atZ_bound (hz : z ∈ Icc (-1:ℝ) 1) (v : List ℤ) : |atZ z v| ≤ mass v := by
  induction v with
  | nil => simp [atZ,mass]
  | cons x xs ih =>
    rw [atZ,mass,Int.cast_add,Int.cast_abs]
    refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (abs_le.mpr hz)).trans ih

private lemma atZ_take (v : List ℤ) (k : ℕ) :
    atZ z (v.take k) = ∑ j ∈ range k, ((v[j]?.getD 0:ℤ):ℝ)*z^j := by
  induction k generalizing v with
  | zero => simp [atZ]
  | succ k ih =>
    cases v with
    | nil => simp [atZ]
    | cons x xs =>
      rw [sum_range_succ',List.take_succ_cons,atZ,ih,mul_sum]
      simp only [List.getElem?_cons_succ,List.getElem?_cons_zero,Option.getD_some,pow_zero,
        mul_one,pow_succ]
      rw [add_comm]
      congr 1
      exact sum_congr rfl fun _ _ => by ring

private lemma horner (d : ℕ) (p : List (List ℤ)) (r z : ℝ) :
    Transform.eval (d+1) 22 (coeff₂ den p) r z =
      atZ z ((p.headD []).take 23)/den + r * Transform.eval d 22 (coeff₂ den p.tail) r z := by
  unfold Transform.eval
  rw [sum_range_succ' (n := d+1),add_comm,atZ_take]
  congr 1
  · simp only [coeff₂,pow_zero,mul_one,List.headD_eq_head?_getD,List.head?_eq_getElem?,
      div_eq_mul_inv,sum_mul]
    exact sum_congr rfl fun _ _ => by ring
  rw [mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum]
  simp only [coeff₂,List.getElem?_tail,pow_succ]
  exact sum_congr rfl fun _ _ => by ring

private lemma atZ_project (a b : ℤ) (d : ℕ) (p : List (List ℤ)) :
    atZ z (project a b d p) = (den:ℝ)*10000^d *
      Transform.eval d 22 (coeff₂ den p) ((a+b*z)/10000) z := by
  have hd : 0 < (den:ℝ) := by norm_num [den]
  induction d generalizing p with
  | zero =>
    rw [project,atZ_take]
    simp only [Transform.eval,zero_add,Finset.sum_range_one,coeff₂,pow_zero,mul_one,
      List.headD_eq_head?_getD,List.head?_eq_getElem?,mul_sum]
    exact sum_congr rfl fun _ _ => by field_simp
  | succ d ih =>
    rw [project,atZ_axpy,atZ_axpy,atZ,atZ_map,ih,horner,Int.cast_pow,Int.cast_ofNat,
      Int.cast_zero,pow_succ]
    field_simp
    ring

theorem sound {p : List (List ℤ)} {a b u v : ℤ} {d : ℕ} (h : check d p a b u v = true)
    (hz : z ∈ Icc (-1:ℝ) 1) :
    |1000*Transform.eval d 22 (coeff₂ den p) ((a+b*z)/10000) z - v*z| ≤ u := by
  have he := (atZ_bound hz _).trans (Int.cast_le.mpr (of_decide_eq_true h))
  rw [atZ_axpy,atZ_project,atZ,atZ,atZ] at he
  push_cast at he
  have hd : 0 < (den:ℝ)*10000^d := by unfold den; positivity
  apply le_of_mul_le_mul_right _ hd
  rw [← abs_of_pos hd,← abs_mul,abs_of_pos hd]
  convert he using 2
  ring

end Edge

private theorem slope_edge : Edge.check 29 slopeTable 22079 1103 12543 0 = true := by
  decide +kernel

private theorem value_edge : Edge.check 30 c 22079 1103 2737 90 = true := by
  decide +kernel

private theorem value_zero : Edge.check 30 c 0 0 451 (-16) = true := by
  decide +kernel

noncomputable def edge (z : ℝ) := (22079+1103*z)/10000

theorem speed_edge (hk : K ∈ Icc (6:ℝ) 7) :
    speed 46 K ≤ edge (2*K-13) ∧ edge (2*K-13) ≤ 2.3182 := by
  have hk' : 0 < K := by linarith only [hk.1]
  have h := BernsteinCone.b_le_tangent (by norm_num : (0:ℝ) < 7) hk'
  have hp : 2.64575 ≤ √7 := Real.le_sqrt_of_sq_le (by norm_num)
  have he : 0 ≤ edge (2*K-13) := by unfold edge; linarith only [hk.1]
  refine ⟨?_,by unfold edge; linarith only [hk.2]⟩
  rw [Family.speed_eq (covers hk)]
  have e : (K-1)/((1-1/((46:ℕ):ℝ))*√K) = 46/45 * BernsteinCone.b K := by
    unfold BernsteinCone.b
    norm_num
    ring
  rw [e]
  apply le_trans (mul_le_mul_of_nonneg_left h (by norm_num))
  rw [BernsteinCone.tangent,← mul_div_assoc,div_le_iff₀ (by positivity)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hp he)
  unfold edge
  linarith only [hk.1,hk.2]

private lemma diff₁ (z r : ℝ) : DifferentiableAt ℝ (normalizedC z) r :=
  (FamilyJet.hasDerivAt_first 30 22 den c r z).differentiableAt

private lemma diff₂ (z r : ℝ) : DifferentiableAt ℝ (deriv (normalizedC z)) r :=
  (FamilyJet.hasDerivAt_second 30 22 den c r z).differentiableAt

private lemma rising (hz : z ∈ Icc (-1:ℝ) 1) :
    MonotoneOn (normalizedC z) (Icc 0 2.33) ∧ MonotoneOn (deriv (normalizedC z)) (Icc 0 2.33) := by
  constructor
  · refine monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      (fun x _ => (diff₁ z x).continuousAt.continuousWithinAt)
      (fun x _ => (diff₁ z x).differentiableWithinAt) ?_
    intro x hx
    exact le_trans (by norm_num) (normalizedC_jet (interior_subset hx) hz).1.1
  refine monotoneOn_of_deriv_nonneg (convex_Icc _ _)
    (fun x _ => (diff₂ z x).continuousAt.continuousWithinAt)
    (fun x _ => (diff₂ z x).differentiableWithinAt) ?_
  intro x hx
  exact le_trans (by norm_num) (normalizedC_jet (interior_subset hx) hz).2.1

private lemma physical (hk : K ∈ Icc (6:ℝ) 7) (hs : S ∈ Icc (0:ℝ) 1) :
    let z := 2*K-13
    let r := speed 46 K * S
    normalizedC z r ∈ Icc (-0.18*√K) (1.082*√K) ∧
      deriv (normalizedC z) r ∈ Icc (0:ℝ) 12.543 := by
  have hz := parameter hk
  obtain ⟨hl,hu⟩ := speed_edge hk
  have hv : 0 ≤ speed 46 K := (Family.axis_initial (covers hk) (right_mem_Icc.mpr zero_le_one)).1
  have hr := Family.axis_initial (covers hk) hs
  rw [← Family.speed_mul] at hr
  have ht := (mul_le_of_le_one_right hv hs.2).trans hl
  have he : edge (2*K-13) ∈ Icc (0:ℝ) 2.33 := ⟨hv.trans hl,by linarith only [hu]⟩
  have h₀ := (rising hz).1 (left_mem_Icc.mpr (by norm_num)) hr hr.1
  have h₁ := (rising hz).1 hr he ht
  have h₂ := (rising hz).2 hr he ht
  have h₃ := (abs_le.mp (Edge.sound value_zero hz)).1
  have h₄ := (abs_le.mp (Edge.sound value_edge hz)).2
  have h₅ := (abs_le.mp (Edge.sound slope_edge hz)).2
  norm_num at h₃ h₄ h₅
  have hR : 2.547+0.098*(2*K-13) ≤ √K := by
    apply Real.le_sqrt_of_sq_le
    nlinarith only [hk.1,hk.2,mul_nonneg (sub_nonneg.mpr hk.1) (sub_nonneg.mpr hk.2)]
  dsimp only
  refine ⟨⟨le_trans ?_ h₀,h₁.trans ?_⟩,le_trans (by norm_num) (normalizedC_jet hr hz).1.1,
    h₂.trans ?_⟩
  · unfold normalizedC; linarith only [h₃,hR,hk.1,hk.2]
  · unfold normalizedC edge; linarith only [h₄,hR,hk.1,hk.2]
  rw [slope_eq]
  unfold edge
  linarith only [h₅]

theorem C_bounds (hk : K ∈ Icc (6:ℝ) 7) (hs : S ∈ Icc (0:ℝ) 1) :
    value (family.data 46 K).degree (family.data 46 K).C S ∈ Icc (-0.18:ℝ) 1.082 := by
  have hp : 0 < √K := sqrt_pos.mpr (by linarith only [hk.1])
  have h := (physical hk hs).1
  rw [show normalizedC (2*K-13) (speed 46 K*S) =
    √K * value (family.data 46 K).degree (family.data 46 K).C S from (values hk S).2.1.symm] at h
  exact ⟨le_of_mul_le_mul_left (by linarith only [h.1]) hp,
    le_of_mul_le_mul_left (by linarith only [h.2]) hp⟩

private lemma physical_deriv (hk : K ∈ Icc (6:ℝ) 7) (s : ℝ) :
    let f := value (family.data 46 K).degree (family.data 46 K).C
    let v := speed 46 K
    let z := 2*K-13
    HasDerivAt f (deriv (normalizedC z) (v*s)*(v/√K)) s ∧
    HasDerivAt (deriv f) (deriv (deriv (normalizedC z)) (v*s)*v*(v/√K)) s := by
  intro f v z
  have hp : 0 < √K := sqrt_pos.mpr (by linarith only [hk.1])
  have he : f = fun t => normalizedC z (v*t)/√K := by
    funext t
    exact (eq_div_iff hp.ne').mpr (by rw [mul_comm]; exact (values hk t).2.1)
  have hv (t : ℝ) : HasDerivAt (fun x => v*x) v t := by
    simpa only [mul_one] using (hasDerivAt_id' t).const_mul v
  have hd (t : ℝ) : HasDerivAt f (deriv (normalizedC z) (v*t)*(v/√K)) t := by
    rw [he,← mul_div_assoc]
    exact ((diff₁ z (v*t)).hasDerivAt.comp t (hv t)).div_const _
  refine ⟨hd s,?_⟩
  rw [show deriv f = fun t => deriv (normalizedC z) (v*t)*(v/√K) from funext fun t => (hd t).deriv]
  exact ((diff₂ z (v*s)).hasDerivAt.comp s (hv s)).mul_const _

private lemma speed_ratio (hk : K ∈ Icc (6:ℝ) 7) : speed 46 K / √K ∈ Icc (0:ℝ) (92/105) := by
  have hp : 0 < K := by linarith only [hk.1]
  have hv : 0 ≤ speed 46 K := (Family.axis_initial (covers hk) (right_mem_Icc.mpr zero_le_one)).1
  refine ⟨by positivity,?_⟩
  rw [Family.speed_eq (covers hk)]
  norm_num
  field_simp
  rw [sq_sqrt hp.le]
  linarith only [hk.2]

/-- Signed first derivative in the physical argument S, for use in the
paired negative-ray comparison. -/
theorem C_slope (hk : K ∈ Icc (6:ℝ) 7) (hs : S ∈ Icc (0:ℝ) 1) :
    deriv (value (family.data 46 K).degree (family.data 46 K).C) S ∈ Icc (0:ℝ) 11 := by
  rw [(physical_deriv hk S).1.deriv]
  have h := (physical hk hs).2
  have hv := speed_ratio hk
  exact ⟨mul_nonneg h.1 hv.1,(mul_le_mul h.2 hv.2 hv.1 (by norm_num)).trans (by norm_num)⟩

/-- Two physical derivatives, including both factors of speed and the
single inverse square root from decoding C. -/
theorem C_jet (hk : K ∈ Icc (6:ℝ) 7) :
    Slope.Two (value (family.data 46 K).degree (family.data 46 K).C) 1.082 11 212 := by
  refine ⟨⟨?_,fun s _ => (physical_deriv hk s).1.differentiableAt,?_⟩,
    fun _ _ => Filter.Eventually.of_forall (fun s => (physical_deriv hk s).1.differentiableAt),
    fun s _ => (physical_deriv hk s).2.differentiableAt,?_⟩
  · intro s hs
    obtain ⟨hl,hu⟩ := C_bounds hk hs
    exact abs_le.mpr ⟨by linarith only [hl],hu⟩
  · intro s hs
    obtain ⟨hl,hu⟩ := C_slope hk hs
    rwa [abs_of_nonneg hl]
  intro s hs
  have hr := Family.axis_initial (covers hk) hs
  rw [← Family.speed_mul] at hr
  have hv : 0 ≤ speed 46 K := (Family.axis_initial (covers hk) (right_mem_Icc.mpr zero_le_one)).1
  obtain ⟨hl,hu⟩ := (normalizedC_jet hr (parameter hk)).2
  obtain ⟨hv₁,hv₂⟩ := speed_edge hk
  have h := speed_ratio hk
  rw [(physical_deriv hk s).2.deriv,abs_mul,abs_mul,abs_of_nonneg hv,abs_of_nonneg h.1,
    abs_of_nonneg (le_trans (by norm_num) hl)]
  exact (mul_le_mul (mul_le_mul hu (hv₁.trans hv₂) hv (by norm_num)) h.2 h.1
    (by norm_num)).trans (by norm_num)

end SphericalCovering.AngularLoss.AngularRoot.Cell.Family46
