module

public import LayerSigns

@[expose] public section
noncomputable section
namespace Layer
open Finset JumpCharge TransportPin StablePack
open scoped BigOperators

variable {I : Type*} [DecidableEq I] [Fintype I] {d j : ℕ}

def shiftedPower (z : ℝ) (d : ℕ) (x : Cube I) := (z - signs x)^d

theorem signs_poly (I : Type*) [Fintype I] : Poly univ 1 (signs (I := I)) := by
  unfold signs
  apply polySum
  intro i _
  simpa using Poly.term (s := univ) (d := 1) {i} (subset_univ _) (by simp) (1:ℝ)

theorem power_poly (I : Type*) [DecidableEq I] [Fintype I] (z : ℝ) (d : ℕ) :
    Poly univ d (shiftedPower (I := I) z d) := by
  induction d with
  | zero => unfold shiftedPower; simp; exact .const _ _ _
  | succ d ih =>
    have h : Poly univ 1 (fun x : Cube I => z-signs x) := by
      apply polyOfCoeff
      intro S hs
      have he : (fun x : Cube I => z-signs x) = fun x => z + (-1:ℝ) • signs x := by
        funext; simp [sub_eq_add_neg]
      rw [he]
      exact (RationalWalsh.Degree.add (.const 1 z) ((asDegree (signs_poly I)).scale (-1))).vanish hs
    unfold shiftedPower
    simp only [pow_succ]
    exact scalarWeight h ih |>.mono (by omega)

private def radial (n : ℕ) (z : ℝ) : ℕ → ℕ → ℝ
  | 0,s => if s = 0 then 1 else 0
  | d+1,s => z * radial n z d s - (s * radial n z d (s-1) + ((n-s:ℕ):ℝ)*radial n z d (s+1))

private theorem radial_coeff (z : ℝ) (d : ℕ) (S : Finset I) :
    coeff (shiftedPower z d) S = radial (Fintype.card I) z d S.card := by
  induction d generalizing S with
  | zero =>
    have he : shiftedPower (I := I) z 0 = fun x => walsh ∅ x • (1:ℝ) := by funext; simp [shiftedPower,walsh]
    rw [he,coeff_term]; simp [radial]
  | succ d ih =>
    have he : shiftedPower (I := I) z (d+1) = fun x => z • shiftedPower z d x +
        (-1:ℝ) • (signs x * shiftedPower z d x) := by
      funext; simp only [shiftedPower,pow_succ,smul_eq_mul]; ring
    have hs (f : Cube I → ℝ) (u : ℝ) : coeff (fun x => u • f x) S = u * coeff f S := RationalWalsh.coeff_smul f u S
    rw [he,coeff_add,hs,hs,radial_multiply ih,ih,radial]; ring

private def positiveRadial (n : ℕ) (z : ℝ) : ℕ → ℕ → ℝ
  | 0,s => if s = 0 then 1 else 0
  | d+1,s => z * positiveRadial n z d s + (s * positiveRadial n z d (s-1) +
      ((n-s:ℕ):ℝ)*positiveRadial n z d (s+1))

private theorem radial_sign (n : ℕ) (z : ℝ) (d s : ℕ) :
    |radial n z d s| = |positiveRadial n |z| d s| := by
  by_cases hz : z < 0
  · have he (m t : ℕ) : radial n z m t = (-1:ℝ)^m * positiveRadial n |z| m t := by
      induction m generalizing t with
      | zero => simp [radial,positiveRadial]
      | succ m ih =>
        rw [radial,positiveRadial,ih,ih,ih,pow_succ,abs_of_neg hz]; ring
    rw [he,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul]
  have he (m t : ℕ) : radial n z m t = (-1:ℝ)^t * positiveRadial n z m t := by
    induction m generalizing t with
    | zero => by_cases h : t = 0 <;> simp [radial,positiveRadial,h]
    | succ m ih =>
      rw [radial,positiveRadial,ih,ih,ih,pow_succ (-1:ℝ) t]
      cases t with
      | zero => simp
      | succ t => rw [Nat.add_sub_cancel,pow_succ (-1:ℝ) t]; ring
  rw [abs_of_nonneg (le_of_not_gt hz),he,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul]

private theorem radial_lower (n : ℕ) {z : ℝ} (hz : 0 ≤ z) (d s : ℕ) :
    0 ≤ positiveRadial n z d s ∧ (s ≤ d → z^(d-s) ≤ positiveRadial n z d s) := by
  induction d generalizing s with
  | zero => by_cases h : s = 0 <;> simp [positiveRadial,h]
  | succ d ih =>
    rw [positiveRadial]
    have h₁ := (ih s).1
    have h₂ := (ih (s-1)).1
    have h₃ := (ih (s+1)).1
    constructor
    · positivity
    intro hs
    by_cases he : s = d+1
    · subst s
      rw [Nat.sub_self,pow_zero,Nat.add_sub_cancel]
      have h := (ih d).2 le_rfl
      rw [Nat.sub_self,pow_zero] at h
      have hp : (1:ℝ) ≤ (d+1:ℕ) := by exact_mod_cast Nat.succ_pos d
      exact le_add_of_nonneg_of_le (by positivity)
        (le_add_of_le_of_nonneg (one_le_mul_of_one_le_of_one_le hp h) (by positivity))
    rw [show d+1-s=d-s+1 by omega,pow_succ']
    exact le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_left ((ih s).2 (by omega)) hz) (by positivity)

private theorem power_level (I : Type*) [Fintype I] [DecidableEq I] (z : ℝ) (d r : ℕ) :
    L (shiftedPower (I := I) z d) r ^ 2 =
      (Fintype.card I).choose r * radial (Fintype.card I) z d r ^ 2 := by
  have h : level I r = (univ : Finset I).powersetCard r := by ext; simp [level]
  rw [L_sq,h]
  have he (S) (hs : S ∈ (univ:Finset I).powersetCard r) : w (shiftedPower z d) S =
      radial (Fintype.card I) z d r ^ 2 := by
    rw [w,radial_coeff,Real.norm_eq_abs,sq_abs,(mem_powersetCard.mp hs).2]
  rw [sum_congr rfl he,sum_const,nsmul_eq_mul,card_powersetCard,card_univ]

theorem power_lower (I : Type*) [Fintype I] [DecidableEq I] (z : ℝ) (hj : j ≤ d) :
    (Fintype.card I).choose j * (z^2)^(d-j) ≤ tail (shiftedPower (I := I) z d) j d ^ 2 := by
  rw [tail,Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _)]
  refine le_trans ?_ (single_le_sum (f := fun l => L (shiftedPower (I := I) z d) l ^ 2)
    (fun _ _ => sq_nonneg _) (mem_Icc.mpr ⟨le_rfl,hj⟩))
  rw [power_level,← pow_mul,Nat.mul_comm,pow_mul]
  refine mul_le_mul_of_nonneg_left (sq_le_sq.mpr ?_) (Nat.cast_nonneg _)
  rw [abs_pow,radial_sign]
  exact ((radial_lower _ (abs_nonneg _) d j).2 hj).trans (le_abs_self _)

theorem power_load (z : ℝ) (d j : ℕ) (i : I) :
    Fintype.card I * site (shiftedPower z d) j i ≤ d * tail (shiftedPower (I := I) z d) j d ^ 2 := by
  have hs : site (shiftedPower z d) j i =
      ∑ l ∈ Icc j d, ∑ S ∈ level I l with i ∈ S, w (shiftedPower z d) S := by
    simp only [site,level,sum_filter]
    rw [sum_comm]
    apply sum_congr rfl
    intro S _
    rw [sum_ite_eq]
    by_cases h : S.card ≤ d
    · simp [h,ite_and,and_comm]
    simp [w,coeff_degree (power_poly I z d) S (lt_of_not_ge h)]
  rw [hs,tail,Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _),mul_sum,mul_sum]
  apply sum_le_sum
  intro l hl
  have he : level I l = (univ:Finset I).powersetCard l := by ext; simp [level]
  have hc := hits_ratio univ l i (mem_univ _)
  rw [card_univ] at hc
  rw [power_level,he]
  have hw (S) (hS : S ∈ (univ.powersetCard l).filter fun T => i ∈ T) : w (shiftedPower z d) S =
      radial (Fintype.card I) z d l ^ 2 := by
    rw [w,radial_coeff,Real.norm_eq_abs,sq_abs,(mem_powersetCard.mp (mem_filter.mp hS).1).2]
  rw [sum_congr rfl hw,sum_const,nsmul_eq_mul,← mul_assoc,← Nat.cast_mul,hc,Nat.cast_mul,mul_assoc]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (mem_Icc.mp hl).2) (by positivity)

theorem power_influence (I : Type*) [Fintype I] [DecidableEq I] [Nonempty I]
    (z : ℝ) (d j : ℕ) : Fintype.card I * b (shiftedPower (I := I) z d) j ^ 2 ≤
      d * tail (shiftedPower (I := I) z d) j d ^ 2 := by
  obtain ⟨i,_,he⟩ := exists_mem_eq_sup' univ_nonempty (site (shiftedPower (I := I) z d) j)
  rw [b,he,Real.sq_sqrt (show 0 ≤ site (shiftedPower z d) j i from sum_nonneg fun _ _ => w_nn _ _)]
  exact power_load z d j i

end Layer
#print axioms Layer.power_influence
#print axioms Layer.power_lower
