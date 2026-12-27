module

public import RationalWalsh
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section
noncomputable section
namespace Layer
open Finset JumpCharge
open scoped BigOperators RealInnerProductSpace

variable {I E G : Type*} [DecidableEq I] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup G] [InnerProductSpace ℝ G] {s : Finset I} {d q : ℕ}
  {V : Cube I → E} {Q : Cube I → G}

private def branch (i : I) (u v : Cube I → E) (x : Cube I) :=
  if x i then u x - v x else u x + v x

private theorem splitBit {i : I} (h : Poly (insert i s) (d+1) V) :
    ∃ u v, Poly s (d+1) u ∧ Poly s d v ∧ V = branch i u v := by
  induction h with
  | term T ht hd a =>
    have he := subset_insert_iff.mp ht
    by_cases hi : i ∈ T
    · refine ⟨_, _, .const _ _ 0, .term _ he (Nat.le_of_succ_le_succ
        ((card_erase_add_one hi).trans_le hd)) a, ?_⟩
      funext x
      unfold branch walsh
      rw [← mul_prod_erase _ _ hi]
      cases x i <;> simp
    rw [erase_eq_of_notMem hi] at he
    exact ⟨_, _, .term T he hd a, .const _ _ 0, by funext; simp [branch]⟩
  | add _ _ ih ig =>
    obtain ⟨u,v,hu,hv,rfl⟩ := ih
    obtain ⟨a,b,ha,hb,rfl⟩ := ig
    refine ⟨_, _, hu.add ha, hv.add hb, ?_⟩
    funext x
    cases hx : x i <;> simp [branch,hx] <;> abel

omit [DecidableEq I] in
private theorem constant_of (h : Poly s d V) (hz : s = ∅ ∨ d = 0) : ∃ a, V = fun _ => a := by
  induction h with
  | term T ht hd a =>
    have he : T = ∅ := by
      rcases hz with e|e
      · simpa [e] using ht
      exact card_eq_zero.mp (by omega)
    exact ⟨a, by simp [he,walsh]⟩
  | add _ _ ih ig =>
    obtain ⟨a,rfl⟩ := ih
    obtain ⟨b,rfl⟩ := ig
    exact ⟨a+b,rfl⟩

theorem outside (h : Poly s d V) {U : Finset I} (hs : Disjoint s U) (x z : Cube I) :
    V (overwrite x U z) = V x := by
  induction h with
  | term T ht _ a =>
    apply congrArg (· • a)
    exact prod_congr rfl fun i hi => by simp [overwrite, disjoint_left.mp hs (ht hi)]
  | add _ _ ih ig => simp only [ih,ig]

private theorem flip {i : I} (hi : i ∉ s) (h : Poly s d V) (x : Cube I) : V (toggle i x) = V x := by
  have he : toggle i x = overwrite x {i} (toggle i x) := by
    funext j
    by_cases hj : j = i <;> simp [overwrite,toggle,hj]
  rw [he, outside h (by simpa using hi)]

omit [DecidableEq I] in
private theorem pair_bound (a b : E) (c e : G) {t r : ℝ} (ht : 0 < t) (hr : 0 < r)
    (he : t*r = 4) :
    ‖a+b‖^2 * ‖c+e‖^2 + ‖a-b‖^2 * ‖c-e‖^2 ≤
      2 * (‖a‖^2*‖c‖^2 + (1+t)*(‖b‖^2*‖c‖^2) + (1+r)*(‖a‖^2*‖e‖^2) +
        (1+t)*(1+r)*(‖b‖^2*‖e‖^2)) := by
  have hcs := mul_le_mul (abs_real_inner_le_norm a b) (abs_real_inner_le_norm c e)
    (abs_nonneg _) (by positivity)
  rw [← abs_mul] at hcs
  have h := (le_abs_self _).trans hcs
  have hc : 4 * ⟪a,b⟫ * ⟪c,e⟫ ≤ t*(‖b‖^2*‖c‖^2) + r*(‖a‖^2*‖e‖^2) := by
    apply le_of_mul_le_mul_left _ ht
    linarith only [mul_le_mul_of_nonneg_left h ht.le, sq_nonneg (t*‖b‖*‖c‖-2*‖a‖*‖e‖),
      congrArg (· * (‖a‖^2*‖e‖^2)) he]
  rw [norm_add_sq_real,norm_add_sq_real,norm_sub_sq_real,norm_sub_sq_real]
  linarith only [hc, show 0 ≤ (t+r+t*r)*(‖b‖^2*‖e‖^2) by positivity]

variable [Fintype I]

def rmsSq (V : Cube I → E) := 𝔼 x, ‖V x‖^2

omit [InnerProductSpace ℝ E] in
theorem rmsSq_nonneg (V : Cube I → E) : 0 ≤ rmsSq V := expect_nonneg fun _ _ => sq_nonneg _

private theorem branch_rms {i : I} (hi : i ∉ s) {u v : Cube I → E}
    (hu : Poly s (d+1) u) (hv : Poly s d v) :
    rmsSq (branch i u v) = rmsSq u + rmsSq v := by
  have he := expect_toggle i (fun x => ‖branch i u v x‖^2)
  have hp (x : Cube I) : ‖branch i u v x‖^2 + ‖branch i u v (toggle i x)‖^2 =
      2*(‖u x‖^2 + ‖v x‖^2) := by
    simp only [branch, flip hi hu, flip hi hv, show toggle i x i = !x i by simp [toggle]]
    cases x i <;> simp [parallelogram_law_with_norm ℝ,add_comm]
  have h := expect_congr (s := univ) rfl (fun x _ => hp x)
  simp only [expect_add_distrib, ← mul_expect, he] at h
  unfold rmsSq
  linarith

/-- A mixed two-point inequality tensorized over the cube. No restriction on
    either output dimension. The symmetric choice gives sharp fourth moments. -/
theorem mixed (hv : Poly s d V) (hq : Poly s q Q) {t r : ℝ} (ht : 0 < t) (hr : 0 < r)
    (he : t*r = 4) :
    (𝔼 x, ‖V x‖^2 * ‖Q x‖^2) ≤ (1+t)^d * (1+r)^q * rmsSq V * rmsSq Q := by
  have hone (n m : ℕ) : 1 ≤ (1+t)^n * (1+r)^m :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by linarith)) (one_le_pow₀ (by linarith))
  induction s using Finset.induction_on generalizing d q V Q with
  | empty =>
    obtain ⟨a,rfl⟩ := constant_of hv (.inl rfl)
    simp only [rmsSq,← mul_expect,expect_const univ_nonempty]
    exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_left (sq_nonneg _) (hone d q)) (rmsSq_nonneg Q)
  | insert i s hi ih =>
    cases d with
    | zero =>
      obtain ⟨a,rfl⟩ := constant_of hv (.inr rfl)
      simp only [rmsSq,← mul_expect,expect_const univ_nonempty]
      exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_left (sq_nonneg _) (hone 0 q)) (rmsSq_nonneg Q)
    | succ d =>
      cases q with
      | zero =>
        obtain ⟨a,rfl⟩ := constant_of hq (.inr rfl)
        simp only [rmsSq,← expect_mul,expect_const univ_nonempty]
        exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_left (rmsSq_nonneg V) (hone (d+1) 0)) (sq_nonneg _)
      | succ q =>
        obtain ⟨a,b,ha,hb,rfl⟩ := splitBit hv
        obtain ⟨c,e,hc,hf,rfl⟩ := splitBit hq
        let f (x : Cube I) := ‖branch i a b x‖^2 * ‖branch i c e x‖^2
        have hp (x) : f x + f (toggle i x) ≤
            2*(‖a x‖^2*‖c x‖^2 + (1+t)*(‖b x‖^2*‖c x‖^2) + (1+r)*(‖a x‖^2*‖e x‖^2) +
              (1+t)*(1+r)*(‖b x‖^2*‖e x‖^2)) := by
          simp only [f,branch,flip hi ha,flip hi hb,flip hi hc,flip hi hf,
            show toggle i x i = !x i by simp [toggle]]
          cases x i <;> simpa only [Bool.not_false,Bool.not_true, Bool.false_eq_true, ↓reduceIte,
            add_comm] using pair_bound (a x) (b x) (c x) (e x) ht hr he
        have hh := expect_le_expect (s := univ) fun x _ => hp x
        rw [expect_add_distrib, expect_toggle] at hh
        simp only [← mul_expect, expect_add_distrib,f] at hh
        rw [branch_rms hi ha hb,branch_rms hi hc hf]
        have h₁ := ih ha hc
        have h₂ := mul_le_mul_of_nonneg_left (ih hb hc) (by positivity : 0 ≤ 1+t)
        have h₃ := mul_le_mul_of_nonneg_left (ih ha hf) (by positivity : 0 ≤ 1+r)
        have h₄ := mul_le_mul_of_nonneg_left (ih hb hf) (by positivity : 0 ≤ (1+t)*(1+r))
        simp only [pow_succ (1+t) d, pow_succ (1+r) q] at h₁ h₂ h₃ ⊢
        linarith only [hh,h₁,h₂,h₃,h₄]

theorem fourth (hv : Poly s d V) : (𝔼 x, ‖V x‖^4) ≤ 9^d * rmsSq V ^ 2 := by
  have h := mixed hv hv (by norm_num : (0:ℝ) < 2) (by norm_num : (0:ℝ) < 2) (by norm_num)
  rw [← mul_pow, show ((1:ℝ)+2)*(1+2) = 9 by norm_num] at h
  rw [mul_assoc, ← sq] at h
  simpa only [← pow_add, show 2+2=4 by rfl] using h

theorem product (hv : Poly s d V) (hq : Poly s q Q) (hd : 0 < d) :
    (𝔼 x, ‖V x‖^2 * ‖Q x‖^2) ≤ 9 * (3*(d:ℝ))^q * rmsSq V * rmsSq Q := by
  have hd' : (1:ℝ) ≤ d := by exact_mod_cast hd
  have hp : (0:ℝ) < d := by positivity
  have he : (1+2/(d:ℝ))^d ≤ 9 := by
    refine (pow_le_pow_left₀ (by positivity) (show 1+2/(d:ℝ) ≤ Real.exp (2/d) by
      linarith [Real.add_one_le_exp (2/(d:ℝ))]) d).trans ?_
    rw [← Real.exp_nat_mul, mul_div_cancel₀ _ hp.ne', show (2:ℝ) = 1+1 by norm_num, Real.exp_add]
    nlinarith [Real.exp_one_lt_d9,Real.exp_pos 1]
  refine (mixed hv hq (by positivity : 0 < 2/(d:ℝ)) (by positivity : 0 < 2*(d:ℝ))
    (by field_simp; ring)).trans ?_
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul he
    (pow_le_pow_left₀ (by positivity) (by linarith) _) (by positivity) (by norm_num))
      (rmsSq_nonneg V)) (rmsSq_nonneg Q)

end Layer
#print axioms Layer.product
#print axioms Layer.fourth
