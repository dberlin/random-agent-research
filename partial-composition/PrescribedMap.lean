module
public import JointProfile
public import Mathlib.Analysis.Calculus.Taylor
import all RoundingProfile
import all JointProfile

/-! Prescribed smooth maps on the closed interval. A polynomial partition
of unity localizes high-order Taylor expansions. Its order is chosen once,
depending on the exponent in the desired degree bound. -/

@[expose] public section
noncomputable section
namespace PartialComposition.PrescribedMap
open Weighted WeightedRounding RoundingProfile Round Smooth Disk Form Finset Real
open scoped Classical ContDiff

open JointProfile

variable {H : ℝ → ℝ} {Ω I J K : Type} {x : J → Ω → ℝ} {T : Ω → ℝ}

private abbrev interval := Set.Icc (-1:ℝ) 1
private abbrev X := fun (_ : Unit) (t : ℝ) => t

private theorem taylor_deg (H : ℝ → ℝ) (n : ℕ) (a : ℝ) :
    Deg X n (taylorWithinEval H n interval a) := by
  induction n with
  | zero => simpa only [funext (taylor_within_zero_eval H interval a)] using
      (Deg.const (x:=X) (H a))
  | succ n ih =>
    have d := ((Deg.var (x:=X) ()).sub (Deg.constant a)).pow (n+1)
    rw [mul_one] at d
    have l := ((d.smul (((n:ℝ)+1)*n.factorial)⁻¹).mul
      (Deg.const (iteratedDerivWithin (n+1) H interval a)))
    rw [Nat.add_zero] at l
    convert (ih.mono n.le_succ).add l using 1
    funext z; rw [taylorWithinEval_succ,smul_eq_mul]

/-- Taylor control with *any* center of the interval. Differentiate in the
center, not in the evaluation point, to retain the within-derivatives even
when the center is an endpoint. -/
private theorem taylor_bound (smooth : ContDiffOn ℝ ∞ H interval) (n : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ a ∈ interval, ∀ z ∈ interval,
      |H z - taylorWithinEval H n interval a z| ≤ C*|z-a|^(n+1) := by
  have ud : UniqueDiffOn ℝ interval := uniqueDiffOn_Icc (by norm_num)
  have cont := smooth.continuousOn_iteratedDerivWithin (m:=n+1) (by simp) ud
  obtain ⟨C,hC⟩ := isCompact_Icc.exists_bound_of_continuousOn cont
  refine ⟨(n.factorial:ℝ)⁻¹*(|C|+1),by positivity,fun a ha z hz => ?_⟩
  let D := fun y => ((n.factorial:ℝ)⁻¹ * (z-y)^n) • iteratedDerivWithin (n+1) H interval y
  have sub := Set.uIcc_subset_Icc ha hz
  have sm : ContDiffOn ℝ (n+1) H interval := smooth.of_le (by simp)
  have deriv (y) (hy : y ∈ Set.uIcc a z) :
      HasDerivWithinAt (fun t => taylorWithinEval H n interval t z) (D y) (Set.uIcc a z) y :=
    (hasDerivWithinAt_taylorWithinEval_at_Icc z (by norm_num : (-1:ℝ)<1) (sub hy)
      sm.of_succ (sm.differentiableOn_iteratedDerivWithin (by norm_cast; omega) ud)).mono sub
  have bound (y) (hy : y ∈ Set.uIcc a z) : ‖D y‖ ≤ (n.factorial:ℝ)⁻¹*|z-a|^n*(|C|+1) := by
    have d : |z-y| ≤ |z-a| := by
      rcases Set.mem_uIcc.mp hy with h | h
      · rw [abs_of_nonneg (sub_nonneg.mpr h.2),abs_of_nonneg (sub_nonneg.mpr (h.1.trans h.2))]
        linarith [h.1]
      · rw [abs_of_nonpos (sub_nonpos.mpr h.1),abs_of_nonpos (sub_nonpos.mpr (h.1.trans h.2))]
        linarith [h.2]
    rw [show D y = _ from rfl,norm_smul,Real.norm_eq_abs,abs_mul,abs_inv,Nat.abs_cast,abs_pow]
    exact mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) d _) (by positivity))
      ((hC y (sub hy)).trans (by linarith [le_abs_self C])) (norm_nonneg _) (by positivity)
  have q := (convex_uIcc a z).norm_image_sub_le_of_norm_hasDerivWithin_le deriv bound
    Set.left_mem_uIcc Set.right_mem_uIcc
  rw [taylorWithinEval_self,Real.norm_eq_abs,Real.norm_eq_abs] at q
  exact q.trans_eq (by rw [pow_succ]; ring)

private def rate (j : ℕ) := (2/3:ℝ)^j

private theorem steep_power {t : ℝ} (ht : 0 ≤ t) (h : t ≤ 1) (n p : ℕ) :
    t^(2^p) * |1-iter (n+p) t| ≤ (2*rate n)^(2^p) := by
  have step (r : ℕ) : 2*(1-iter (n+r) t) ≤ (2*(1-iter n t))^(2^r) := by
    induction r with
    | zero => simp
    | succ r ih =>
      have l := (bounded ht h (n+r)).2
      rw [← Nat.add_assoc,iter,factor,pow_succ (2:ℕ),pow_mul]
      apply le_trans _ (pow_le_pow_left₀ (by linarith : 0 ≤ 2*(1-iter (n+r) t)) ih 2)
      nlinarith [mul_nonneg (sq_nonneg (1-iter (n+r) t)) (show 0≤2-iter (n+r) t by linarith)]
  have q : t*(1-iter n t) ≤ rate n := (convergence ht h n).trans (by
    rw [mul_assoc]; apply mul_le_of_le_one_right (by positivity)
    exact (mul_le_of_le_one_left (ht.trans (bounded ht h _).1) (by linarith)).trans (bounded ht h _).2)
  have l := (bounded ht h (n+p)).2
  rw [abs_of_nonneg (by linarith : 0 ≤ 1-iter (n+p) t)]
  apply (mul_le_mul_of_nonneg_left (show 1-iter (n+p) t ≤ (2*(1-iter n t))^(2^p)
    by linarith [step p]) (pow_nonneg ht _)).trans
  rw [← mul_pow]
  exact pow_le_pow_left₀ (mul_nonneg ht (by linarith [(bounded ht h n).2])) (by linarith) _

private def knot (n i : ℕ) : ℝ := -1 + 2*i/(2:ℝ)^n

private theorem knot_mem {n i : ℕ} (hi : i ≤ 2^n) : knot n i ∈ interval := by
  have h : (i:ℝ) ≤ 2^n := by exact_mod_cast hi
  unfold knot
  exact ⟨le_add_of_nonneg_right (by positivity),by
    have : 2*(i:ℝ)/2^n ≤ 2 := (div_le_iff₀ (by positivity)).mpr (by linarith)
    linarith⟩

private def switch (n p i : ℕ) (z : ℝ) :=
  if i = 0 then (1:ℝ) else if i = 2^n then 0 else (1 + iter (n+p) ((z-knot n i)/2))/2

private theorem switch_bound (n p i : ℕ) (hi : i ≤ 2^n) (z : ℝ) (hz : z ∈ interval) :
    let a := knot n i
    let g := switch n p i z
    let S := 2^p
    0 ≤ g ∧ g ≤ 1 ∧
      (z ≤ a → |z-a|^S*g ≤ (4*rate n)^S) ∧
      (a ≤ z → |z-a|^S*(1-g) ≤ (4*rate n)^S) := by
  intro a g S
  have ha : a ∈ interval := knot_mem hi
  have pos : 0 ≤ (4*rate n)^S := by unfold rate; positivity
  have sp : 0 < S := by unfold S; positivity
  change -1 ≤ z ∧ z ≤ 1 at hz
  change -1 ≤ a ∧ a ≤ 1 at ha
  by_cases l : i = 0
  · have e : a = -1 := by simp [a,l,knot]
    have q : g = 1 := by simp [g,switch,l]
    rw [q]; refine ⟨zero_le_one,le_rfl,fun h => ?_,fun _ => ?_⟩
    · simpa [show z = a by linarith,sp.ne'] using pos
    · simpa using pos
  by_cases r : i = 2^n
  · have e : a = 1 := by unfold a knot; rw [r,Nat.cast_pow,Nat.cast_ofNat]; field_simp; ring
    have q : g = 0 := by simp [g,switch,r]
    rw [q]; refine ⟨le_rfl,zero_le_one,fun _ => ?_,fun h => ?_⟩
    · simpa using pos
    · simpa [show z = a by linarith,sp.ne'] using pos
  have q : g = (1 + iter (n+p) ((z-a)/2))/2 := by simp [g,switch,l,r,a]
  have v := abs_le.mp (preserves (by rw [abs_le]; constructor <;> linarith : |(z-a)/2| ≤ 1) (n+p))
  have close (t : ℝ) (h : 0 ≤ t) (b : t ≤ 2) :
      t^S*(1-iter (n+p) (t/2)) ≤ (4*rate n)^S := by
    have w := steep_power (t:=t/2) (by positivity) (by linarith) n p
    have step := (mul_le_mul_of_nonneg_left (le_abs_self _) (pow_nonneg (by positivity : 0 ≤ t/2) S)).trans w
    have k := mul_le_mul_of_nonneg_left step (show 0 ≤ (2:ℝ)^S by positivity)
    rw [← mul_assoc,← mul_pow,show 2*(t/2)=t by ring,← mul_pow,show 2*(2*rate n)=4*rate n by ring] at k
    exact k
  refine ⟨by linarith,by linarith,fun h => ?_,fun h => ?_⟩
  · rw [abs_of_nonpos (by linarith),neg_sub]
    have t := close (a-z) (by linarith) (by linarith)
    rw [show (a-z)/2 = -((z-a)/2) by ring,odd] at t
    exact (mul_le_mul_of_nonneg_left (by linarith) (pow_nonneg (by linarith : 0 ≤ a-z) S)).trans t
  · rw [abs_of_nonneg (by linarith)]
    exact (mul_le_mul_of_nonneg_left (by linarith) (pow_nonneg (by linarith : 0 ≤ z-a) S)).trans
      (close (z-a) (by linarith) (by linarith))

private def window (n p i : ℕ) (z : ℝ) := switch n p i z - switch n p (i+1) z

private theorem window_bound (n p i : ℕ) (hi : i < 2^n) (z : ℝ) (hz : z ∈ interval) :
    |z-knot n i|^(2^p)*|window n p i z| ≤ (8*rate n)^(2^p) := by
  let a := knot n i
  let b := knot n (i+1)
  let S := 2^p
  have gap : a ≤ b ∧ b-a ≤ 2*rate n := by
    have h : b-a = 2*(1/2:ℝ)^n := by
      unfold a b knot; push_cast; rw [div_pow,one_pow]; ring
    exact ⟨sub_nonneg.mp (by rw [h]; positivity),by
      rw [h]; exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) (by norm_num) n)
        (by norm_num)⟩
  obtain ⟨l,r,t,u⟩ := switch_bound n p i hi.le z hz
  obtain ⟨l',r',t',u'⟩ := switch_bound n p (i+1) hi z hz
  have rp : 0 < rate n := by unfold rate; positivity
  have e : (4*rate n)^S ≤ (8*rate n)^S := pow_le_pow_left₀ (by positivity) (by linarith) _
  let d := |z-a|^S
  have dp : 0 ≤ d := by unfold d; positivity
  change d * |switch n p i z - switch n p (i+1) z| ≤ (8*rate n)^S
  by_cases near : |z-a| ≤ 8*rate n
  · exact (mul_le_of_le_one_right dp (by rw [abs_le]; constructor <;> linarith)).trans
      (pow_le_pow_left₀ (abs_nonneg _) near _)
  rw [← abs_of_nonneg dp,← abs_mul,mul_sub,abs_le]
  rcases le_total z a with h | h
  · have q : d*switch n p (i+1) z ≤ (8*rate n)^S := by
      apply le_trans _ ((t' (h.trans gap.1)).trans e)
      apply mul_le_mul_of_nonneg_right _ l'
      apply pow_le_pow_left₀ (abs_nonneg _)
      change |z-a| ≤ |z-b|
      rw [abs_of_nonpos (by linarith),abs_of_nonpos (by linarith)]; linarith [gap.1]
    have v : d*switch n p i z ≤ (8*rate n)^S := (t h).trans e
    constructor <;> linarith [mul_nonneg dp l,mul_nonneg dp l']
  rw [abs_of_nonneg (sub_nonneg.mpr h)] at near
  have h' : b ≤ z := by linarith [gap.2]
  have v : d*(1-switch n p i z) ≤ (8*rate n)^S := (u h).trans e
  have q : d*(1-switch n p (i+1) z) ≤ (8*rate n)^S := by
    calc
      _ ≤ (2*|z-b|)^S*(1-switch n p (i+1) z) := by
        apply mul_le_mul_of_nonneg_right _ (sub_nonneg.mpr r')
        apply pow_le_pow_left₀ (abs_nonneg _)
        rw [abs_of_nonneg (sub_nonneg.mpr h),abs_of_nonneg (sub_nonneg.mpr h')]; linarith [gap.2]
      _ ≤ 2^S*(4*rate n)^S := by
        rw [mul_pow,mul_assoc]; exact mul_le_mul_of_nonneg_left (u' h') (by positivity)
      _ = _ := by rw [← mul_pow]; congr 1; ring
  constructor <;> linarith [mul_le_of_le_one_right dp r,mul_le_of_le_one_right dp r']

private theorem window_degree (n p i : ℕ) : Deg X (3^(n+p)) (window n p i) := by
  have h (j : ℕ) : Deg X (3^(n+p)) (switch n p j) := by
    unfold switch
    split_ifs
    · exact Deg.constant _
    · exact Deg.constant _
    have q := iter_deg (((Deg.var (x:=X) ()).sub (Deg.constant (knot n j))).div 2) (n+p)
    rw [Nat.mul_one] at q
    exact ((Deg.constant 1).add q).div 2
  exact (h i).sub (h _)

private theorem localize (smooth : ContDiffOn ℝ ∞ H interval) (p : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, ∃ Q, Deg X (2^p + 3^(n+p)) Q ∧
      ∀ z, |z| ≤ 1 → |Q z-H z| ≤ C * (2*(2/3:ℝ)^(2^p))^n := by
  let S := 2^p
  have sp : 0 < S := by unfold S; positivity
  obtain ⟨C,hC,h⟩ := taylor_bound smooth (S-1)
  rw [Nat.sub_add_cancel sp] at h
  refine ⟨C*8^S,by positivity,fun n => ?_⟩
  let P := fun i => taylorWithinEval H (S-1) interval (knot n i)
  refine ⟨fun z => ∑ i ∈ range (2^n), P i z*window n p i z,?_,fun z hz => ?_⟩
  · apply Deg.sum; intro i _
    exact ((taylor_deg H (S-1) (knot n i)).mono (Nat.sub_le S 1)).mul (window_degree n p i)
  have one : ∑ i ∈ range (2^n), window n p i z = 1 := by
    unfold window; rw [sum_range_sub' (fun i => switch n p i z)]
    simp [switch]
  rw [abs_sub_comm,← mul_one (H z),← one,Finset.mul_sum,← sum_sub_distrib]
  apply (abs_sum_le_sum_abs ..).trans
  calc
    _ ≤ ∑ _i ∈ range (2^n), C*(8*rate n)^S := by
      apply sum_le_sum; intro i hi
      rw [← sub_mul,abs_mul]
      apply (mul_le_mul_of_nonneg_right (h _ (knot_mem (mem_range.mp hi).le) _ (abs_le.mp hz))
        (abs_nonneg _)).trans
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_left
        (window_bound n p i (mem_range.mp hi) z (abs_le.mp hz)) hC.le
    _ = _ := by
      rw [sum_const,card_range,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat,mul_pow,rate,← pow_mul,
        mul_comm n,pow_mul,mul_pow]
      ring

private theorem depth_power {L ε : ℝ} (hl : 1 ≤ L) (he : 0 < ε)
    (r : ℕ) (hr : 1 ≤ (r:ℝ)*ε) :
    (3:ℝ)^((depth L - 1)/r) ≤ L^ε := by
  let q := (depth L - 1)/r
  have nz : ⌊L⌋₊ ≠ 0 := Nat.ne_of_gt (Nat.le_floor (by simpa using hl : (↑(1:ℕ):ℝ) ≤ L))
  have e : q*r ≤ Nat.log 16 ⌊L⌋₊ := Nat.div_mul_le_self _ _
  have u : ((3:ℝ)^q)^r ≤ L := by
    rw [← pow_mul]
    apply le_trans _ (Nat.floor_le (by linarith : 0 ≤ L))
    exact_mod_cast ((Nat.pow_le_pow_left (by decide : 3 ≤ 16) (q*r)).trans
      ((Nat.pow_le_pow_right (by decide) e).trans (Nat.pow_log_le_self _ nz)))
  apply le_trans _ (Real.rpow_le_rpow (by positivity) u he.le)
  rw [← Real.rpow_natCast_mul (by positivity)]
  exact (Real.rpow_one _).symm.le.trans (Real.rpow_le_rpow_of_exponent_le
    (one_le_pow₀ (by norm_num)) hr)

private theorem order_choice (r : ℕ) : ∃ p : ℕ, 2*(2/3:ℝ)^(2^p) ≤ (1/4)^(8*r) := by
  obtain ⟨p,hp⟩ := exists_pow_lt_of_lt_one
    (by positivity : (0:ℝ) < (1/4)^(8*r)/2) (by norm_num : (2/3:ℝ)<1)
  refine ⟨p,?_⟩
  have h : (2/3:ℝ)^(2^p) ≤ (2/3)^p :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.lt_pow_self (by decide)).le
  linarith

private theorem calibrate {C β : ℝ} {r a : ℕ} (hc : 0 < C) (hβ : 0 < β)
    (small : β ≤ (1/4)^(8*r)) (start : β^a ≤ (1/4)^24/C) (hr : 0 < r)
    (h j : ℕ) :
    C * β^(a + ((h-1)/r+1+j)) ≤ err (h+j) := by
  have l : h ≤ r*((h-1)/r+1) := by have := Nat.lt_mul_div_succ (h-1) hr; omega
  have t : h+j ≤ r*((h-1)/r+1+j) := by
    rw [Nat.mul_add]; exact Nat.add_le_add l (Nat.le_mul_of_pos_left _ hr)
  rw [pow_add,← mul_assoc,mul_comm C]
  apply (mul_le_mul ((le_div_iff₀ hc).mp start)
    (pow_le_pow_left₀ hβ.le small ((h-1)/r+1+j)) (by positivity) (by positivity)).trans
  rw [← pow_mul,← pow_add]
  exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by rw [Nat.mul_assoc]; omega)

/-- Arbitrarily slow growth in the profile suffices to shift the entire
analytic error sequence. There are no extension or derivative bounds on `H`
among the hypotheses. -/
theorem approximation (smooth : ContDiffOn ℝ ∞ H (Set.Icc (-1) 1)) {ε : ℝ} (he : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ L : ℝ, 1 ≤ L →
      ∃ m : ℕ, (m:ℝ) ≤ C*L^ε ∧ ∃ Q : ℕ → ℝ → ℝ,
        (∀ j, Deg (fun (_ : Unit) (z : ℝ) => z) (m*4^j) (Q j)) ∧
        ∀ j z, |z| ≤ 1 → |Q j z-H z| ≤ err (depth L+j) := by
  obtain ⟨r,hr⟩ := exists_nat_gt (1/ε)
  have ge := (div_lt_iff₀ he).mp hr
  have rp : 0 < r := Nat.cast_pos.mp (lt_trans (by positivity) hr)
  obtain ⟨p,hp⟩ := order_choice r
  obtain ⟨C,hC,f⟩ := localize smooth p
  let β := 2*(2/3:ℝ)^(2^p)
  have bp : 0 < β := by unfold β; positivity
  have bl : β < 1 := hp.trans_lt (pow_lt_one₀ (by norm_num) (by norm_num) (by positivity))
  obtain ⟨a,ha⟩ := exists_pow_lt_of_lt_one (by positivity : 0 < (1/4)^24/C) bl
  let A := 2^p + 3^(a+1+p)
  refine ⟨A,by unfold A; positivity,fun L hl => ?_⟩
  let q := (depth L-1)/r
  let m := A*3^q
  refine ⟨m,by
    unfold m; rw [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
    exact mul_le_mul_of_nonneg_left (depth_power hl he r ge.le) (Nat.cast_nonneg _),?_⟩
  choose Q d e using fun j => f (a+(q+1+j))
  refine ⟨Q,fun j => (d j).mono ?_,fun j z hz =>
    (e j z hz).trans (calibrate hC bp hp ha.le rp (depth L) j)⟩
  rw [show a+(q+1+j)+p = (a+1+p)+q+j by omega,pow_add,pow_add]
  unfold m A
  rw [add_mul,add_mul]
  exact Nat.add_le_add ((Nat.le_mul_of_pos_right _ (by positivity)).trans
    (Nat.le_mul_of_pos_right _ (by positivity))) (Nat.mul_le_mul_left _
      (Nat.pow_le_pow_left (by decide : 3 ≤ 4) j))

/-! The two linear rules use the same sequence of polynomial approximants.
The additional profile shift in the accuracy is needed only by the classes,
not by the cheap coordinates. -/

private structure Scheme (H : ℝ → ℝ) (h m : ℕ) where
  Q : ℕ → ℝ → ℝ
  deg : ∀ j, Deg X (m*4^j) (Q j)
  err : ∀ j z, |z| ≤ 1 → |Q j z-H z| ≤ Smooth.err (h+j)
  unit : ∀ z, |z| ≤ 1 → |H z| ≤ 1

variable {h m : ℕ}

private theorem Scheme.input (S : Scheme H h m) (d : Deg x 1 T) (j : ℕ) :
    Deg x (m*4^j) (fun z => S.Q j (T z)) := by
  simpa only [Nat.mul_one] using (S.deg j).subst T (a:=1) (y:=x) (fun _ => d)

private theorem wave_rule (S : Scheme H h m) (d : Deg x 1 T) (t : ∀ z, |T z| ≤ 1)
    (r j : ℕ) (hr : 0 < r) :
    ∃ P, Deg x (9*m*(j+r+1)) P ∧ ∀ z,
      |cos (j*arccos (H (T z))) - P z| ≤ 1/(32*((j+r+1:ℕ):ℝ)^2) := by
  let A := fun i (_ : Unit) z => S.Q i (T z)
  have D (i : ℕ) (u : Unit) : Deg x (m*4^i) (A i u) := S.input d i
  have unit (z : Ω) (y : Unit → ℝ) (hy : ∀ i, |y i| ≤ 1) : ‖cheb j (y ())‖ ≤ 1 := by
    have l := abs_le.mp (hy ())
    rw [← cos_arccos l.1 l.2,cheb_cos,Complex.norm_real,Real.norm_eq_abs]
    exact abs_cos_le_one _
  obtain ⟨P,p,e⟩ := quadratic_round (j+r+1) (by omega) (by omega : j ≤ j+r+1)
    D (cheb_form x j) unit (fun _ z => H (T z)) (fun _ z => S.unit _ (t z))
    (fun i _ z => (S.err i _ (t z)).trans
      (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)))
  refine ⟨P,p.mono (by nlinarith),fun z => ?_⟩
  have l := abs_le.mp (S.unit _ (t z))
  have q := e z
  rw [← cos_arccos l.1 l.2,cheb_cos,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs] at q
  exact q

set_option maxHeartbeats 600000 in
private theorem powers (S : Scheme H h m) (d : Deg x 1 T) (t : ∀ z, |T z| ≤ 1)
    (r : ℕ) (hr : 0 < r) :
    ∃ P : ℕ → Ω → ℝ, (∀ e, Deg x (9*m*(e+r+1)) (P e)) ∧
    ∀ (K : Type) (s : Finset K) (e : K → ℕ) (q : K → ℝ),
      (∀ y : ℝ, |y| ≤ 1 → |∑ i ∈ s, y^(e i)*q i| ≤ 2) → ∀ z,
      |(∑ i ∈ s, H (T z)^(e i)*q i) - ∑ i ∈ s, P (e i) z*q i| ≤ 1/(8*(r:ℝ)) := by
  choose W D E using fun j => wave_rule S d t r j hr
  choose a vanish form using expansion
  let P := fun e z => ∑ j ∈ range (e+1), a e j*W j z
  refine ⟨P,fun e => ?_,fun K s e q bound z => ?_⟩
  · apply Deg.sum; intro i hi
    have le : i+r+1 ≤ e+r+1 := by have := mem_range.mp hi; omega
    exact ((D i).smul (a e i)).mono (Nat.mul_le_mul_left (9*m) le)
  let N := s.sup e + 1
  let b := fun j => ∑ i ∈ s, a (e i) j * q i
  have ext (i) (hi : i ∈ s) : e i < N := Nat.lt_succ_of_le (le_sup hi)
  have expand (f : ℕ → ℝ) :
      (∑ i ∈ s, (∑ j ∈ range N, a (e i) j * f j)*q i) = ∑ j ∈ range N, b j*f j := by
    simp only [b,sum_mul]; rw [sum_comm]
    exact sum_congr rfl fun j _ => sum_congr rfl fun i _ => by ring
  have trig (u : ℝ) :
      (∑ i ∈ s, cos u^(e i)*q i) = ∑ j ∈ range N, b j*cos (j*u) := by
    rw [← expand]
    exact sum_congr rfl fun i hi => by rw [form _ _ (ext i hi)]
  have B (j) (hj : j ∈ range N) : |b j| ≤ 4 := by
    have eq := coefficient N b 2 (fun u => by rw [← trig]; exact bound _ (abs_cos_le_one _))
      j (mem_range.mp hj)
    norm_num at eq; exact eq
  have app : (∑ i ∈ s, P (e i) z*q i) = ∑ j ∈ range N, b j*W j z := by
    rw [← expand]
    apply sum_congr rfl; intro i hi
    apply congrArg (· * q i)
    apply sum_subset (range_mono (ext i hi)); intro j _ hn
    rw [vanish _ _ (by simp at hn; omega),zero_mul]
  have l := abs_le.mp (S.unit _ (t z))
  have tr := trig (arccos (H (T z)))
  rw [cos_arccos l.1 l.2] at tr
  rw [app,tr,← sum_sub_distrib]
  apply (abs_sum_le_sum_abs ..).trans
  calc
    _ ≤ ∑ j ∈ range N, (1/8:ℝ)*(1/((j+r+1:ℕ):ℝ)^2) := by
      apply sum_le_sum; intro j hj
      rw [← mul_sub,abs_mul]
      exact (mul_le_mul (B j hj) (E j z) (abs_nonneg _) (by norm_num)).trans_eq (by ring)
    _ ≤ _ := by
      rw [← Finset.mul_sum]
      exact (mul_le_mul_of_nonneg_left (squares r N hr) (by norm_num : (0:ℝ) ≤ 1/8)).trans_eq (by ring)

private theorem evaluate_sum {A : ℕ → I → Ω → ℝ} {d : ℕ} (M : ℕ)
    (D : ∀ j i, Deg x (m*4^j) (A j i)) (s : Finset K) (F : K → Field Ω I)
    (f : ∀ a ∈ s, Form x d 0 (F a)) (q : K → ℝ) (z : Ω) :
    evaluate A M M (fun z w => ∑ a ∈ s, F a z w * (q a:ℂ)) z =
      ∑ a ∈ s, evaluate A M M (F a) z * (q a:ℂ) := by
  induction s using Finset.induction_on with
  | empty =>
    have v := evaluate_scale D (Form.zero (I:=I) (x:=x) (d:=d) (c:=0)) (fun _ => 0) M M z
    simp only [Complex.ofReal_zero,mul_zero] at v
    simp only [sum_empty]; exact v
  | insert a s ha ih =>
    have l := f a (mem_insert_self ..)
    have r : ∀ b ∈ s, Form x d 0 (F b) := fun b hb => f b (mem_insert_of_mem hb)
    have g (b) (hb : b ∈ s) : Form x d 0 (fun z w => F b z w * (q b:ℂ)) :=
      (r b hb).mul (Form.scalar (Deg.const (q b)))
    simp only [sum_insert ha,← ih r]
    rw [evaluate_add D (l.mul (Form.scalar (Deg.const (q a)))) (Form.sum s _ g),
      evaluate_scale D l (fun _ => q a)]

variable [Fintype I] {w : I → ℝ} {B : ℝ}

private def RuleAt (H : ℝ → ℝ) (s : Finset K) (e : K → I → ℕ) (B : ℝ) (w : I → ℝ)
    (G h m : ℕ) (g : ℕ ⊕ I) (P : K → (I → ℝ) → ℝ) :=
  (∀ a ∈ s, Cost w (9*m *
    (2*bill (slice B w G g) w e a + surcharge s e B w G h a g)) (P a)) ∧
  ∀ z : Box I, Rule s (partVal (slice B w G g) e)
    (fun i => H (z.val i)) (fun a => P a z.val) (loss I g)

private theorem singleton_rule (S : Scheme H h m) (s : Finset K) (e : K → I → ℕ) (hb : 0 < B)
    (pos : ∀ i, 0 < w i) (hn : 0 < Fintype.card I) (G : ℕ) (i : I) :
    ∃ P, RuleAt H s e B w G h m (.inr i) P := by
  let u := slice B w G (.inr i)
  let r := 16*Fintype.card I
  have hr : 0 < r := by unfold r; positivity
  have ⟨one,price⟩ := slice_cheap (B:=B) pos G i
  unfold RuleAt
  by_cases hi : i ∈ u
  · have eq : slice B w G (.inr i) = {i} := by
      ext j; simp; exact ⟨one j,fun h => h.symm ▸ hi⟩
    have wi := price i hi
    let T := fun (_ : Unit) (z : Box I) => z.val i
    obtain ⟨W,D,E⟩ := powers S (T:=T ()) (Deg.var (x:=T) ()) (fun z => z.property i) r hr
    choose P p a using fun k => RoundingProfile.lift wi.1.le (T:=T)
      (fun _ => ⟨_,Cost.var i,fun _ => rfl⟩) (D (e k i))
    rw [eq]
    refine ⟨P,fun k _ => (p k).mono ?_,fun z => ⟨fun j => S.unit _ (z.property j),?_⟩⟩
    · simp only [bill,sum_singleton,surcharge,r]; push_cast
      rw [mul_assoc]; apply mul_le_mul_of_nonneg_left _ (by positivity)
      nlinarith [mul_nonneg (Nat.cast_nonneg (e k i)) wi.1.le,
        mul_le_mul_of_nonneg_left wi.2 (Nat.cast_nonneg (Fintype.card I))]
    intro q unit
    simp only [partVal,prod_singleton,a] at unit ⊢
    exact E K s (fun k => e k i) q (fun y hy => unit (fun _ => y) (fun _ => hy)) z
  · have eq : slice B w G (.inr i) = ∅ :=
      eq_empty_iff_forall_notMem.mpr fun j hj => hi ((one j hj) ▸ hj)
    rw [eq]
    refine ⟨fun _ _ => 1,fun k _ => (Cost.const _).mono ?_,fun z =>
      ⟨fun j => S.unit _ (z.property j),fun q _ => ?_⟩⟩
    · simp only [bill,sum_empty,surcharge]; have := decay_pos G; positivity
    · simp only [partVal,prod_empty,sub_self,abs_zero,loss]; positivity

set_option maxHeartbeats 900000 in
private theorem class_rule (S : Scheme H h m) (s : Finset K) (e : K → I → ℕ) (hb : 0 < B)
    (pos : ∀ i, 0 < w i) (G g : ℕ) (hg : g < G) :
    ∃ P, RuleAt H s e B w G h m (.inl g) P := by
  let u := band B w g
  let b := B * decay g
  let D := classDegree s e B w g
  let M := cap D h (shift g)
  let T := fun i (z : Box I) => if i ∈ u then z.val i else 0
  have t (i) (z : Box I) : |T i z| ≤ 1 := by
    unfold T; split; exact z.property i; simp
  have bp : 0 ≤ b := mul_nonneg hb.le (decay_pos g).le
  have ht (i) : ∃ p, Cost w b p ∧ ∀ z : Box I, p z.val = T i z := by
    by_cases hi : i ∈ u
    · exact ⟨_,(Cost.var i).mono (class_price g i hi).2,fun _ => by simp [T,hi]⟩
    · exact ⟨_,(Cost.const 0).mono bp,fun _ => by simp [T,hi]⟩
  let U := fun a => u.sigma fun i => range (e a i)
  let σ : (Σ _ : I, ℕ) → I := Sigma.fst
  have card (a) : (U a).card = bandDegree e B w a g := by simp [U,card_sigma,u,bandDegree]
  let F := fun a => (monomial σ (U a) : Field (Box I) I)
  have form (a) (ha : a ∈ s) : Form T D 0 (F a) :=
    (monomial_form T σ (U a)).mono ((card a).trans_le
      (le_sup (f:=fun a => bandDegree e B w a g) ha)) le_rfl
  let A := fun j i z => S.Q j (T i z)
  have ad : ∀ j i, Deg T (m*4^j) (A j i) := fun j i => S.input (Deg.var i) j
  choose W d eq using fun a => evaluate_joint ad (monomial_form T σ (U a)) M M
  choose P p liftP using fun a => RoundingProfile.lift bp ht (d a)
  unfold RuleAt; rw [slice_band hb pos hg]
  refine ⟨P,fun a _ => (p a).mono ?_,fun z => ⟨fun i => S.unit _ (z.property i),?_⟩⟩
  · have l : ((U a).card:ℝ)*b ≤ 2*bill u w e a := by
      rw [card,bandDegree,Nat.cast_sum,sum_mul,bill,Finset.mul_sum]
      apply sum_le_sum; intro i hi
      have q : b ≤ 2*w i := (class_price g i hi).1
      linarith [mul_le_mul_of_nonneg_left q (Nat.cast_nonneg (e a i))]
    simp only [surcharge,← card,zero_add,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
    change _ ≤ 9*(m:ℝ)*(2*bill u w e a + b * layers (U a).card M M)
    have v := Nat.cast_nonneg (α:=ℝ) m
    linarith only [mul_le_mul_of_nonneg_left l v,
      mul_nonneg (mul_nonneg v bp) (Nat.cast_nonneg (layers (U a).card M M)),
      mul_nonneg v (mul_nonneg (Nat.cast_nonneg (U a).card) bp)]
  intro q unit
  let L : Field (Box I) I := fun z w => ∑ a ∈ s, F a z w * (q a:ℂ)
  have fl : Form T D 0 L :=
    Form.sum s _ fun a ha => (form a ha).mul (Form.scalar (Deg.const (q a)))
  have val (z : Box I) (y : I → ℝ) :
      L z (fun i => y i) = ((∑ a ∈ s, partVal u e a y*q a:ℝ):ℂ) := by
    simp [L,F,U,σ,monomial,prod_sigma,partVal]
  have norm (z : Box I) (y : I → ℝ) (hy : ∀ i, |y i| ≤ 1) : ‖L z (fun i => y i)‖ ≤ 2 := by
    rw [val,Complex.norm_real,Real.norm_eq_abs]; exact unit y hy
  have err := evaluate_error h (shift g) ad fl 2 (by norm_num) norm
    (fun i z => H (T i z)) (fun i z => S.unit _ (t i z)) (fun j i z => S.err j _ (t i z)) z
  have id₁ (a) : partVal u e a (fun i => H (T i z)) =
      partVal (band B w g) e a (fun i => H (z.val i)) :=
    prod_congr rfl fun i hi => by simp [T,u,hi]
  have id₂ : evaluate A M M L z = ((∑ a ∈ s, P a z.val * q a : ℝ):ℂ) := by
    unfold L; rw [evaluate_sum M ad s F form q z]
    simp only [F,eq,liftP,Complex.ofReal_sum,Complex.ofReal_mul]
  change ‖_ - evaluate A M M L z‖ ≤ _ at err
  rw [val,id₂,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs] at err
  simp only [id₁] at err
  rw [loss]; exact err.trans_eq (by ring)

private theorem all_rules (S : Scheme H h m) (s : Finset K) (e : K → I → ℕ) (hb : 0 < B)
    (pos : ∀ i, 0 < w i) (hn : 0 < Fintype.card I) (G : ℕ) :
    ∃ P : ℕ ⊕ I → K → (I → ℝ) → ℝ, ∀ g ∈ parts I G, RuleAt H s e B w G h m g (P g) := by
  have single (g : ℕ ⊕ I) : ∃ P, g ∈ parts I G → RuleAt H s e B w G h m g P := by
    by_cases hg : g ∈ parts I G
    · suffices ∃ P, RuleAt H s e B w G h m g P by
        obtain ⟨P,p⟩ := this; exact ⟨P,fun _ => p⟩
      cases g with
      | inl g => exact class_rule S s e hb pos G g (mem_range.mp (inl_mem_disjSum.mp hg))
      | inr i => exact singleton_rule S s e hb pos hn G i
    exact ⟨fun _ _ => 0,fun l => (hg l).elim⟩
  choose P hp using single; exact ⟨P,hp⟩

set_option maxHeartbeats 700000 in
private theorem combine_rules (s : Finset K) (α : K → ℝ) (e : K → I → ℕ) (hb : 0 < B)
    (pos : ∀ i, 0 < w i) (hn : 0 < Fintype.card I) (G : ℕ) (hg : cutoffIndex (Fintype.card I) ≤ G)
    (price : ∀ a ∈ s, weight w (e a) ≤ B)
    (unit : ∀ y : I → ℝ, (∀ i, |y i| ≤ 1) → |value s α e y| ≤ 1)
    (S : Scheme H (depth (jointProfile s e B w G)) m) :
    ∃ R, Cost w (9*(m:ℝ)*(67108895*B)) R ∧ ∀ z : I → ℝ, (∀ i, |z i| ≤ 1) →
      |value s α e (fun i => H (z i)) - R z| ≤ 3/128 := by
  let h := depth (jointProfile s e B w G)
  let r := parts I G
  obtain ⟨P,hP⟩ := all_rules S s e hb pos hn G
  refine ⟨fun z => ∑ a ∈ s, (∏ g ∈ r, P g a z)*α a,?_,?_⟩
  · apply cost_sum _ _ (by positivity); intro a ha
    let t := fun g => 9*(m:ℝ) * (2*bill (slice B w G g) w e a + surcharge s e B w G h a g)
    have p := cost_prod (w:=w) r (fun g => P g a) t (fun g hg => (hP g hg).1 a ha)
    apply (p.mul (Cost.const (α a))).mono
    have base : ∑ g ∈ r, bill (slice B w G g) w e a ≤ B := by
      apply le_trans _ (price a ha)
      unfold bill slice r
      rw [sum_fiberwise_of_maps_to (assigned (w:=w) (B:=B) G)]
      exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun i _ _ =>
        mul_nonneg (Nat.cast_nonneg _) (pos i).le
    have q : ∑ g ∈ r, surcharge s e B w G h a g ≤ 67108893*B :=
      total_surcharge s e hb hn G hg a ha
    unfold t
    rw [add_zero,← Finset.mul_sum,sum_add_distrib,← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (by linarith only [base,q]) (by positivity)
  intro z hz
  have q := total_loss G hn
  have nn (g) (_ : g ∈ r) : 0 ≤ loss I g := by
    cases g with
    | inl g => exact div_nonneg (decay_pos _).le (by norm_num)
    | inr i => unfold loss; positivity
  have res := chain s (parts I G) α (fun g => partVal (slice B w G g) e)
    (fun _ i => H (z i)) (fun g a => P g a z) (loss I) nn
    (q.trans (by norm_num)) (fun g hg => (hP g hg).2 ⟨z,hz⟩)
    (fun y hy => by rw [split_value s α e pos price G]; exact unit _ (fun i => hy _ i))
  rw [split_value s α e pos price G] at res
  exact res.trans q

/-- Prescribed smooth-map rounding. The constant depends only on the map
and the exponent, not on the dimension, the costs or the monomial powers.
No sign or plateau property of the prescribed map is needed. -/
theorem prescribed_round (smooth : ContDiffOn ℝ ∞ H (Set.Icc (-1) 1))
    (rangeH : ∀ t, |t| ≤ 1 → |H t| ≤ 1) {ε : ℝ} (he : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (I K : Type) [Fintype I] (s : Finset K) (α : K → ℝ)
      (e : K → I → ℕ) (B : ℝ) (w : I → ℝ), 0 < B → (∀ i, 0 < w i) → 0 < Fintype.card I →
      (∀ a ∈ s, weight w (e a) ≤ B) →
      (∀ y : I → ℝ, (∀ i, |y i| ≤ 1) → |value s α e y| ≤ 1) →
      let L := jointProfile s e B w (cutoffIndex (Fintype.card I))
      ∃ R, Cost w (C*B*L^ε) R ∧ Cost w (C*B*(log (4+(Fintype.card I:ℝ)))^ε) R ∧
        ∀ z : I → ℝ, (∀ i, |z i| ≤ 1) →
          |value s α e (fun i => H (z i)) - R z| ≤ 1/32 := by
  obtain ⟨A,p,f⟩ := approximation smooth he
  refine ⟨9*A*67108895*11^ε,by positivity,?_⟩
  intro I K inst s α e B w hb pos hn price unit L
  have l : 1 ≤ L := joint_one ..
  have lp : 0 ≤ L := by linarith
  obtain ⟨m,hm,Q,d,q⟩ := f L l
  have S : Scheme H (depth L) m := ⟨Q,d,q,rangeH⟩
  obtain ⟨R,c,v⟩ := combine_rules s α e hb pos hn _ le_rfl price unit S
  have cost : Cost w (9*A*67108895*B*L^ε) R :=
    c.mono (by linarith only [mul_le_mul_of_nonneg_right hm hb.le])
  refine ⟨R,cost.mono ?_,cost.mono ?_,fun z hz => (v z hz).trans (by norm_num)⟩
  · apply mul_le_mul_of_nonneg_right _ (by positivity)
    apply mul_le_mul_of_nonneg_right _ hb.le
    exact le_mul_of_one_le_right (by positivity) (Real.one_le_rpow (by norm_num) he.le)
  have le : L ≤ profile (classDegree s e B w) (cutoffIndex (Fintype.card I)) := min_le_left ..
  have ll := log_base (Fintype.card I)
  have bound : L ≤ 11*log (4+(Fintype.card I:ℝ)) := by
    linarith only [le,profile_linear _ (cutoffIndex (Fintype.card I)) (class_bound s e hb pos price),
      cutoff_log _ hn,ll]
  have t := Real.rpow_le_rpow lp bound he.le
  rw [Real.mul_rpow (by norm_num) (by linarith)] at t
  exact (mul_le_mul_of_nonneg_left t (show 0 ≤ 9*A*67108895*B by positivity)).trans_eq (by ring)

#check approximation
#print axioms approximation
#check prescribed_round
#print axioms prescribed_round
end PartialComposition.PrescribedMap
