module
public import CubeDegree
/-! A polynomial spline cutoff. Iterations of the cubic both flatten the
endpoints of the central piece and approximate the two step functions
used to splice it to the constant pieces. No Fourier regularity premise
is needed. -/
@[expose] public section
namespace PartialComposition.Round
open scoped Classical
noncomputable section
variable {I Ω : Type} {x : I → Ω → ℝ} {p : Ω → ℝ} {d : ℕ}

def cubic (x : ℝ) := (3*x-x^3)/2

def iter : ℕ → ℝ → ℝ
  | 0,t => t
  | j+1,t => cubic (iter j t)

theorem advance (j : ℕ) (t : ℝ) : iter (j+1) t=iter j (cubic t) := by
  induction j with
  | zero => rfl
  | succ j ih => rw [iter,ih]; rfl

theorem combine (j k : ℕ) (t : ℝ) : iter (j+k) t=iter k (iter j t) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [← Nat.add_assoc,iter,ih]; rfl

theorem odd (j : ℕ) (t : ℝ) : iter j (-t) = -iter j t := by
  induction j with
  | zero => rfl
  | succ j ih => rw [iter,iter,ih]; unfold cubic; ring

theorem factor (t : ℝ) : 1-cubic t = (1-t)^2*((2+t)/2) := by unfold cubic; ring

theorem step {t : ℝ} (a : 0≤t) (b : t≤1) : t≤cubic t ∧ cubic t≤1 := by
  constructor
  · unfold cubic; nlinarith [mul_nonneg (show 0≤1-t^2 by nlinarith) a]
  · rw [← sub_nonneg,factor]; positivity

theorem bounded {t : ℝ} (a : 0≤t) (b : t≤1) (k : ℕ) : t ≤ iter k t ∧ iter k t≤1 := by
  induction k with
  | zero => exact ⟨le_rfl,b⟩
  | succ k ih =>
    have h := step (a.trans ih.1) ih.2; exact ⟨ih.1.trans h.1,h.2⟩

theorem preserves {t : ℝ} (h : |t|≤1) (k : ℕ) : |iter k t|≤1 := by
  rcases le_total 0 t with p|p
  · have q := bounded p (le_trans (le_abs_self _) h) k
    rw [abs_of_nonneg (p.trans q.1)]; exact q.2
  · have q := bounded (neg_nonneg.mpr p) ((neg_le_abs _).trans h) k
    rw [odd] at q; rw [abs_of_nonpos (by linarith : iter k t≤0)]; exact q.2

theorem convergence {t : ℝ} (a : 0≤t) (b : t≤1) (j : ℕ) :
    t*(1-iter j t) ≤ (2/3:ℝ)^j*(1-t)*iter j t := by
  induction j generalizing t with
  | zero => rw [iter]; ring_nf; exact le_rfl
  | succ j ih =>
    rw [advance,pow_succ]
    obtain ⟨l,r⟩ := step a b
    by_cases z : t=0
    · subst t; have g := (bounded (by linarith : 0≤cubic 0) r j).1
      rw [zero_mul]; exact mul_nonneg (by norm_num) (by linarith)
    have c : 0<cubic t := lt_of_lt_of_le (lt_of_le_of_ne a (Ne.symm z)) l
    have e : t*(1-cubic t) ≤ (2/3:ℝ)*(1-t)*cubic t := by
      have q : 0 ≤ t^2*(1-t)*(3+t) :=
        mul_nonneg (mul_nonneg (sq_nonneg _) (by linarith)) (by linarith)
      unfold cubic; linarith
    apply (mul_le_mul_iff_of_pos_left c).mp
    have v := (bounded c.le r j).1
    linarith [mul_le_mul_of_nonneg_left (ih c.le r) a,
      mul_le_mul_of_nonneg_right e (mul_nonneg (by positivity : 0≤(2/3:ℝ)^j) (c.le.trans v))]

theorem iter_deg (h : Deg x d p) (j : ℕ) : Deg x (3^j*d) (fun z => iter j (p z)) := by
  induction j with
  | zero => simpa [iter] using h
  | succ j ih =>
    rw [pow_succ',Nat.mul_assoc]; simp only [iter,cubic]
    exact (((ih.smul 3).mono (by omega)).sub (ih.pow 3)).div 2

theorem flat (j : ℕ) : ∃ C : ℝ,1≤C ∧ ∀ t,|t|≤3 → |1-iter j t| ≤ C*|1-t|^(2^j) := by
  induction j with
  | zero => exact ⟨1,le_rfl,fun t _ => by simp [iter]⟩
  | succ j ih =>
    obtain ⟨C,c,h⟩ := ih
    let A := C*4^(2^j)
    have a : 0≤A := by unfold A; exact mul_nonneg (by linarith) (by positivity)
    refine ⟨C^2*(3+A),by nlinarith [mul_nonneg (sq_nonneg C) a],fun t b => ?_⟩
    have q := h t b
    have l : |1-iter j t| ≤ A := q.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (abs_nonneg _) (by rw [abs_le] at b ⊢; constructor <;> linarith) _) (by linarith))
    have u : |(2+iter j t)/2|≤3+A := by rw [abs_le] at l ⊢; constructor <;> linarith
    rw [iter,factor,abs_mul,abs_pow,pow_succ (2:ℕ),pow_mul]
    exact (mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) q 2) u (abs_nonneg _) (sq_nonneg _)).trans_eq (by ring)

theorem steep (j : ℕ) {t : ℝ} (a : 0≤t) (b : t≤1) :
    t^64*|1-iter (j+6) t| ≤ 2^64*((2/3:ℝ)^64)^j := by
  have boost (r : ℕ) : 2*(1-iter (j+r) t) ≤ (2*(1-iter j t))^(2^r) := by
    induction r with
    | zero => simp
    | succ r ih =>
      have h := (bounded a b (j+r)).2
      rw [← Nat.add_assoc,iter,factor,pow_succ (2:ℕ),pow_mul]
      apply le_trans _ (pow_le_pow_left₀ (by linarith : 0≤2*(1-iter (j+r) t)) ih 2)
      nlinarith [mul_nonneg (sq_nonneg (1-iter (j+r) t)) (show 0≤2-iter (j+r) t by linarith)]
  have q : t*(1-iter j t) ≤ (2/3:ℝ)^j := (convergence a b j).trans (by
    rw [mul_assoc]; apply mul_le_of_le_one_right (by positivity)
    exact (mul_le_of_le_one_left (a.trans (bounded a b _).1) (by linarith)).trans (bounded a b _).2)
  have e : |1-iter (j+6) t| ≤ (2*(1-iter j t))^64 := by
    rw [abs_of_nonneg (sub_nonneg.mpr (bounded a b _).2)]
    exact le_trans (show 1-iter (j+6) t ≤ 2*(1-iter (j+6) t) by linarith [(bounded a b (j+6)).2]) (boost 6)
  apply (mul_le_mul_of_nonneg_left e (pow_nonneg a 64)).trans
  rw [← mul_pow,show t*(2*(1-iter j t))=2*(t*(1-iter j t)) by ring,mul_pow,← pow_mul,mul_comm 64,pow_mul]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (mul_nonneg a (sub_nonneg.mpr (bounded a b j).2)) q _) (by positivity)

def tail (t : ℝ) := if 1<t then 1-iter 6 t else 0

def patch (j : ℕ) (t : ℝ) := (1-iter 6 t)*((1+iter (j+6) ((t-1)/4))/2)

def H (t : ℝ) := iter 6 (3*t) + tail (3*t) - tail (-(3*t))

def approx (j : ℕ) (t : ℝ) := iter 6 (3*t) + patch j (3*t) - patch j (-(3*t))

theorem at_one (j : ℕ) : iter j 1=1 := le_antisymm (bounded zero_le_one le_rfl j).2 (bounded zero_le_one le_rfl j).1

theorem outside {t : ℝ} (b : 1/3 ≤ t) : H t=1 := by
  rw [H,tail,tail,ite_eq_right (by linarith : ¬1< -(3*t))]
  split
  · ring
  · rw [show 3*t=1 by linarith,at_one]; ring

theorem Hodd (t : ℝ) : H (-t) = -H t := by simp only [H,mul_neg,neg_neg,odd]; ring

theorem range_H (t : ℝ) : |H t|≤1 := by
  by_cases a : 1/3≤t
  · simp [outside a]
  by_cases b : 1/3≤ -t
  · rw [← abs_neg,← Hodd,outside b]; simp
  rw [H,tail,tail,ite_eq_right (by linarith : ¬1<3*t),ite_eq_right (by linarith : ¬1< -(3*t)),add_zero,sub_zero]
  exact preserves (by rw [abs_le]; constructor <;> linarith) _

theorem patch_deg (h : Deg x d p) (j : ℕ) :
    Deg x (3^6*d+3^(j+6)*d) (fun z => patch j (p z)) :=
  ((Deg.constant 1).sub (iter_deg h 6)).mul
    (((Deg.constant 1).add (iter_deg ((h.sub (Deg.constant 1)).div 4) (j+6))).div 2)

theorem approx_deg (h : Deg x d p) (j : ℕ) :
    Deg x (1458*4^j*d) (fun z => approx j (p z)) := by
  apply Deg.mono (((iter_deg (h.smul 3) 6).mono (Nat.le_add_right ..)).add
    (patch_deg (h.smul 3) j) |>.sub (patch_deg (h.smul 3).neg j))
  rw [pow_add,← add_mul]; apply Nat.mul_le_mul_right; norm_num
  nlinarith [Nat.pow_le_pow_left (by decide : 3≤4) j,show 1≤(4:ℕ)^j by exact Nat.one_le_pow _ _ (by decide)]

theorem patch_bound (C : ℝ) (c : 1≤C) (h : ∀ t,|t|≤3 → |1-iter 6 t|≤C*|1-t|^64)
    (j : ℕ) (t : ℝ) (b : |t|≤3) :
    |patch j t-tail t| ≤ C*4^64*2^64*((2/3:ℝ)^64)^j := by
  let u := |(t-1)/4|
  have a : 0≤u := abs_nonneg _
  have l : u≤1 := by unfold u; rw [abs_le] at b ⊢; constructor <;> linarith
  have e : |patch j t-tail t| = |1-iter 6 t| * |1-iter (j+6) u|/2 := by
    rw [patch,tail]; unfold u; split
    · rw [abs_of_nonneg (by linarith : 0≤(t-1)/4),show (1-iter 6 t)*((1+iter (j+6) ((t-1)/4))/2)-(1-iter 6 t) =
          -(1-iter 6 t)*(1-iter (j+6) ((t-1)/4))/2 by ring,abs_div,abs_mul,abs_neg,abs_of_pos (by norm_num : (0:ℝ)<2)]
    · rw [abs_of_nonpos (by linarith : (t-1)/4≤0),odd,sub_neg_eq_add,sub_zero,abs_mul,abs_div,abs_of_pos (by norm_num : (0:ℝ)<2),mul_div_assoc]
  have g : |1-t| = 4*u := by unfold u; rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<4),abs_sub_comm]; ring
  have q := h t b; rw [g,mul_pow,← mul_assoc] at q
  have cp : 0≤C := by linarith
  rw [e]; apply le_trans (div_le_self (by positivity) (by norm_num : (1:ℝ)≤2))
  apply le_trans (mul_le_mul_of_nonneg_right q (abs_nonneg _))
  rw [mul_assoc (C*4^64),mul_assoc (C*4^64)]
  exact mul_le_mul_of_nonneg_left (steep j a l) (by positivity)

theorem sequence : ∃ B : ℕ,∀ j t,|t|≤1 → |approx (B+j) t-H t| ≤ (1/4:ℝ)^(8*j+24) := by
  obtain ⟨C,c,h⟩ := flat 6
  have cp : 0<C := by linarith
  let D := C*4^64*2^64
  have dp : 0<D := by unfold D; positivity
  obtain ⟨B,b⟩ := exists_pow_lt_of_lt_one (by positivity : 0<(1/4:ℝ)^24/(2*D))
    (by norm_num : (2/3:ℝ)^64<1)
  refine ⟨B,fun j t u => ?_⟩
  have l : |3*t|≤3 := by rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<3)]; linarith
  have q := patch_bound C c h (B+j) (3*t) l
  have r := patch_bound C c h (B+j) (-(3*t)) (by simpa using l)
  have w : |approx (B+j) t-H t| ≤ 2*D*((2/3:ℝ)^64)^(B+j) := by
    unfold approx H D; rw [abs_le] at q r ⊢; constructor <;> linarith
  apply w.trans; rw [pow_add,pow_add (1/4:ℝ),pow_mul,mul_comm _ ((1/4:ℝ)^24),← mul_assoc]
  exact mul_le_mul (by linarith [(lt_div_iff₀ (by positivity : 0<2*D)).mp b])
    (pow_le_pow_left₀ (by positivity) (by norm_num : (2/3:ℝ)^64≤(1/4:ℝ)^8) j) (by positivity) (by positivity)

#print axioms approx_deg
#print axioms sequence
end
end PartialComposition.Round
