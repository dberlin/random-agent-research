module
public import EllipseGrowth
public import Rounding
@[expose] public section
namespace PartialComposition.Smooth
open scoped Classical
open Finset Disk Form
noncomputable section
variable {Ω I J : Type} {x : J → Ω → ℝ} {F : Field Ω I} {d c B m : ℕ}

def u (j : ℕ) := (1/4:ℝ)^j
def err (j : ℕ) := (1/4:ℝ)^(8*j+24)
def δ (j : ℕ) := (u j)^6/128
def R (j : ℕ) := 1024/u j
def k (d j : ℕ) := d/16^j
def radius (j : ℕ) := 1+(u j)^2/2

theorem up (j : ℕ) : 0<u j := by unfold u; positivity
theorem small (j : ℕ) : u j≤1 := pow_le_one₀ (by norm_num) (by norm_num)
theorem us (j : ℕ) : u (j+1)=u j/4 := by rw [u,pow_succ,u]; ring
theorem large (j : ℕ) : 4≤R j := (le_div_iff₀ (up j)).mpr (by linarith [small j])
theorem err_pos (j : ℕ) : 0≤err j := by unfold err; positivity
theorem err_step (j : ℕ) : err (j+1)≤err j :=
  pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)

theorem space (j : ℕ) : R j*(2*err j) ≤ δ j-δ (j+1) := by
  have t := small j
  have h : err j=(u j)^8*(1/4:ℝ)^24 := by unfold err u; rw [pow_add,mul_comm 8,pow_mul]
  rw [h,R,δ,δ,us]
  have g := up j; field_simp; nlinarith [pow_nonneg g.le 7]

theorem tube (j : ℕ) : δ j+err j ≤ (radius j-1)^2/(2*radius j) := by
  have h : err j=(u j)^8*(1/4:ℝ)^24 := by unfold err u; rw [pow_add,mul_comm 8,pow_mul]
  have p := up j
  have q : 0<radius j := by unfold radius; positivity
  have a : δ j+err j ≤ (u j)^4/16 := by
    rw [δ,h]
    linarith [pow_le_pow_of_le_one p.le (small j) (show 4≤6 by decide),
      pow_le_pow_of_le_one p.le (small j) (show 4≤8 by decide),pow_nonneg p.le 4]
  apply a.trans; rw [le_div_iff₀ (by positivity),radius]
  nlinarith [pow_le_pow_of_le_one p.le (small j) (show 4≤6 by decide),pow_nonneg p.le 4]

theorem radius_gt (j : ℕ) : 1<radius j := by
  have := up j; unfold radius; exact lt_add_of_pos_right _ (by positivity)

theorem radius_power (j d : ℕ) : radius j^d ≤ 2^(k d j+1) := by
  have t : ((16:ℕ)^j:ℝ)*(u j)^2 = 1 := by
    push_cast; rw [u,← pow_mul,mul_comm j,pow_mul,← mul_pow]; norm_num
  have a : 1/2 ≤ (1-(u j)^2/2)^(16^j:ℕ) := by
    rw [sub_eq_add_neg]; apply le_trans _ (one_add_mul_le_pow _ _)
    · push_cast at t ⊢; linarith
    · nlinarith [small j,up j]
  have p : radius j^(16^j:ℕ) ≤ 2 := by
    have q : 0≤1-(u j)^2/2 := by nlinarith [small j,up j]
    have h := pow_le_one₀ (mul_nonneg (by linarith [radius_gt j] : 0≤radius j) q)
      (show radius j*(1-(u j)^2/2)≤1 by unfold radius; nlinarith [sq_nonneg ((u j)^2)]) (n:=16^j)
    rw [mul_pow] at h
    linarith [mul_le_mul_of_nonneg_left a (pow_nonneg (show 0≤radius j by linarith [radius_gt j]) (16^j))]
  apply (pow_le_pow_right₀ (radius_gt j).le (Nat.lt_mul_div_succ d (by positivity : 0<16^j)).le).trans
  rw [pow_mul]; exact pow_le_pow_left₀ (pow_nonneg (by linarith [radius_gt j]) _) p _

theorem drop_error (j d : ℕ) (b : ℝ) (p : 0≤b) :
    b*2^(k d j+1)*(2/R j)^(k d j+1) ≤ b*u j/256 := by
  rw [mul_assoc,← mul_pow]
  have h : 2*(2/R j)=u j/256 := by rw [R,div_div_eq_mul_div]; ring
  rw [h,mul_div_assoc b]
  apply mul_le_mul_of_nonneg_left _ p
  exact pow_le_of_le_one (by linarith [up j]) (by linarith [small j]) (by omega)

theorem error_step (j : ℕ) (b : ℝ) (p : 0≤b) :
    b*u j/256+b*(1+4/R j)*((1-u j)/32) ≤ b*((1-u (j+1))/32) := by
  rw [R,us,show 4/(1024/u j)=u j/256 by rw [div_div_eq_mul_div]; ring]
  nlinarith [mul_nonneg p (sq_nonneg (u j)),mul_nonneg p (up j).le]

theorem charge (d j m : ℕ) : k d j*(m*4^(j+1))+8*m*(d/4^(j+1)) ≤ 8*m*(d/4^j) := by
  have p : k d j*4^j ≤ d/4^j := by
    rw [Nat.le_div_iff_mul_le (by positivity),Nat.mul_assoc,← mul_pow]; exact Nat.div_mul_le_self d (16^j)
  have q : d/4^(j+1)*4≤d/4^j := by rw [pow_succ,← Nat.div_div_eq_div_mul]; exact Nat.div_mul_le_self ..
  calc
    _ = m*(4*(k d j*4^j)+2*(d/4^(j+1)*4)) := by rw [pow_succ]; ring
    _ ≤ m*(8*(d/4^j)) := Nat.mul_le_mul_left m (by omega)
    _ = _ := by ring

def Near (F : Field Ω I) (A : ℕ → I → Ω → ℝ) (d j : ℕ) (b : ℝ) :=
  ∀ i<j,∀ z w,(∀ t,‖w t-(A i t z:ℂ)‖≤δ i-δ j) → ‖F z w‖≤b*2^(k d i+1)

theorem shift {A : ℕ → I → Ω → ℝ} {j : ℕ}
    (h : ∀ i t z,|A (i+1) t z-A i t z| ≤ 2*err i)
    (t : I) (z : Ω) (s : ℂ) (r : ‖s‖≤R j) :
    ‖((A (j+1) t z-A j t z:ℝ):ℂ)*s‖ ≤ δ j-δ (j+1) := by
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,mul_comm]
  exact (mul_le_mul r (h ..) (abs_nonneg _) ((norm_nonneg _).trans r)).trans (space j)

set_option maxHeartbeats 800000 in
theorem reduce (A : ℕ → I → Ω → ℝ) (D : ∀ i t,Deg x (m*4^i) (A i t))
    (h : ∀ i t z,|A (i+1) t z-A i t z| ≤ 2*err i)
    (f : Form x d c F) (j : ℕ) (b : ℝ) (p : 0≤b) (q : Near F A d j b) :
    ∃ l : ℕ,∃ P, Deg x l P ∧ l+8*m*(d/4^j)≤c+d*m+8*m*d ∧
      ∀ z,‖F z (fun t => A j t z)-(P z:ℂ)‖≤b*((1-u j)/32) := by
  induction j generalizing c F b with
  | zero =>
    obtain ⟨P,e,g⟩ := f.apply_real (m:=m) (A 0) (fun t => by simpa using D 0 t)
    exact ⟨_,P,e,by simp,fun z => by simp [g,u]⟩
  | succ j ih =>
    let y := fun t z => A (j+1) t z-A j t z
    have dy (t : I) : Deg x (m*4^(j+1)) (y t) :=
      (D _ _).sub ((D _ _).mono (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega))))
    have l := f.truncate y dy (k d j)
    have rp : 0<R j := by linarith [large j]
    have pq : Near (cut F y (k d j)) A d j (b*(1+4/R j)) := by
      intro i hi z w g; rw [cut,mul_right_comm b]
      apply Disk.sum_bound _ (large j) (by positivity); intro s r
      rw [(f.line_poly ..).eval]; apply q i (by omega); intro t
      rw [add_sub_right_comm]; apply (norm_add_le ..).trans
      linarith [g t,shift h t z s r]
    obtain ⟨l',P,e,g,v⟩ := ih l _ (by positivity) pq
    refine ⟨l',P,e,by have := charge d j m; omega,fun z => ?_⟩
    let w := fun t => (A j t z:ℂ)
    have e₁ := f.line_poly y z w
    have e₂ : ∀ s : ℂ,‖s‖≤R j → ‖(series (line F y z w)).eval s‖≤b*2^(k d j+1) := by
      intro s r; rw [e₁.eval]; apply q j (by omega); intro t
      rw [add_sub_cancel_left]; exact shift h t z s r
    have e₃ : (series (line F y z w)).eval 1=F z (fun t => A (j+1) t z) := by
      rw [e₁.eval,line]; congr 1; funext t; simp [w,y]
    have r := (Disk.tail (k d j+1) (by linarith [large j] : 1≤R j) e₂).trans (drop_error j d b p)
    rw [e₃] at r
    exact (norm_sub_le_norm_sub_add_norm_sub _ (cut F y (k d j) z w) _).trans
      ((add_le_add r (v z)).trans (error_step j b p))

theorem smooth (f : Form x d 0 F)
    (unit : ∀ z,∀ y : I → ℝ,(∀ i,|y i|≤1) → ‖F z (fun i => y i)‖≤1)
    (A : ℕ → I → Ω → ℝ) (D : ∀ i t,Deg x (m*4^i) (A i t))
    (H : I → Ω → ℝ) (v : ∀ t z, |H t z|≤1)
    (h : ∀ i t z,|A i t z-H t z| ≤ err i) :
    ∃ P, Deg x (9*d*m) P ∧ ∀ z,‖F z (fun t => H t z)-(P z:ℂ)‖≤1/32 := by
  have e (i : ℕ) (t : I) (z : Ω) : |A (i+1) t z-A i t z| ≤ 2*err i := by
    rw [abs_le]; have a := abs_le.mp (h i t z); have b := abs_le.mp (h (i+1) t z)
    constructor <;> linarith [err_step i]
  have g (j : ℕ) (z : Ω) (w : I → ℂ) (q : ∀ t,‖w t-(A j t z:ℂ)‖≤δ j) :
      ‖F z w‖≤2^(k d j+1) := by
    apply le_trans _ (radius_power j d)
    apply Ellipse.growth f z (unit z) _ (radius_gt j) w (fun t => H t z) (fun t => v t z)
    intro t; apply le_trans _ (tube j)
    apply (norm_sub_le_norm_sub_add_norm_sub _ (A j t z:ℂ) _).trans
    exact add_le_add (q t) (by rw [← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]; exact h ..)
  have l : Near F A d d 1 := by
    intro j _ z w q; rw [one_mul]; apply g j z w
    exact fun t => (q t).trans (sub_le_self _ (by unfold δ; positivity))
  obtain ⟨r,P,t,b,q⟩ := reduce A D e f d 1 zero_le_one l
  refine ⟨P,t.mono (((Nat.le_add_right ..).trans b).trans_eq (by ring)),fun z => ?_⟩
  let w := fun i => (A d i z:ℂ)
  let y := fun i z => H i z-A d i z
  have c := f.line_poly y z w
  have t0 : ∀ s : ℂ,‖s‖≤R d → ‖(series (line F y z w)).eval s‖≤1*2^(k d d+1) := by
    intro s a; rw [one_mul,c.eval]; apply g d z
    intro i; dsimp only [w,y]; rw [add_sub_cancel_left,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_sub_comm,mul_comm]
    apply le_trans _ ((space d).trans (sub_le_self _ (by unfold δ; positivity)))
    exact mul_le_mul a (by linarith [h d i z,err_pos d]) (abs_nonneg _) ((norm_nonneg _).trans a)
  have r' := (Disk.tail _ (by linarith [large d] : 1≤R d) t0).trans (drop_error d d 1 zero_le_one)
  have j0 : k d d=0 := Nat.div_eq_of_lt (Nat.lt_pow_self (by decide : 1<16))
  rw [j0,partial_succ,c.eval,c.eval] at r'
  have e₁ : line F y z w 1=F z (fun t => H t z) := by
    rw [line]; congr 1; funext i; simp [w,y]
  have e₀ : line F y z w 0=F z w := by simp [line]
  simp only [e₁,e₀,partialSum,range_zero,sum_empty,add_zero] at r'
  apply (norm_sub_le_norm_sub_add_norm_sub _ (F z w) _).trans
  apply (add_le_add r' (q z)).trans
  linarith [up d]

#print axioms smooth
#print axioms reduce
end
end PartialComposition.Smooth
