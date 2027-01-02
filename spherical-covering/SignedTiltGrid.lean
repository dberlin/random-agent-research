module

public import SignedTilt
public import SignedRegularShape
public import FixedBox

@[expose] public section
namespace SphericalCovering.SignedTiltGrid
open Real Set Finset SignedTilt SignedLoss SignedCoupling SignedScore

/-! # Uniform radial certificate for case B

The third Mills barrier bounds the angle at the root from below. This
allows one auxiliary box, even when `K/n` exceeds `.30`. A rational
majorant of the four corners eliminates every square root from the
1600-cell computation. Only natural numbers are reduced by the kernel. -/

def scale : ℕ := FixedBox.S.toNat

def corner (j a b e f : ℕ) : ℕ :=
  let p := j*a*f
  let q := 3*(a*e+b*f)
  ((p-q)^2+(q-p)^2)*scale/(3*b*f)^2+1

def cost (j i : ℕ) : ℕ :=
  let z := i+1
  let a := 30*i
  let b := 2400+z
  let e := (10000+z)*z
  let f := 1600000
  let g := 99*a
  let h := 200*b
  max (max (corner j a b e f) (corner j z 80 e f))
      (max (corner j a b g h) (corner j z 80 g h))

def total (j i : ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => cost j i + (9878*total j (i+1) k/10000+1)

set_option maxRecDepth 20000 in
private theorem tested : 123*total 5 0 1600 ≤ 19390*scale ∧ 123*total 6 0 1600 ≤ 19390*scale := by
  decide +kernel

noncomputable section

variable {n t K a x z : ℝ} {p : Band} {i j : ℕ}

lemma scale_pos : 0 < (scale:ℝ) := by norm_num [scale,FixedBox.S]

private lemma ceil (a : ℕ) {b : ℕ} (hb : 0 < b) :
    (a:ℝ)/b ≤ ((a/b+1:ℕ):ℝ) := by
  rw [div_le_iff₀ (by exact_mod_cast hb : (0:ℝ) < b)]
  exact_mod_cast ((Nat.div_lt_iff_lt_mul hb).mp (Nat.lt_succ_self (a/b))).le

private lemma distance (p q : ℕ) : (↑((p-q)^2+(q-p)^2:ℕ):ℝ) = ((p:ℝ)-q)^2 := by
  rcases le_total p q with he|he
  · rw [Nat.sub_eq_zero_of_le he,zero_pow (by decide : 2 ≠ 0),zero_add,Nat.cast_pow,
      Nat.cast_sub he,sub_sq_comm]
  rw [Nat.sub_eq_zero_of_le he,zero_pow (by decide : 2 ≠ 0),add_zero,Nat.cast_pow,Nat.cast_sub he]

lemma corner_bound (j a b e f : ℕ) (hb : 0 < b) (hf : 0 < f) :
    ((a:ℝ)/b*(j/3-e/(f:ℝ))-1)^2 ≤ (corner j a b e f:ℝ)/scale := by
  have hp := scale_pos
  let p := j*a*f
  let q := 3*(a*e+b*f)
  have h := ceil (((p-q)^2+(q-p)^2)*scale) (by positivity : 0 < (3*b*f)^2)
  rw [le_div_iff₀ hp]
  refine le_trans ?_ h
  rw [Nat.cast_mul,distance]
  unfold p q
  push_cast
  field_simp
  exact le_of_eq (by ring)

lemma cost_bound (j i : ℕ) :
    let z := (i:ℝ)+1
    let A := 30*i/(2400+z)
    let B := z/80
    let L := j/3-(10000+z)*z/1600000
    let U := j/3-99*A/200
    rectangle A B L U ≤ (cost j i:ℝ)/scale := by
  let Z := i+1
  let a := 30*i
  let b := 2400+Z
  let e := (10000+Z)*Z
  have h₁ := corner_bound j a b e 1600000 (by unfold b;omega) (by decide)
  have h₂ := corner_bound j Z 80 e 1600000 (by decide) (by decide)
  have h₃ := corner_bound j a b (99*a) (200*b) (by unfold b;omega) (by unfold b;omega)
  have h₄ := corner_bound j Z 80 (99*a) (200*b) (by decide) (by unfold b;omega)
  have he : (↑(99*a:ℕ):ℝ)/(↑(200*b:ℕ):ℝ) = 99*((a:ℝ)/b)/200 := by push_cast;ring
  rw [he] at h₃ h₄
  have hs := scale_pos
  dsimp only [rectangle,cost]
  simp only [Nat.cast_max]
  dsimp only [a,b,e,Z] at h₁ h₂ h₃ h₄
  push_cast at h₁ h₂ h₃ h₄
  exact max_le_max (max_le_max h₁ h₂) (max_le_max h₃ h₄) |>.trans_eq (by
    simp only [max_div_div_right hs.le])

lemma v_bound (hz : z ∈ Icc (0:ℝ) 40) :
    (1/(1+√(1-z/200)))^2 ≤ 1/4+z/1000 := by
  have h : 1-3*z/1000 ≤ √(1-z/200) := by
    apply le_sqrt_of_sq_le
    nlinarith only [hz.1,mul_nonneg hz.1 (sub_nonneg.mpr hz.2)]
  have hu : 1/(1+√(1-z/200)) ≤ 1/2+z/1200 := by
    rw [div_le_iff₀ (by positivity)]
    have he := mul_le_mul_of_nonneg_left h (by linarith only [hz.1] : 0 ≤ 1/2+z/1200)
    linarith only [he,hz.1,mul_nonneg hz.1 (sub_nonneg.mpr hz.2)]
  linarith only [pow_le_pow_left₀ (by positivity) hu 2,hz.1,mul_nonneg hz.1 (sub_nonneg.mpr hz.2)]

lemma cell_bound (j i : ℕ) (hi : i < 1600) :
    cell 0 (1/15) 1 (j/3) (i/40) ((i+1)/40) ≤ (cost j i:ℝ)/scale := by
  let x := (i:ℝ)/40
  let z := ((i:ℝ)+1)/40
  let v := 1/(1+√(1-z/200))
  let J := 1/(1+√(1+(1/15)*z))
  have hx : 0 ≤ x := by unfold x;positivity
  have hz : z ∈ Icc (0:ℝ) 40 := by
    have he : (i:ℝ)+1 ≤ 1600 := by exact_mod_cast hi
    unfold z;exact ⟨by positivity,by linarith⟩
  have hxz : x ≤ z := by unfold x z;linarith
  have hJ : 0 ≤ J := by unfold J;positivity
  have h₁ : 1/(2+z/30) ≤ J := by
    apply one_div_le_one_div_of_le (by positivity)
    have he : √(1+(1/15)*z) ≤ 1+z/30 := sqrt_le_iff.mpr
      ⟨by linarith only [hz.1],by nlinarith only [sq_nonneg z]⟩
    linarith only [he]
  have h₂ : J ≤ 1/2 := by
    apply one_div_le_one_div_of_le (by norm_num)
    have he : 1 ≤ √(1+(1/15)*z) := le_sqrt_of_sq_le (by linarith only [hz.1])
    linarith only [he]
  have h₃ : 0.99*J/2 ≤ v^2 := by
    have hv : 1/2 ≤ v := one_div_le_one_div_of_le (by positivity)
      (by have he : √(1-z/200) ≤ 1 := sqrt_le_iff.mpr ⟨zero_le_one,by linarith only [hz.1]⟩
          linarith only [he])
    linarith only [pow_le_pow_left₀ (by norm_num) hv 2,h₂]
  have ha : 30*i/(2400+((i:ℝ)+1)) ≤ J*x := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right h₁ hx)
    unfold x z;field_simp;exact le_of_eq (by ring)
  have hb : J*x ≤ ((i:ℝ)+1)/80 := (mul_le_mul h₂ hxz hx (by norm_num)).trans_eq (by unfold z;ring)
  have hl : j/3-(10000+((i:ℝ)+1))*((i:ℝ)+1)/1600000 ≤ j/3-v^2*z := by
    apply sub_le_sub_left
    exact (mul_le_mul_of_nonneg_right (v_bound hz) hz.1).trans_eq (by unfold z;ring)
  have hm : j/3-v^2*z ≤ j/3-0.99*J/2*x := sub_le_sub_left (mul_le_mul h₃ hxz hx (sq_nonneg _)) _
  have hu : j/3-0.99*J/2*x ≤ j/3-99*(30*i/(2400+((i:ℝ)+1)))/200 := by linarith only [ha]
  apply le_trans _ (cost_bound j i)
  simp only [cell,max_self,zero_mul,add_zero,sqrt_one,sub_self,zero_add,one_mul]
  have hid : 1/(1+1:ℝ)*z = ((i:ℝ)+1)/80 := by unfold z;ring
  rw [hid]
  change rectangle (J*x) _ (j/3-v*v*z) (j/3-0.99*J/2*x) ≤ _
  rw [← sq]
  unfold rectangle
  exact max_le (max_le (rectangle_bound ⟨ha,hb⟩ ⟨hl,hm.trans hu⟩)
    (rectangle_bound ⟨ha.trans hb,le_rfl⟩ ⟨hl,hm.trans hu⟩))
    (max_le (rectangle_bound ⟨ha,hb⟩ ⟨hl.trans hm,hu⟩)
      (rectangle_bound ⟨ha.trans hb,le_rfl⟩ ⟨hl.trans hm,hu⟩))

private lemma q_bounds : 0 ≤ exp (-0.492/40) ∧ exp (-0.492/40) ≤ 0.9878 ∧
    0 ≤ 1-exp (-0.492/40) ∧ 1-exp (-0.492/40) ≤ 0.0123 := by
  refine ⟨(exp_pos _).le,?_,sub_nonneg.mpr (exp_le_one_iff.mpr (by norm_num)),?_⟩
  · rw [neg_div,exp_neg,inv_le_comm₀ (by positivity) (by norm_num)]
    exact le_trans (by norm_num [sum_range_succ,Nat.factorial])
      (sum_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 0.492/40) 3)
  · linarith only [add_one_le_exp (-0.492/40)]

private def series (j i k : ℕ) : ℝ :=
  ∑ a ∈ Finset.range k,cell 0 (1/15) 1 (j/3) ((↑(i+a:ℕ):ℝ)/40)
    (((↑(i+a:ℕ):ℝ)+1)/40)*exp (-0.492/40)^a

private theorem series_le (j i k : ℕ) (h : i+k ≤ 1600) : series j i k ≤ (total j i k:ℝ)/scale := by
  induction k generalizing i with
  | zero => simp [series,total]
  | succ k ih =>
    have hq := q_bounds
    have he : series j i (k+1) = series j (i+1) k*exp (-0.492/40)+
        cell 0 (1/15) 1 (j/3) (i/40) ((i+1)/40) := by
      rw [series,series,sum_range_succ',Finset.sum_mul]
      rw [Nat.add_zero,pow_zero,mul_one]
      congr 1
      apply Finset.sum_congr rfl
      intro a _
      rw [show i+(a+1) = i+1+a by omega,pow_succ,mul_assoc]
    have hstep := mul_le_mul (ih (i+1) (by omega)) hq.2.1 hq.1
      (div_nonneg (Nat.cast_nonneg (α := ℝ) _) scale_pos.le)
    rw [he,total,Nat.cast_add,add_div (cost j i:ℝ),add_comm (series j (i+1) k * _)]
    apply add_le_add (cell_bound j i (by omega))
    refine hstep.trans ?_
    have hb := ceil (9878*total j (i+1) k) (by decide : 0 < 10000)
    refine le_trans ?_ (div_le_div_of_nonneg_right hb scale_pos.le)
    rw [Nat.cast_mul]
    norm_num
    exact le_of_eq (by ring)

private theorem grid (j : ℕ) (hj : 123*total j 0 1600 ≤ 19390*scale) :
    Grid 0 (1/15) 1 (j/3) := by
  have he := series_le j 0 1600 le_rfl
  simp only [series,Nat.zero_add] at he
  refine le_trans (mul_le_mul q_bounds.2.2.2 he ?_
    (by norm_num : (0:ℝ) ≤ 0.0123)) ?_
  · apply Finset.sum_nonneg
    intro i _
    exact mul_nonneg (le_max_of_le_left (le_max_of_le_left (sq_nonneg _))) (by positivity)
  · have hb : 123*(total j 0 1600:ℝ) ≤ 19390*scale := by exact_mod_cast hj
    rw [← mul_div_assoc,div_le_iff₀ scale_pos]
    linarith only [hb]

theorem grids : Grid 0 (1/15) 1 (5/3) ∧ Grid 0 (1/15) 1 2 := by
  constructor
  · simpa using grid 5 tested.1
  · convert grid 6 tested.2 using 1
    norm_num

/-! The third Mills barrier implies `θ ≥ 2t²/(3+(1−1/n)t²)`.
This is stronger than the estimate through the regular variance. -/
open SignedTangent

theorem angle (w : Data p n t K a) (hk : 18 ≤ K) :
    5/3 ≤ theta n K t ∧ c n t/t^2 ∈ Icc (0:ℝ) (1/15) := by
  have hn := w.dim
  have hn' : 0 < n := by linarith
  have hm : 0 < n-1 := by linarith
  have hk' : 0 < K := by linarith
  have hc := c_pos w.dim_pos w.threshold
  have ht := w.t_pos
  have hα : (n-1)*a = K-1 := by rw [w.param,mul_div_cancel₀ _ hm.ne']
  have ha : 0 ≤ a := w.range.1
  have h₀ : 17 ≤ n*a := by linarith
  have h₁ : c n t ≤ 1 := sub_le_self _ (by positivity)
  have hid := w.angle_id
  have hs : 15 ≤ t^2 := by
    linarith only [h₀,hid,mul_le_mul w.angle_range.2 h₁ hc.le (by norm_num : (0:ℝ) ≤ 2)]
  have hR : K*t*R n n t = n*a := by
    rw [root_eq w.dim_pos w.threshold w.root,w.param,mul_div_assoc]
  have h₃ := SignedRegularShape.third_barrier hn' w.dim_pos w.threshold
  have he : 2*t^2*c n t ≤ theta n K t*c n t*(3+(1-1/n)*t^2) := by
    apply le_of_mul_le_mul_left _ (show 0 < n^2 by positivity)
    rw [show theta n K t*c n t = n*a-t^2 by linarith only [hid]]
    unfold c
    field_simp
    have h₄ := mul_le_mul_of_nonneg_left h₃ (mul_pos hk' ht).le
    apply le_of_mul_le_mul_left _ hn'
    linear_combination h₄ + (3*n^2+6*(n-1)*n*t^2+(n-1)*(n-3)*t^4)*hR +
      (5*n*t^2+(n-3)*t^4)*n*hα
  have hlow : 5/3 ≤ theta n K t := by
    have h₄ : 2*t^2 ≤ theta n K t*(3+(1-1/n)*t^2) := by
      apply le_of_mul_le_mul_left _ hc
      linarith only [he]
    apply le_of_mul_le_mul_right _ (show 0 < 3+t^2 by positivity)
    linarith only [hs,h₄,mul_nonneg w.angle_range.1 (by positivity : 0 ≤ 1/n*t^2)]
  exact ⟨hlow,div_nonneg hc.le (sq_nonneg _),
    (div_le_iff₀ (by positivity)).mpr (by linarith only [hs,h₁])⟩

theorem test (w : Data p n t K a) (hr : p.r ≤ 1/200) (ht : 4.49 ≤ p.t₂)
    (hk : 18 ≤ K) : Test w 11 2.3 := by
  obtain ⟨hb,he⟩ := angle w hk
  exact Or.inr ⟨rfl,rfl,hr,ht,5/3,0,1/15,1,by norm_num,hb,he,
    sub_nonneg.mp (c_pos w.dim_pos w.threshold).le,le_rfl,grids⟩

end
end SphericalCovering.SignedTiltGrid
