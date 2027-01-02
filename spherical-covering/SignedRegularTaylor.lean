module

public import SignedRegularBoxes
public import FixedBoxSum

@[expose] public section
namespace SphericalCovering.SignedRegularBoxes
open SignedRegularShape SignedProductMoments AngularLoss FixedBox Real

scoped instance (i : ℕ) : OfNat FixedBox i := ⟨FixedBox.nat i⟩
scoped instance : Add FixedBox := ⟨FixedBox.add⟩
scoped instance : Sub FixedBox := ⟨FixedBox.sub⟩
scoped instance : Mul FixedBox := ⟨FixedBox.mul⟩
scoped instance : Div FixedBox := ⟨FixedBox.div⟩

lemma one_mem : (1:FixedBox).Contains 1 := by simpa only [Nat.cast_one] using! nat_at 1
lemma two_mem : (2:FixedBox).Contains 2 := by simpa only [Nat.cast_ofNat] using! nat_at 2
lemma three_mem : (3:FixedBox).Contains 3 := by simpa only [Nat.cast_ofNat] using! nat_at 3
lemma four_mem : (4:FixedBox).Contains 4 := by simpa only [Nat.cast_ofNat] using! nat_at 4
lemma six_mem : (6:FixedBox).Contains 6 := by simpa only [Nat.cast_ofNat] using! nat_at 6
lemma seven_mem : (7:FixedBox).Contains 7 := by simpa only [Nat.cast_ofNat] using! nat_at 7
lemma twelve_mem : (12:FixedBox).Contains 12 := by simpa only [Nat.cast_ofNat] using! nat_at 12

structure Rates where
  g : FixedBox
  x : FixedBox
  y : FixedBox

def rates (b : Window) (s : FixedBox) : Rates :=
  ⟨1 / (2 * offset b.a s * offset b.l.inv s), b.a / offset b.a s, 1 / (b.l+s)⟩

structure Rates.Mem (r : Rates) (p : ℕ) (K v : ℝ) : Prop where
  speed : r.g.Contains (SignedRegularMoments.speed p K v)
  x : r.x.Contains (xRate p K v)
  y : r.y.Contains (yRate p K v)

variable {p : ℕ} {K m v : ℝ} {s : FixedBox} {b : Window}

lemma rates_mem (h : Law p K m) (hb : Mem b p K) (hs : s.Contains v) :
    (rates b s).Mem p K v := by
  have hp := h.hp
  have ha := h.kp
  have hd := h.hd
  have he : (p:ℝ)*regularA (p+1:ℕ) K = K-1 := by
    unfold regularA
    push_cast
    rw [add_sub_cancel_right,mul_div_cancel₀ _ hp.ne']
  have ho := offset_mem hb.reciprocal hs
  have ho' := offset_mem hb.width.inv hs
  have h₁ : 1+v*(w p K)⁻¹ = (K-1+regularD (p+1:ℕ) K*v)/(K-1) := by
    rw [w,inv_div]; field_simp
  have h₂ : 1+v*(K-1)⁻¹ = (K-1+v)/(K-1) := by field_simp
  rw [h₁] at ho
  rw [h₂] at ho'
  refine ⟨?_,?_,?_⟩
  · have hg := one_mem.div ((two_mem.mul ho).mul ho')
    unfold SignedRegularMoments.speed
    dsimp only
    rw [he]
    convert hg using 1
    · rfl
    rw [one_div,mul_inv,mul_inv,inv_div,inv_div,div_eq_mul_inv _ (2:ℝ)]
    ring
  · have hx := hb.reciprocal.div ho
    unfold xRate rate
    dsimp only
    rw [he]
    convert hx using 1
    · rfl
    rw [w,inv_div,div_div_div_cancel_right₀ ha.ne']
    rw [← mul_div_assoc,mul_div_mul_left _ _ (by norm_num : (2:ℝ) ≠ 0)]
  · unfold yRate
    rw [he]
    exact one_mem.div (hb.width.add hs)

def cube (x : FixedBox) := x.sq*x

def Rates.second (r : Rates) := r.g*(r.g+(r.x+r.y))/2

def Rates.third (r : Rates) :=
  let d := r.x+r.y
  r.g*(r.g.sq + 3*r.g*d + d.sq + (r.x.sq+r.y.sq))/(6*r.second)

def Rates.fourth (r : Rates) :=
  let d := r.x+r.y
  let e := r.x.sq+r.y.sq
  r.g*(cube r.g + 6*r.g.sq*d + r.g*(7*d.sq+4*e) + cube d + 3*d*e + 2*(cube r.x+cube r.y))

lemma cube_mem (hx : s.Contains v) : (cube s).Contains (v^3) := by
  rw [pow_succ]; exact hx.sq.mul hx

variable {r : Rates}

lemma Rates.Mem.second (a : r.Mem p K v) : r.second.Contains (Jstar p K v) :=
  (a.speed.mul (a.speed.add (a.x.add a.y))).div two_mem

lemma Rates.Mem.third (a : r.Mem p K v) : r.third.Contains (Astar p K v) := by
  have d := a.x.add a.y
  exact (a.speed.mul (((a.speed.sq.add ((three_mem.mul a.speed).mul d)).add d.sq).add
    (a.x.sq.add a.y.sq))).div (six_mem.mul a.second)

lemma Rates.Mem.fourth (a : r.Mem p K v) : r.fourth.Contains (ratio4 p K v) := by
  have d := a.x.add a.y
  have e := a.x.sq.add a.y.sq
  have h := (cube_mem a.speed).add ((six_mem.mul a.speed.sq).mul d)
  have h' := (h.add (a.speed.mul ((seven_mem.mul d.sq).add (four_mem.mul e)))).add (cube_mem d)
  exact a.speed.mul ((h'.add ((three_mem.mul d).mul e)).add
    (two_mem.mul ((cube_mem a.x).add (cube_mem a.y))))

def panel (b : Window) (s : FixedBox) (i : ℕ) :=
  let l := FixedBox.nat i / 12
  let u := (FixedBox.nat i + 1) / 12
  (rates b ((1-u)*s+u)).fourth * (u/2).exp * ((1-l).sq.sq-(1-u).sq.sq)/24

def remBox (b : Window) (s : FixedBox) := FixedBox.sum 12 (panel b s)

lemma fourth_mem (h : s.Contains v) : s.sq.sq.Contains (v^4) := by
  rw [show v^4 = (v^2)^2 by ring]; exact h.sq.sq

lemma rem_mem (h : Law p K m) (hb : Mem b p K) (hs : s.Contains v) :
    (remBox b s).Contains (remainder p K v) := by
  apply FixedBox.sum_mem
  intro i _
  have hl := (nat_at i).div twelve_mem
  have hu := ((nat_at i).add one_mem).div twelve_mem
  have hv := ((one_mem.sub hu).mul hs).add hu
  have e := (rates_mem h hb hv).fourth.mul (hu.div two_mem).exp
  have c : (24:FixedBox).Contains 24 := by simpa only [Nat.cast_ofNat] using! nat_at 24
  exact (e.mul ((fourth_mem (one_mem.sub hl)).sub (fourth_mem (one_mem.sub hu)))).div c

end SphericalCovering.SignedRegularBoxes
