module

public import ChartFixed

@[expose] public section
namespace SphericalCovering.ChartEarly.Concentration
open ChartConcentration ChartFixed FixedBox Set Real

/-! Point references on the finite41 mesh. The concentration test below
uses integer bounds in trillionths. Only the price and the regular
parameter use one-sided enclosures; the exit data are computed here. -/

structure Cell where
  site : ℕ
  K : ℤ
  price : ℤ
  delta : ℤ
  error : ℤ
  drift : ℤ

noncomputable def val (a : ℤ) : ℝ := a/(S:ℝ)

def le (a b : FixedBox) : Bool := a.ok && b.ok && decide (a.hi ≤ b.lo)

lemma le_sound {a b : FixedBox} {x y : ℝ} (h : le a b = true)
    (hx : a.Contains x) (hy : b.Contains y) : x ≤ y := by
  simp only [le,Bool.and_eq_true,decide_eq_true_eq] at h
  exact (hx h.1.1).2.trans ((div_le_div_of_nonneg_right
    (by exact_mod_cast h.2 : (a.hi:ℝ) ≤ b.lo) S_pos.le).trans (hy h.1.2).1)

/-- Keep the reciprocal price small. Unlike direct division by a small
cap integral this does not lose precision at the upper end of `K`. -/
lemma psi_inv {n : ℕ} (hn : 3 < n) {t : ℝ} (ht : t ∈ Ico (0:ℝ) 1) :
    (exitPsi n t)⁻¹ = √(1-t^2)^(n-1)*exitH (n-1) 0/(2*exitH (n-1) t) := by
  have he := ChartPrimitive.reflect (n-1) 1
  rw [show exitI (n-1) 1 = 0 by rw [exitI,arccos_one,intervalIntegral.integral_same],add_zero] at he
  have hp : 0 < ((n-1:ℕ):ℝ) := by exact_mod_cast (show 0 < n-1 by omega)
  have hx := exitI_pos (n-1) ht.2
  have hz := exitI_pos (n-1) (by norm_num : (0:ℝ) < 1)
  have hd : 0 < 1-t^2 := by nlinarith [ht.1,ht.2]
  have hy := sqrt_pos.mpr hd
  rw [exitPsi,inv_div,he,exitH,exitH,sin_arccos,sin_arccos]
  norm_num
  field_simp

namespace Cell

def c (p : Cell) := ofGrid 2000 p.site
def h (p : Cell) (n : ℕ) := mean (n-1) 2000 p.site
def H (p : Cell) (n : ℕ) := mean n 2000 p.site
def gap (p : Cell) (n : ℕ) := (p.h n).sub p.c

def ell (p : Cell) (n : ℕ) :=
  (p.h n).mul ((nat 1).sub (((((nat n).sub (nat 1)).div (nat n)).mul p.c).div (p.H n)))

def slope (p : Cell) (n : ℕ) :=
  (((nat 1).div (nat n)).sub ((p.H n).mul (p.ell n))).div ((p.H n).mul (p.gap n))

def C (p : Cell) (n : ℕ) :=
  (nat 1).div ((p.gap n).mul ((p.ell n).add ((p.h n).mul (p.slope n))))

def tail (p : Cell) (n : ℕ) :=
  ((ChartFixed.pow (root p.c) (n-1)).mul (mean (n-1) 2000 0)).div ((nat 2).mul (p.h n))

def bound (p : Cell) (n : ℕ) :=
  (((point p.price).mul (p.tail n)).sub (nat n)).add
    ((((nat n).mul (p.C n)).mul (p.h n)).mul (((p.h n).div (point p.K)).sub (p.ell n)))

def shift (p : Cell) (n : ℕ) :=
  ((((point p.delta).div (p.C n)).sqrt.add ((nat n).sqrt.mul (point p.error))).div
    ((nat n).mul (p.ell n))).sq

def pass (p : Cell) (n : ℕ) : Bool :=
  decide (3 < n ∧ p.site < 2000 ∧ 0 < p.K ∧ 0 ≤ p.delta ∧ 0 ≤ p.error) &&
  valid n 2000 p.site && valid n 2000 0 &&
  le ((p.C n).mul (((nat n).add (nat 1)).div (nat n).sq))
    (((nat 2).mul (p.h n)).mul ((nat 1).div (p.gap n))) &&
  le (p.bound n) (point p.delta) &&
  le ((nat 4).mul (point p.delta)) (((p.C n).mul (p.h n).sq).mul (p.slope n)) &&
  le (((p.slope n).mul (point p.delta)).div (p.C n)) (point p.error).sq &&
  le (p.shift n) (point p.drift)

noncomputable def t (p : Cell) : ℝ := p.site/2000

end Cell

private lemma small {n : ℕ} (s : Reference n) (hk : s.k = 0) {d : ℝ}
    (hd : 0 ≤ d) (hs : 4*d ≤ s.Q) :
    s.eta d < 1 ∧ s.fSq d/s.Q+s.eta d ≤ 1 ∧ s.fSq d ≤ 2*d := by
  have hQ := s.Q_pos
  have he : s.eta d ≤ 1/2 := by
    rw [Reference.eta,hk,zero_add,div_le_iff₀ s.hpos,sqrt_le_iff,div_le_iff₀
      (mul_pos s.Cpos s.bpos)]
    unfold Reference.Q at hs
    exact ⟨by have := s.hpos; positivity,by linarith only [hs]⟩
  have hw : s.step d (s.step d (s.eta d)) ≤ 1/2 :=
    (min_le_left _ _).trans ((min_le_left _ _).trans he)
  have hf : s.fSq d ≤ 2*d := by
    rw [Reference.fSq,div_le_iff₀ (by linarith : 0 < 1-s.step d (s.step d (s.eta d)))]
    linarith only [mul_le_mul_of_nonneg_right hw hd]
  have hb : s.fSq d/s.Q ≤ 1/2 := (div_le_iff₀ hQ).mpr (by linarith only [hs,hf])
  exact ⟨by linarith,by linarith,hf⟩

variable {n : ℕ} {r : ℝ} {p : Cell}

/-- The one external numerical comparison is on the regular price. The
true exit moments, reference test, concentration, mean-only improvement
and displacement are all obtained from `pass`. -/
theorem initial (a : p.pass n = true) (hl : val p.K ≤ capParameter n r)
    (hu : regularPrice n (capParameter n r) ≤ val p.price) :
    ∃ z : Initial n r, z.t = p.t ∧ z.Δ = val p.delta ∧ z.e = val p.error ∧
      z.ref.fSq z.Δ ≤ 2*val p.delta ∧ z.gap ≤ val p.drift := by
  simp only [Cell.pass,Bool.and_eq_true,decide_eq_true_eq] at a
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hn,ht,hK,hd,he⟩,hv⟩,hz⟩,hc⟩,hb⟩,hq⟩,hm⟩,hg⟩ := a
  have hK' : 0 < val p.K := div_pos (by exact_mod_cast hK) S_pos
  have hd' : 0 ≤ val p.delta := div_nonneg (by exact_mod_cast hd) S_pos.le
  have he' : 0 ≤ val p.error := div_nonneg (by exact_mod_cast he) S_pos.le
  have ht' : p.t ∈ Ico (0:ℝ) 1 := by
    unfold Cell.t
    exact ⟨by positivity,(div_lt_one (by norm_num)).mpr (by exact_mod_cast ht)⟩
  have hi : p.t ∈ Ioo (-1:ℝ) 1 := ⟨by linarith [ht'.1],ht'.2⟩
  have hh : (p.h n).Contains (exitH (n-1) p.t) := by
    have h := (ChartFixed.pair hv).1
    norm_num only [Int.cast_natCast,Nat.cast_ofNat] at h
    exact fun _ => h.mean hi
  have hH : (p.H n).Contains (exitH n p.t) := by
    have h := (ChartFixed.pair hv).2
    norm_num only [Int.cast_natCast,Nat.cast_ofNat] at h
    exact fun _ => h.mean hi
  have h₀ : (mean (n-1) 2000 0).Contains (exitH (n-1) 0) := by
    have h := (ChartFixed.pair hz).1
    norm_num at h
    exact fun _ => h.mean (by norm_num)
  have hsite : p.c.Contains p.t := by
    simpa only [Cell.c,Cell.t,Int.cast_natCast,Nat.cast_ofNat] using grid_at 2000 p.site
  have hgap := hh.sub hsite
  have hell : (p.ell n).Contains (exitEll n p.t) :=
    hh.mul (one.sub (((((nat_at n).sub one).div (nat_at n)).mul hsite).div hH))
  have hs : (p.slope n).Contains (exitSlope n p.t) :=
    ((one.div (nat_at n)).sub (hH.mul hell)).div (hH.mul hgap)
  have hC : (p.C n).Contains (multiplier n p.t) := one.div (hgap.mul (hell.add (hh.mul hs)))
  have hp : (p.tail n).Contains ((exitPsi n p.t)⁻¹) := by
    rw [psi_inv hn ht']
    exact ((pow_at (one.sub hsite.sq).sqrt _).mul h₀).div (two.mul hh)
  have test : multiplier n p.t*((n+1:ℝ)/(n:ℝ)^2) ≤
      2*exitH (n-1) p.t*(1/(exitH (n-1) p.t-p.t)+2*0*exitH (n-1) p.t) := by
    rw [mul_zero,zero_mul,add_zero]
    exact le_sound hc (hC.mul (((nat_at n).add one).div (nat_at n).sq)) ((two.mul hh).mul (one.div hgap))
  let s := referenceAt (by omega : 3 ≤ n) ht' le_rfl test
  have hq' : 4*val p.delta ≤ s.Q := by
    have h := le_sound hq ((nat_at 4).mul (point_at p.delta)) ((hC.mul hh.sq).mul hs)
    rw [Nat.cast_ofNat] at h
    exact h
  obtain ⟨hη,hcost,hf⟩ := small s rfl hd' hq'
  have hbudget : s.budget (capParameter n r) ≤ val p.delta := by
    have h := le_sound hb (((point_at p.price).mul hp).sub (nat_at n) |>.add
      ((((nat_at n).mul hC).mul hh).mul ((hh.div (point_at p.K)).sub hell))) (point_at p.delta)
    unfold Reference.budget
    rw [div_eq_mul_inv]
    refine le_trans (add_le_add (sub_le_sub (mul_le_mul_of_nonneg_right hu (inv_nonneg.mpr s.ψpos.le))
      le_rfl) (mul_le_mul_of_nonneg_left (sub_le_sub (div_le_div_of_nonneg_left s.hpos.le hK' hl) le_rfl)
        (mul_nonneg (mul_nonneg (Nat.cast_nonneg n) s.Cpos.le) s.hpos.le))) h
  have herr : s.b*val p.delta/s.C ≤ val p.error^2 :=
    le_sound hm ((hs.mul (point_at p.delta)).div hC) (point_at p.error).sq
  refine ⟨⟨hn,p.t,0,ht',le_rfl,test,fun _ hc _ => ChartExitGrid.curve_zero hn hi hc,
    val p.delta,val p.error,he',hbudget,hη,Or.inl ⟨hcost,herr⟩⟩,rfl,rfl,rfl,hf,?_⟩
  rw [Initial.gap,displacement,add_zero,one_pow,sub_self,mul_zero,add_zero]
  exact le_sound hg ((((point_at p.delta).div hC).sqrt.add
    ((nat_at n).sqrt.mul (point_at p.error))).div ((nat_at n).mul hell)).sq (point_at p.drift)

/-- The first full `1/32000` cell starting at `K = 2401/400`, shortened
in the `K` coordinate to `1/800`. The reference is on the `1/2000` mesh. -/
def join41 : Cell := ⟨617,2401*S/400,17557*S/10,150000000000,11000000000,1700000000⟩

set_option maxRecDepth 20000 in
theorem join41_pass : join41.pass 41 = true := by decide +kernel

end SphericalCovering.ChartEarly.Concentration
