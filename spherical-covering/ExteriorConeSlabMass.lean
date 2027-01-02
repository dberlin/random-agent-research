module

public import ExteriorConeSwept

@[expose] public section
namespace SphericalCovering.AngularLoss.Exterior.C16.Cone.Slab
open Laurent Finset Set

namespace Mass

/-- Use twice the physical polynomial in the symmetric convention of
`Outer.eval`. Only the zero coefficient needs doubling. -/
def rows (t : Table) (k : ℕ) : Band :=
  if k = 0 then t.band 0 + t.band 0 else if k < 32 then t.band k else 0

def twice (k : ℕ) : Band := fun i => if k = 0 ∧ i = 0 then rat 2 1 else 0

def scale (a : Laurent 25 127) (t : ℕ → Band) (k : ℕ) := times a (t k)

def rad (s : Strip) (t : ℕ → Band) (k : ℕ) := radius s (t k)

def adjacent (t : ℕ → Band) (k : ℕ) := t (k+1) + t (if k = 0 then 1 else k-1)

/-- `x = (4 + 11*(2Y))/8` in the normalized physical coordinate Y. -/
def timesX (t : ℕ → Band) := scale (rat 1 2) t + scale (rat 11 8) (adjacent t)

def ap (s : Strip) : ℤ := match s with | .third => 6 | _ => 8

def beta (s : Strip) : ℤ := match s with | .first => 65 | .second => 61 | .third => 55

/-- Clear `1-τ` before taking absolute values. The radius-only correction
uses the same center as the signed Laurent blocks after alignment. -/
def residual (s : Strip) (M V G W : Table) : ℕ → Band :=
  let A := rat (ap s) 1
  let B := rat (beta s) 100
  let base := rows G - scale (rat 101 100) (rows M) - scale B (rad s (rad s (timesX (rows V))))
  scale omt (rows W - (rows M + scale A base)) -
    scale (A*B) (rad s (rad s (rad s twice) - twice))

/-- The bound includes both the conversion from doubled coefficients and
`1/(1-τ) ≤ 41/40`. Multiplication by x raises the physical degree to 32. -/
def error (s : Strip) (M V G W : Table) : ℚ :=
  let p := residual s M V G W
  (charge 11 (p 0) + 2*Z.Bank.total (fun k => charge 11 (p (k+1))) 32) * (41/80)

noncomputable section
variable {s : Strip} {u v : ℂ} {X Y R τ x y z : ℝ} {n m : ℕ} {p q : ℕ → Band}

/-- Inner radii use symmetric bands of degree n; physical modes form a
second symmetric series of degree m. No reality is assumed for the bands. -/
private def At (u v : ℂ) (X Y : ℝ) (n m : ℕ) (p : ℕ → Band) (x : ℝ) : Prop :=
  ∃ c : ℕ → ℂ, (∀ k, Realizes u v X n (p k) (c k)) ∧
    (∀ k, m < k → c k = 0) ∧ (Outer.eval m Y c).re = x

namespace At

private lemma of_table {t : Table} {c : ℕ → ℂ} (h : Decodes u v X t c) (x : ℝ) :
    At u v X ((x-0.5)/2.75) 9 31 (rows t) (2*poly c x) := by
  let a := fun k => if k = 0 then c 0+c 0 else if k < 32 then c k else 0
  refine ⟨a,fun k => ?_,fun k hk => ?_,?_⟩
  · unfold rows a
    split
    · exact (h.eval 0).add (h.eval 0)
    split
    · exact h.eval k
    exact Realizes.zero _ _ _ _
  · simp [a,show k ≠ 0 by omega,show ¬k < 32 by omega]
  · simp only [Outer.eval,poly,Backward.series,Complex.add_re,Complex.re_sum,Complex.mul_re,
      Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero,a,ite_true,Nat.succ_ne_zero,
      ite_false,Hermite.mode_eq,mul_add,two_mul]
    congr 1

private lemma of_twice (u v : ℂ) (X Y : ℝ) (n m : ℕ) : At u v X Y n m twice 2 := by
  refine ⟨fun k => if k = 0 then 2 else 0,fun k => ?_,fun k hk => by simp [show k ≠ 0 by omega],?_⟩
  · by_cases hk : k = 0
    · subst k
      refine ⟨fun i => if i = 0 then 2 else 0,fun i => ?_,
        fun i hi => by simp [show i ≠ 0 by omega],by simp [Outer.eval]⟩
      by_cases hi : i = 0
      · simpa [twice,hi] using (eval_rat (s := 25) (w := 127) u v 2 (b := 1) (by decide))
      · simpa [twice,hi] using (eval_zero (s := 25) (w := 127) u v)
    · simp only [ite_eq_right hk,show twice k = 0 by funext i; simp [twice,hk]]
      exact Realizes.zero _ _ _ _
  · simp [Outer.eval]

private lemma add (hp : At u v X Y n m p y) (hq : At u v X Y n m q z) :
    At u v X Y n m (p+q) (y+z) := by
  obtain ⟨c,hc,ec,rfl⟩ := hp
  obtain ⟨d,hd,ed,rfl⟩ := hq
  refine ⟨fun i => c i+d i,fun i => (hc i).add (hd i),fun i hi => by simp [ec i hi,ed i hi],?_⟩
  rw [← Complex.add_re]
  apply congrArg Complex.re
  simp only [Outer.eval,add_mul,sum_add_distrib]
  ring

private lemma sub (hp : At u v X Y n m p y) (hq : At u v X Y n m q z) :
    At u v X Y n m (p-q) (y-z) := by
  obtain ⟨c,hc,ec,rfl⟩ := hp
  obtain ⟨d,hd,ed,rfl⟩ := hq
  refine ⟨fun i => c i-d i,fun i => (hc i).sub (hd i),fun i hi => by simp [ec i hi,ed i hi],?_⟩
  rw [← Complex.sub_re]
  apply congrArg Complex.re
  simp only [Outer.eval,sub_mul,sum_sub_distrib]
  ring

private lemma scale {a : Laurent 25 127} (hp : At u v X Y n m p y) (ha : Eval u v a (z:ℂ)) :
    At u v X Y n m (Mass.scale a p) (z*y) := by
  obtain ⟨c,hc,ec,rfl⟩ := hp
  refine ⟨fun i => (z:ℂ)*c i,fun i => (hc i).times ha,fun i hi => by simp [ec i hi],?_⟩
  rw [← Complex.re_ofReal_mul]
  apply congrArg Complex.re
  simp only [Outer.eval,mul_assoc,← mul_sum]
  ring

private lemma rad (hp : At u v (xCoord s R) Y n m p y) :
    At u v (xCoord s R) Y (n+1) m (Mass.rad s p) (R*y) := by
  obtain ⟨c,hc,ec,rfl⟩ := hp
  refine ⟨fun i => (R:ℂ)*c i,fun i => (hc i).radius,fun i hi => by simp [ec i hi],?_⟩
  rw [← Complex.re_ofReal_mul]
  apply congrArg Complex.re
  simp only [Outer.eval,mul_assoc,← mul_sum]
  ring

private lemma up (hp : At u v X Y n m p y) : At u v X Y (n+1) m p y := by
  obtain ⟨c,hc,ec,h⟩ := hp
  exact ⟨c,fun i => (hc i).up,ec,h⟩

private lemma pad (hp : At u v X Y n m p y) : At u v X Y n (m+1) p y := by
  obtain ⟨c,hc,ec,rfl⟩ := hp
  refine ⟨c,hc,fun i hi => ec i (by omega),?_⟩
  rw [Outer.eval,Outer.eval,sum_range_succ,ec _ (Nat.lt_succ_self _),zero_mul,add_zero]

private lemma timesX (hp : At u v X ((x-0.5)/2.75) n m p y) :
    At u v X ((x-0.5)/2.75) n (m+1) (Mass.timesX p) (x*y) := by
  let Y := (x-0.5)/2.75
  have hn : At u v X Y n (m+1) (adjacent p) (2*Y*y) := by
    obtain ⟨c,hc,ec,rfl⟩ := hp
    refine ⟨Outer.near c,fun i => (hc _).add (hc _),fun i hi => ?_,?_⟩
    · simp only [Outer.near,ite_eq_right (by omega : i ≠ 0),ec (i+1) (by omega),
        ec (i-1) (by omega),add_zero]
    · rw [Outer.eval_near Y c ec,← Complex.re_ofReal_mul,Complex.ofReal_mul,Complex.ofReal_ofNat]
  have h₁ : Eval u v (rat 1 2 : Laurent 25 127) ((1/2:ℝ):ℂ) := by
    simpa using eval_rat (s := 25) (w := 127) u v 1 (b := 2) (by decide)
  have h₂ : Eval u v (rat 11 8 : Laurent 25 127) ((11/8:ℝ):ℂ) := by
    simpa using eval_rat (s := 25) (w := 127) u v 11 (b := 8) (by decide)
  have h := (hp.pad.scale h₁).add (hn.scale h₂)
  rw [show 1/2*y+11/8*(2*Y*y) = x*y by unfold Y; ring] at h
  exact h

private lemma bound (hp : At u v X Y n m p y) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (hr : |X| ≤ 1) (hy : |Y| ≤ 1) :
    |y| ≤ ((charge n (p 0) + 2*Z.Bank.total (fun k => charge n (p (k+1))) m:ℚ):ℝ) := by
  obtain ⟨c,hc,_,rfl⟩ := hp
  rw [Z.Bank.total_eq]
  push_cast
  exact (Complex.abs_re_le_norm _).trans ((Outer.norm_eval m c hy).trans
    (add_le_add ((hc 0).bound hu hv hr) (mul_le_mul_of_nonneg_left
      (sum_le_sum fun k _ => (hc (k+1)).bound hu hv hr) (by norm_num))))

end At

variable {b : SweepTables} {t : Values}

private lemma realizes (h : Reads b u v (xCoord s R) t) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (he : u+u⁻¹ = 2*((82*τ-1:ℝ):ℂ)) (x : ℝ) :
    At u v (xCoord s R) ((x-0.5)/2.75) 11 32 (residual s b.M b.V b.G b.W)
      ((1-τ)*(2*poly t.W x - (2*poly t.M x + s.b.ap *
        (2*poly t.G x - 1.01*(2*poly t.M x) - s.b.beta*(R*(R*(x*(2*poly t.V x))))))) -
        (s.b.ap*s.b.beta)*(R*(R*(R*2)-2))) := by
  have ha : Eval u v (rat (ap s) 1 : Laurent 25 127) (s.b.ap:ℂ) := by
    have e := eval_rat (s := 25) (w := 127) u v (ap s) (b := 1) (by decide)
    cases s <;> norm_num [ap,Strip.b] at e ⊢ <;> exact e
  have hb : Eval u v (rat (beta s) 100 : Laurent 25 127) (s.b.beta:ℂ) := by
    have e := eval_rat (s := 25) (w := 127) u v (beta s) (b := 100) (by decide)
    cases s <;> norm_num [beta,Strip.b] at e ⊢ <;> exact e
  have hab : Eval u v (rat (ap s) 1 * rat (beta s) 100 : Laurent 25 127)
      ((s.b.ap*s.b.beta:ℝ):ℂ) := by rw [Complex.ofReal_mul]; exact ha.mul hb
  have hh : Eval u v (rat 101 100 : Laurent 25 127) ((1.01:ℝ):ℂ) := by
    norm_num
    simpa using eval_rat (s := 25) (w := 127) u v 101 (b := 100) (by decide)
  have hM := (At.of_table h.M x).pad.up.up
  have hG := (At.of_table h.G x).pad.up.up
  have hW := (At.of_table h.W x).pad.up.up
  have hV := (At.of_table h.V x).timesX.rad.rad
  have hc := At.of_twice u v (xCoord s R) ((x-0.5)/2.75) 8 32
  have base := (hG.sub (hM.scale hh)).sub (hV.scale hb)
  exact ((hW.sub (hM.add (base.scale ha))).scale (eval_omt hu hv he)).sub
    (((hc.rad.rad.sub hc.up.up).rad).scale hab)

end
end Mass

/-- Direct negative-half residual, independent of how M, V and G were
certified. No reciprocal is applied to an approximate series. -/
theorem Reads.W_error {s : Strip} {u v : ℂ} {R τ x : ℝ} {b : SweepTables} {z : Values}
    (h : Reads b u v (xCoord s R) z) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (he : u+u⁻¹ = 2*((82*τ-1:ℝ):ℂ)) (hr : |xCoord s R| ≤ 1)
    (hx : x ∈ Icc (-2.25:ℝ) 3.25) (hτ : τ ∈ Icc (0:ℝ) (1/41))
    (hc : Mass.error s b.M b.V b.G b.W ≤ 0.00001) :
    |poly z.W x - (poly z.M x + s.b.ap*(poly z.G x - 1.01*poly z.M x +
      s.b.beta*(R*((R^2-1)/(1-τ)-R*x*poly z.V x))))| ≤ 0.00001 := by
  have hy : |(x-0.5)/2.75| ≤ 1 := by
    rw [abs_le,le_div_iff₀ (by norm_num : (0:ℝ) < 2.75),div_le_iff₀ (by norm_num : (0:ℝ) < 2.75)]
    constructor <;> linarith only [hx.1,hx.2]
  have hp : 0 < 1-τ := by linarith only [hτ.2]
  have hbound := (Mass.realizes h hu hv he x).bound hu hv hr hy
  have heq : (1-τ)*(2*poly z.W x - (2*poly z.M x + s.b.ap *
        (2*poly z.G x - 1.01*(2*poly z.M x) - s.b.beta*(R*(R*(x*(2*poly z.V x))))))) -
        (s.b.ap*s.b.beta)*(R*(R*(R*2)-2)) =
      2*(1-τ)*(poly z.W x - (poly z.M x + s.b.ap*(poly z.G x - 1.01*poly z.M x +
        s.b.beta*(R*((R^2-1)/(1-τ)-R*x*poly z.V x))))) := by
    field_simp
    ring
  rw [heq,abs_mul,abs_of_pos (by positivity : 0 < 2*(1-τ))] at hbound
  have hc' := (Rat.cast_le (K := ℝ)).mpr hc
  rw [Mass.error] at hc'
  simp only [Rat.cast_mul,Rat.cast_div,Rat.cast_ofNat] at hc'
  norm_num only [Rat.cast_ofScientific] at hc'
  apply le_of_mul_le_mul_left _ (by positivity : 0 < 2*(1-τ))
  refine hbound.trans ?_
  linarith only [hc',hτ.2]

end SphericalCovering.AngularLoss.Exterior.C16.Cone.Slab
