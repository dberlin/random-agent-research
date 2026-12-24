module

public import RandomMarks
public import OneLayer

@[expose] public section
namespace GeodesicConsensus.Moments
open Finset Real
open scoped Classical
noncomputable section

variable {I : Type} [Fintype I] [DecidableEq I] {r s : ℕ} {p : ℝ}

def lp (f : Word I → Bool) (w : ℕ) (p : ℝ) :=
  (layerMean w fun x => (deficit f x : ℝ) ^ p) ^ (1/p)

def scale (r : ℕ) (p : ℝ) : ℝ := min (r:ℝ) (√(p*r))

private lemma root {a : ℝ} (ha : 0 ≤ a) (hp : 0 < p) : (a ^ p) ^ (1/p) = a := by
  rw [← rpow_mul ha,mul_one_div_cancel hp.ne',rpow_one]

private lemma opposite (f : Word I → Bool) (size : Fintype.card I = 2*r+s) (p : ℝ) :
    lp f (r+s) p = lp f r p := by
  obtain ⟨x,hx⟩ := layer_nonempty (J := I) (w := r) (by omega)
  have wt := mem_layer.mp hx
  have other : ones (antipode x) = r+s := by have := ones_opposite x; omega
  let g := fun y => (deficit f y : ℝ)^p
  have eq : orbitSum g (antipode x) = orbitSum g x := by
    refine sum_congr rfl fun σ _ => ?_
    change (deficit f (antipode (x ∘ σ)) : ℝ)^p = _
    rw [deficit_opposite]
  rw [orbit_identity g other,orbit_identity g wt] at eq
  exact congrArg (fun z : ℝ => z ^ (1/p)) (mul_left_cancel₀ (by positivity) eq)

private lemma tilt {N R : ℝ} (large : 2048 ≤ N) (hr : 0 ≤ R) (le : R ≤ N) (hp : 1 ≤ p) :
    ∃ t : ℝ, 0 < t ∧ t ≤ 1 ∧ 8 ≤ N*t^2 ∧ N*t^2 ≤ 8*p ∧
      48 ≤ N*t ∧ min R (√(p*R)) ≤ N*t := by
  let a := min N (8*p)
  have lo : 8 ≤ a := le_min (by linarith) (by linarith)
  have hi : a ≤ N := min_le_left _ _
  have pos : 0 < N := by linarith
  have pa : 0 < a := by linarith
  let t := √(a/N)
  have tp : 0 < t := by unfold t; positivity
  have eq : N*t^2 = a := by unfold t; rw [sq_sqrt (by positivity),mul_div_cancel₀ _ pos.ne']
  have square : (N*t)^2 = N*a := by rw [← eq]; ring
  refine ⟨t,tp,?_,lo.trans eq.ge,eq.le.trans (min_le_right _ _),?_,?_⟩
  · have h : a/N ≤ 1 := (div_le_one pos).mpr hi
    exact (sqrt_le_sqrt h).trans_eq (sqrt_one)
  · nlinarith [mul_le_mul large lo (by norm_num) pos.le,mul_pos pos tp]
  · by_cases h : N ≤ 8*p
    · rw [show a = N from min_eq_left h] at square
      exact (min_le_left _ _).trans (by nlinarith [mul_pos pos tp])
    · rw [show a = 8*p from min_eq_right (le_of_not_ge h)] at square
      refine (min_le_right _ _).trans ((sqrt_le_iff).mpr ⟨by positivity,?_⟩)
      rw [square]; nlinarith

/-- The table is chosen once for both layers and all starts, after p is fixed. -/
theorem lower (size : Fintype.card I = 2*r+s) (hs : s ≤ 1) (hr : 1024 ≤ r) (hp : 1 ≤ p) :
    ∃ f : Word I → Bool, Band f r s ∧ ∀ w, r ≤ w → w ≤ r+s →
      exp (-16) * (scale r p / 32) ≤ lp f w p := by
  have pp : 0 < p := by linarith
  obtain ⟨t,ht,cap,room,cost,big,reach⟩ := tilt (N := Fintype.card I) (R := r)
    (by exact_mod_cast (show 2048 ≤ Fintype.card I by omega)) (by positivity)
    (by exact_mod_cast (show r ≤ Fintype.card I by omega)) hp
  obtain ⟨J,tail⟩ := MarkedParity.witness (I := I) (r := r) (by omega) ht cap room
  let f := MarkedParity.table J r
  let a := scale r p / 32
  have ha : 0 ≤ a := by unfold a scale; positivity
  have h : (exp (-16)*a)^p ≤ layerMean r (fun x => (deficit f x : ℝ)^p) := by
    rw [mul_rpow (exp_pos _).le ha,← exp_mul]
    have prob := (exp_le_exp.mpr (show -16*p ≤ -2*(Fintype.card I*t^2) by linarith)).trans tail
    refine (mul_le_mul_of_nonneg_right prob (rpow_nonneg ha p)).trans ?_
    unfold layerMean
    rw [div_mul_eq_mul_div, sum_mul]
    refine div_le_div_of_nonneg_right (sum_le_sum fun x _ => ?_) (by positivity)
    change (if Fintype.card I*t/8 ≤ 2*(deficit f x : ℝ)+3 then (1:ℝ) else 0) * _ ≤ _
    split
    · rw [one_mul]; apply rpow_le_rpow ha _ pp.le
      unfold a scale; linarith
    · rw [zero_mul]; positivity
  have lb := rpow_le_rpow (by positivity) h (show 0 ≤ 1/p by positivity)
  rw [root (by positivity) pp] at lb
  refine ⟨f,MarkedParity.band J r s,fun w hw hw' => ?_⟩
  rcases (show w = r ∨ w = r+s by omega) with h|h
  · subst w; exact lb
  · rw [h,opposite f size]; exact lb

private def charge (r d : ℕ) : ℝ := ((d-2 : ℕ) : ℝ)^2 / (128*((r:ℝ)+1))

private lemma tail (f : Word I → Bool) (band : Band f r s) (size : Fintype.card I = 2*r+s)
    (hs : s ≤ 1) (hr : 0 < r) : layerMean r (fun x => exp (charge r (deficit f x))) ≤ 2 := by
  rcases (show s = 0 ∨ s = 1 by omega) with h|h <;> subst s
  · refine le_trans ?_ (Reference.one_layer band (by omega) hr)
    unfold layerMean charge
    apply div_le_div_of_nonneg_right _ (by positivity)
    refine sum_le_sum fun x _ => exp_le_exp.mpr ?_
    gcongr <;> first | omega | linarith
  · exact Reference.two_layers band size hr false

private lemma point (d : ℕ) (hr : 1 ≤ (r:ℝ)) (hp : 1 ≤ p) :
    (d:ℝ)^p ≤ (32*√(p*r))^p * exp (charge r d) := by
  have pp : 0 < p := by linarith
  let a := 32*√(p*r)
  have a2 : a^2 = 1024*(p*r) := by unfold a; rw [mul_pow,sq_sqrt (by positivity)]; ring
  have ap : 0 < a := by unfold a; positivity
  have big : 4 ≤ a := by nlinarith [mul_le_mul hp hr (by norm_num) pp.le]
  have h : (d:ℝ)/a ≤ charge r d / p + 1 := by
    have nn : 0 ≤ charge r d / p := by unfold charge; positivity
    by_cases small : (d:ℝ) ≤ a
    · linarith [(div_le_one ap).mpr small]
    let b : ℝ := ↑(d-2 : ℕ)
    have hd : (d:ℝ) ≤ 2*b := by
      have : (4:ℝ) ≤ d := by linarith
      have hn : 4 ≤ d := by exact_mod_cast this
      unfold b
      exact_mod_cast (show d ≤ 2*(d-2) by omega)
    have v : 128*((r:ℝ)+1)*p ≤ a^2/4 := by nlinarith
    apply le_trans _ (le_add_of_nonneg_right zero_le_one)
    unfold charge
    rw [div_div,div_le_div_iff₀ ap (by positivity)]
    calc
      _ ≤ (d:ℝ)*(a^2/4) := mul_le_mul_of_nonneg_left v (by positivity)
      _ ≤ (d:ℝ)^2/4*a := by nlinarith [mul_nonneg (mul_nonneg (Nat.cast_nonneg d) ap.le) (sub_nonneg.mpr (le_of_not_ge small))]
      _ ≤ b^2*a := mul_le_mul_of_nonneg_right (by nlinarith) ap.le
  have e := (div_le_iff₀ ap).mp (h.trans (add_one_le_exp _))
  have y := rpow_le_rpow (Nat.cast_nonneg _) e pp.le
  rw [mul_rpow (exp_pos _).le ap.le,← exp_mul,div_mul_cancel₀ _ pp.ne',mul_comm] at y
  exact y

/-- Uniform in the real moment order, including the dimension-scale plateau. -/
theorem upper {f : Word I → Bool} (band : Band f r s) (size : Fintype.card I = 2*r+s)
    (hs : s ≤ 1) (hr : 1 ≤ r) (hp : 1 ≤ p) {w : ℕ} (hw : r ≤ w) (hw' : w ≤ r+s) :
    lp f w p ≤ 64 * scale r p := by
  have pp : 0 < p := by linarith
  have rr : 1 ≤ (r:ℝ) := by exact_mod_cast hr
  have h : layerMean r (fun x => (deficit f x : ℝ)^p) ≤ (64 * scale r p)^p := by
    unfold scale
    by_cases sat : (r:ℝ) ≤ √(p*r)
    · rw [min_eq_left sat]
      have pos : (0:ℝ) < (layer I r).card := Nat.cast_pos.mpr (card_pos.mpr (layer_nonempty (by omega)))
      rw [layerMean,div_le_iff₀ pos,mul_comm,← nsmul_eq_mul,← sum_const]
      refine sum_le_sum fun x _ => rpow_le_rpow (Nat.cast_nonneg _) ?_ pp.le
      exact_mod_cast (show deficit f x ≤ 64*r by unfold deficit; omega)
    rw [min_eq_right (le_of_not_ge sat)]
    let a := 32*√(p*r)
    have nn : 0 ≤ a := by unfold a; positivity
    calc
      _ ≤ a^p * layerMean r (fun x => exp (charge r (deficit f x))) := by
        unfold layerMean; rw [← mul_div_assoc,mul_sum]
        exact div_le_div_of_nonneg_right (sum_le_sum fun x _ => point _ rr hp) (by positivity)
      _ ≤ a^p * 2 := mul_le_mul_of_nonneg_left (tail f band size hs hr) (by positivity)
      _ ≤ a^p * (2:ℝ)^p := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        simpa using rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) hp
      _ = _ := by rw [← mul_rpow nn (by norm_num)]; unfold a; ring_nf
  have nn : 0 ≤ layerMean r (fun x => (deficit f x : ℝ)^p) := by unfold layerMean; positivity
  have ub := rpow_le_rpow nn h (show 0 ≤ 1/p by positivity)
  rw [root (by unfold scale; positivity) pp] at ub
  rcases (show w = r ∨ w = r+s by omega) with e|e
  · subst w; exact ub
  · rw [e,opposite f size]; exact ub

end
end GeodesicConsensus.Moments
