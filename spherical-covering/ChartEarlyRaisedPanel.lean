module

public import ChartEarlyNodes
public import ChartMiddleRegularMass
public import ChartMiddleCoupled

@[expose] public section
namespace SphericalCovering.ChartEarly.RaisedPanel
open Real Set ChartGaussian ChartGaussian.Direct ChartGaussian.Moments ChartGaussian.Dirichlet
open ChartMiddle ChartMiddle.Cost ChartMiddle.Regular

/-! One lower cap parameter supports every raised row in its panel.
The five terminal pairs have zero transverse eigenvalue and share one
radial factor, evaluated here by directed rational square roots. -/

def time (j : ℕ) : ℚ := if j ≤ 16 then (j:ℚ)/32 else ((j:ℚ)-8)/16

def knot (K : ℚ) (j : ℕ) : ℚ × ℚ :=
  if 20 ≤ j then (0,K/41) else
    let μ := (41-K)/40
    ((1-time j)*μ,(1-time j)*(1-μ)+time j*(K/41))

variable {K : ℚ} {j : ℕ}

theorem knot_rank (hj : 20 ≤ j) : knot K j = (0,K/41) := by simp [knot,hj]

theorem knot_pos (hk : 1 < K) (hk' : K < 41) (hj : 1 ≤ j) (hu : j ≤ 19) :
    0 < (knot K j).1 ∧ 0 < (knot K j).2 := by
  have ht : 0 < time j ∧ time j < 1 := by interval_cases j <;> decide +kernel
  have hp : 0 < 1-(41-K)/40 := by linarith
  have hm : 0 < 41-K := by linarith
  have h := sub_pos.mpr ht.2
  have hh := ht.1
  have hx : 0 < K := by linarith
  simp only [knot,ite_eq_right (show ¬20 ≤ j by omega)]
  constructor <;> positivity

def denom (K : ℚ) := (2*(K/41))^49*((24:ℕ).factorial:ℚ)^2

def root (x : ℚ) := Nat.sqrt ⌊x*2^320⌋₊

def rank (K : ℚ) : Box :=
  ⟨(root (piLo/denom K):ℚ)/2^160,((root (piHi/denom K):ℚ)+1)/2^160⟩

def terminal (K : ℚ) (p : Pattern) := scale ((p.map Nat.factorial).prod:ℕ) (rank K)

noncomputable section

def openGrid (K : ℚ) (u : ℝ) : Grid where
  m j := if j = 0 then 1-off 41 u else (knot K j).1
  a j := if j = 0 then off 41 u else (knot K j).2

theorem pair_zero (u : ℝ) :
    ((openGrid K u).m 0,(openGrid K u).a 0) = (1-off 41 u,off 41 u) := by simp [openGrid]

theorem pair_knot (u : ℝ) (hj : 1 ≤ j) :
    ((openGrid K u).m j,(openGrid K u).a j) = ((↑(knot K j).1:ℝ),(↑(knot K j).2:ℝ)) := by
  simp [openGrid,show j ≠ 0 by omega]

private lemma dominated (hk' : (K:ℝ) < 41) (hu : j ≤ 24) :
    Dominated 41 (knot K j).1 (knot K j).2 ((1-node j)*((41-(K:ℝ))/40))
      ((1-node j)*(1-(41-(K:ℝ))/40)+node j*((K:ℝ)/41)) := by
  by_cases he : 20 ≤ j
  · rw [knot_rank he]
    have ht : node j ≤ 1 := by
      rw [node,ite_eq_right (by omega : ¬ j ≤ 16)]
      linarith only [show (j:ℝ) ≤ 24 by exact_mod_cast hu]
    norm_num [Dominated]
    constructor <;> linarith only [mul_nonneg (sub_nonneg.mpr ht) (sub_nonneg.mpr hk'.le)]
  · have ht : (time j:ℝ) = node j := by unfold node time; split <;> norm_num
    simp only [knot,ite_eq_right he,Rat.cast_mul,Rat.cast_sub,Rat.cast_add,Rat.cast_one,ht]
    norm_num [Dominated]

theorem openNodes (K : ℚ) {r u ρ ε : ℝ} (hk : 1 < K) (hK : (K:ℝ) ≤ capParameter 41 r)
    (hu : capParameter 41 r ≤ u) (hun : u < 41) :
    (∀ j ≤ 24, ScalarNode (openGrid K u) 41 u r ε ρ j) ∧ (∀ j ≤ 24, 0 ≤ (openGrid K u).m j) := by
  have hk₁ : (1:ℝ) < K := by exact_mod_cast hk
  have hk' := hK.trans_lt (hu.trans_lt hun)
  have hl : (K:ℝ)/41 ≤ cos r^2 := by norm_num [capParameter] at hK; linarith only [hK]
  have hm : 1-(u-1)/(↑(41:ℕ)-1:ℝ) ≤ (41-(K:ℝ))/40 := by norm_num; linarith only [hu,hK]
  have ha (j : ℕ) (hj : j ≤ 24) : ScalarNode (openGrid K u) 41 u r ε ρ j ∧ 0 ≤ (openGrid K u).m j := by
    by_cases h : j = 0
    · subst j
      refine ⟨⟨?_,?_,1-off 41 u,le_rfl,Or.inl ⟨_,hl,?_⟩⟩,?_⟩
      all_goals norm_num [openGrid,node,off,Dominated]
      all_goals linarith only [hk₁,hK,hu,hun]
    have he : 0 ≤ (openGrid K u).m j ∧ 0 < (openGrid K u).a j := by
      simp only [openGrid,ite_eq_right h]
      rcases le_or_gt 20 j with ht|ht
      · norm_num [knot_rank ht]; linarith only [hk]
      obtain ⟨hx,hy⟩ := knot_pos hk (by exact_mod_cast hk') (by omega : 1 ≤ j) (by omega)
      exact ⟨by exact_mod_cast hx.le,by exact_mod_cast hy⟩
    refine ⟨⟨add_pos_of_nonneg_of_pos he.1 he.2,
      add_pos_of_nonneg_of_pos he.1 (mul_pos (by positivity) he.2),_,hm,Or.inl ⟨_,hl,?_⟩⟩,he.1⟩
    simpa only [openGrid,ite_eq_right h] using dominated hk' hj
  exact ⟨fun j hj => (ha j hj).1,fun j hj => (ha j hj).2⟩

private lemma radial_odd (j : ℕ) (a : ℝ) (ha : 0 < a) :
    radial (2*j+1) a/((2*j).factorial:ℝ) = radial 1 a/((2*a)^j*(j.factorial:ℝ)) := by
  induction j with
  | zero => norm_num
  | succ j ih =>
    rw [show 2*(j+1)+1 = (2*j+1)+2 by omega,radial_succ (by omega) ha,
      show 2*(j+1) = 2*j+1+1 by omega,Nat.factorial_succ,Nat.factorial_succ,
      Nat.factorial_succ,pow_succ]
    rw [div_eq_iff (by positivity)] at ih
    push_cast at ih ⊢
    rw [ih]
    field_simp
    ring

private lemma radial_one {a : ℝ} (ha : 0 < a) : radial 1 a ^ 2 = π/(2*a) := by
  have he (s : ℝ) : -a*s^2/2 = -(a/2)*s^2 := by ring
  simp only [Dirichlet.radial,Nat.sub_self,pow_zero,one_mul,he,integral_gaussian_Ioi]
  rw [div_pow,sq_sqrt (by positivity)]
  field_simp

private lemma root_bounds {x : ℚ} (hx : 0 ≤ x) :
    ((root x:ℝ)/2^160)^2 ≤ x ∧ (x:ℝ) ≤ (((root x:ℝ)+1)/2^160)^2 := by
  let m := ⌊x*2^320⌋₊
  have hl : (root x:ℚ)^2 ≤ x*2^320 := by
    refine le_trans ?_ (Nat.floor_le (by positivity : 0 ≤ x*2^320))
    change (m.sqrt:ℚ)^2 ≤ m
    rw [pow_two]
    exact_mod_cast Nat.sqrt_le m
  have hh : x*2^320 ≤ ((root x:ℚ)+1)^2 := by
    refine (Nat.lt_floor_add_one (x*2^320)).le.trans ?_
    change (m:ℚ)+1 ≤ ((m.sqrt:ℚ)+1)^2
    rw [pow_two]
    exact_mod_cast (show m+1 ≤ (m.sqrt+1)*(m.sqrt+1) from Nat.lt_succ_sqrt m)
  have h₁ := Rat.cast_le (K := ℝ) |>.mpr hl
  have h₂ := Rat.cast_le (K := ℝ) |>.mpr hh
  push_cast at h₁ h₂
  rw [div_pow,div_pow,div_le_iff₀ (by positivity),le_div_iff₀ (by positivity),← pow_mul]
  exact ⟨h₁,h₂⟩

set_option maxHeartbeats 1000000 in
theorem rank_at (hk : 0 < K) : At (rank K) (radial 49 ((K:ℝ)/41) / ((48:ℕ).factorial:ℝ)) := by
  have hp : 0 < (K:ℝ)/41 := by positivity
  have hd : 0 < denom K := by unfold denom; positivity
  have ht : 0 < (denom K:ℝ) := by exact_mod_cast hd
  have hs : (radial 49 ((K:ℝ)/41) / ((48:ℕ).factorial:ℝ))^2 = π/(denom K:ℝ) := by
    change (radial (2*24+1) ((K:ℝ)/41) / ((2*24).factorial:ℝ))^2 = _
    rw [radial_odd 24 _ hp,div_pow,radial_one hp]
    unfold denom
    push_cast
    field_simp
  have hr := radial_pos (n := 49) (by norm_num) hp
  obtain ⟨h₁,h₂⟩ := pi_mem
  simp only [At,rank,Box.real,TestData.Enclosure.Contains]
  push_cast
  constructor
  · apply le_of_sq_le_sq _ (by positivity)
    rw [hs]
    refine (root_bounds (div_nonneg (by norm_num [piLo]) hd.le)).1.trans ?_
    rw [Rat.cast_div]; exact div_le_div_of_nonneg_right h₁ ht.le
  · apply le_of_sq_le_sq _ (by positivity)
    rw [hs]
    refine le_trans ?_ (root_bounds (div_nonneg (by norm_num [piHi]) hd.le)).2
    rw [Rat.cast_div]; exact div_le_div_of_nonneg_right h₂ ht.le

private lemma factorials {p : Pattern} {w : Fin 41 → ℕ} (hp : Shape w p) :
    (∏ i, ((w i).factorial:ℝ)) = ((p.map Nat.factorial).prod:ℕ) := by
  let f (n : ℕ) := log (n.factorial:ℝ)
  have hf (n : ℕ) : exp (f n) = (n.factorial:ℝ) := exp_log (by positivity)
  have hl (a : List ℕ) : exp (a.map f).sum = ((a.map Nat.factorial).prod:ℕ) := by
    induction a with
    | nil => simp
    | cons b a ih => simp only [List.map_cons,List.sum_cons,exp_add,hf,ih,List.prod_cons,Nat.cast_mul]
  have hs := hp.total f
  rw [show f 0 = 0 by simp [f],mul_zero,add_zero] at hs
  rw [← hl,← hs,Real.exp_sum]
  simp only [hf]

theorem terminal_at {F : Base} {v : Fin 41 → ℕ} {p : Pattern} (hk : 0 < K) (hj : 20 ≤ j)
    (_ : j ≤ 24) (hs : Shape v p) (hd : p.sum = 8) :
    At (terminal K p) (Moments.positive F (knot K j).1 (knot K j).2 v) := by
  have ht := (rank_at hk).scale (a := ((p.map Nat.factorial).prod:ℕ)) (by positivity)
  rw [knot_rank hj]
  simp only [Rat.cast_zero,Rat.cast_div,Rat.cast_ofNat]
  rw [Moments.positive,ite_eq_left rfl,Coupled.sum_eq hs,hd,factorials hs]
  unfold terminal
  convert ht using 1
  simp only [Rat.cast_natCast]
  change Dirichlet.radial 49 ((K:ℝ)/41)*_ / ((48:ℕ).factorial:ℝ) = _
  ring

end
end SphericalCovering.ChartEarly.RaisedPanel
