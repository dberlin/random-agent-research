module

public import FaceSelectorNumbers

@[expose] public section
noncomputable section
namespace PachSelection.FacetWeights
open Finset Four
variable {n : ℕ} (F : FacetWeights n)
local notation "ι" => Fin (n+2)

/-- The extra square retained at the second extension. -/
lemma triple_variance (I : Finset ι) (hc : (I.card : ℝ) = 3) :
    F.W I / 3 * F.Y I ≤ F.V I := by
  let c := F.W I / 3
  let d := (1+s n)*(c-center n)
  have h := sum_nonneg (s := I) (f := fun i => (F.w i-c)*(F.y i-d)) (fun i _ => by
    have he : (F.w i-c)*(F.y i-d) = (1+s n)*(F.w i-c)^2 := by
      unfold d y center
      ring
    rw [he]
    unfold s
    positivity)
  simp only [sub_mul,mul_sub,sum_sub_distrib,← sum_mul,← mul_sum,sum_const,nsmul_eq_mul,hc] at h
  unfold c W at h
  unfold W Y V
  linarith only [h]

lemma four_gain (I : Finset ι) {r a b e f z : ℝ} (hc : (I.card : ℝ) = r)
    (hw : F.W I < 1)
    (hb : e * (1-r*center n) = (r*(1+a)+z)*center n)
    (hv : z*center n*F.Y I + f*(F.W I-r*center n)*F.Y I ≤
      b*(F.V univ - F.V I)+a*(r-2)*F.V I) :
    ((1+a+e+f)*(1+s n)*(F.W I-r*center n)^2 - (r-1)*F.W I*F.P a)/(1-F.W I)
      ≤ F.average I b e := by
  have hd := sub_pos.mpr hw
  have he : F.average I b e = -e*F.Y I +
      (F.W I * F.Y I + b * (F.V univ - F.V I) - F.internal I)/(1-F.W I) := by
    unfold average
    field_simp
    ring
  have hI := F.internal_refined I a
  have hY := F.Y_W I
  rw [hc] at hY hI
  rw [he,← mul_div_cancel_right₀ (-e*F.Y I) hd.ne',← add_div,
    div_le_div_iff_of_pos_right hd]
  rw [show (1+a+e+f)*(1+s n)*(F.W I-r*center n)^2 =
      (1+a+e+f)*(F.W I-r*center n)*F.Y I by rw [hY]; ring]
  linarith only [hI,hv,congrArg (fun t => t*F.Y I) hb]

lemma Four.loss {p w l u r D : ℝ} (hp : 0 < p) (hp' : p < 0.46) (hw : w < 1)
    (hd : 0.46*(l+(r-1))^2 < 4*D*(l*(1-r*u)-(r-1)*r*u))
    (hl : 0 < l*(1-r*u)-(r-1)*r*u) :
    -l*p ≤ (D*(w-r*u)^2-(r-1)*w*p)/(1-w) := by
  have hD := pos_of_mul_pos_left ((show 0 ≤ 0.46*(l+(r-1))^2 by positivity).trans_lt hd) hl.le
  rw [le_div_iff₀ (sub_pos.mpr hw)]
  apply le_of_mul_le_mul_left _ hD
  linarith only [sq_nonneg (2*D*(w-r*u)-(l+(r-1))*p),mul_le_mul_of_nonneg_right hd.le hp.le,
    mul_le_mul_of_nonneg_right hp'.le (mul_nonneg (sq_nonneg (l+(r-1))) hp.le)]

/-- The two greedy steps, including the variance gain and the exact loss
budget, under the upper bound on the initial pair score. -/
theorem score_from_budget (hN : 26 ≤ n+2) (hm : F.M ≤ 6.16*s n)
    (hp : 0 < F.P (pair ((n:ℝ)+2))) (hp' : F.P (pair ((n:ℝ)+2)) < 0.46) :
    ∃ I : Finset ι, I.card = 4 ∧ 0.534 * F.P (pair ((n:ℝ)+2)) ≤
      F.score (last ((n:ℝ)+2)) I := by
  let v := (n:ℝ)+2
  let a := pair v
  let b := triple v
  let c := last v
  have hv : 26 ≤ v := by unfold v; exact_mod_cast hN
  have he : 1/(v-1) = s n := by unfold v s; ring
  have hs : s n ≤ 0.04 := by rw [← he,div_le_iff₀ (by linarith : 0 < v-1)]; linarith
  have hl : 1/v ≤ 1/26 := one_div_le_one_div_of_le (by norm_num) hv
  obtain ⟨ha,hb,hc⟩ := coeffs hv
  obtain ⟨h₂,h₃⟩ := balance hv
  obtain ⟨m₂,m₃⟩ := margins hv
  rw [he] at m₂ m₃
  obtain ⟨I,hI,hstart⟩ := F.pair_start a
  have hI' : (I.card : ℝ) = 2 := by exact_mod_cast hI
  have hwI : F.W I < 1 := by
    have h := F.W_bound I
    rw [hI'] at h
    linarith only [h,hm,hs]
  have hg := F.four_gain I (a := a) (b := b) (e := a-b-1) (f := 0) (z := -b) hI' hwI
    (by rw [← sub_eq_add_neg]; exact h₂) (by
      have hb' : 0 ≤ b := hb
      linarith only [mul_le_mul_of_nonneg_left (F.V_range I).2 hb'])
  have hL := Four.loss (l := 0.111) (r := 2) (u := 1/v) (D := (1+a+(a-b-1)+0)*(1+s n))
    hp hp' hwI (by unfold a b; linarith only [m₂]) (by linarith only [hl])
  obtain ⟨j,hj,_,hstep⟩ := F.maximizing_step I b (a-b-1) hwI
  rw [show b+1+(a-b-1) = a by ring,hstart] at hstep
  let J := insert j I
  have hJ : J.card = 3 := by unfold J; rw [card_insert_of_notMem hj,hI]
  have hJ' : (J.card : ℝ) = 3 := by exact_mod_cast hJ
  have hwJ : F.W J < 1 := by
    have h := F.W_bound J
    rw [hJ'] at h
    linarith only [h,hm,hs]
  have h₁ : 0.889 * F.P a ≤ F.score b J := by
    have h := hL.trans hg
    change -0.111 * F.P a ≤ _ at h
    unfold J
    linarith only [h,hstep]
  have hg' := F.four_gain J (a := a) (b := c) (e := b-c-1) (f := a/3) (z := a-c) hJ' hwJ
    (by change (b-c-1)*(1-3*(1/v)) = (3*(1+a)+(a-c))*(1/v); unfold a b c; linarith only [h₃])
    (by
      have ha' : 0 ≤ a := by unfold a; linarith only [ha]
      have hc' : 0 ≤ c := hc
      linarith only [mul_le_mul_of_nonneg_left (F.V_range J).2 hc',
        mul_le_mul_of_nonneg_left (F.triple_variance J hJ') ha'])
  have hL' := Four.loss (l := 0.355) (r := 3) (u := 1/v) (D := (1+a+(b-c-1)+a/3)*(1+s n))
    hp hp' hwJ (by unfold a b c; linarith only [m₃]) (by linarith only [hl])
  obtain ⟨k,hk,_,hstep'⟩ := F.maximizing_step J c (b-c-1) hwJ
  rw [show c+1+(b-c-1) = b by ring] at hstep'
  refine ⟨insert k J,by rw [card_insert_of_notMem hk,hJ],?_⟩
  have h := hL'.trans hg'
  change -0.355 * F.P a ≤ _ at h
  change 0.534 * F.P a ≤ F.score c (insert k J)
  linarith only [h,h₁,hstep']

end PachSelection.FacetWeights
