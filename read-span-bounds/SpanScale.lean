import SpanModel

noncomputable section
namespace Discovery
open GrowingBudget Finset Real Filter

/-- Allow a larger height than in `InRange`, since the same scale must cover
both endpoints of the interval. The extra factor in the copy count is paid
for by using the exact coefficient 64 in the bin-fit condition. -/
private lemma span_bin {m : ℕ} {q : Scale} {A B : Finset (Fin m)}
    (hz : 1024 ≤ -log q.p) (hH : (q.H:ℝ) ≤ 3 * (-log q.p))
    (ha : q.Admissible A B) (hp : 0 < A.card) :
    2*q.h*B.card ≤ binExp m (copies A.card B.card) q.h := by
  let z := -log q.p
  let t := copies A.card B.card
  obtain ⟨ht,_,_,hu⟩ := ha.copies_bounds hp
  have ht' : (t:ℝ) ≤ 2^19*z := by
    have h : (t:ℝ) ≤ 2^17*q.H := by exact_mod_cast hu
    unfold z
    linarith only [h,hH,hz]
  have hh : (q.h:ℝ) ≤ 2^14*z := by
    have hx := q.x_nonneg
    have he := Nat.ceil_lt_add_one (show 0 ≤ 512*(1+q.x) / log 2 by positivity)
    have h : (q.h:ℝ) - 1 ≤ 512*(1+q.x) / log 2 := by unfold Scale.h; linarith only [he]
    rw [le_div_iff₀ (by positivity : 0 < log 2)] at h
    unfold Scale.x at h
    unfold z
    linarith only [h,hH,hz,log_two_le,
      mul_le_mul_of_nonneg_left half_le_log_two (Nat.cast_nonneg (α := ℝ) q.h),
      mul_le_mul_of_nonneg_left log_two_le (Nat.cast_nonneg (α := ℝ) q.H)]
  have fit : 64 * t * (q.h:ℝ)^2 ≤ exp z := by
    calc
      _ ≤ 64 * (2^19*z) * (2^14*z)^2 := by gcongr
      _ = 2^53*z^3 := by ring
      _ ≤ _ := exp_cubic hz
  unfold z at fit
  rw [exp_neg,exp_log q.pos,← one_div,le_div_iff₀ q.pos] at fit
  have hh' := q.h_pos
  unfold binExp
  rw [Nat.le_div_iff_mul_le (by positivity)]
  have hu' := mul_le_mul_of_nonneg_right ha.upper
    (show 0 ≤ 32 * (t:ℝ) * (q.h:ℝ)^2 by positivity)
  exact_mod_cast (show 2*(q.h:ℝ)*B.card*(16*t*q.h) ≤ m by
    linarith only [hu',mul_le_mul_of_nonneg_right fit (Nat.cast_nonneg (α := ℝ) m)])

private lemma span_moment {m : ℕ} {q : Scale} (hm : 0 < (m:ℝ))
    (hl : 10^11*((24:ℝ)+1) ≤ log m) (hx : 2*q.x ≤ log m)
    (hz : 1024 ≤ -log q.p) (hH : (q.H:ℝ) ≤ 3 * (-log q.p)) :
    q.MomentEstimate m := by
  intro A B ha
  let t := copies A.card B.card
  let h := q.h
  let d := binExp m t h
  have hp : 0 < A.card := by
    exact_mod_cast (mul_pos (mul_pos (exp_pos _) q.pos) hm).trans_le ha.lower
  have hb : exp (log m / 2) ≤ (B.card:ℝ) := by
    apply le_trans _ ha.rate_le
    unfold Scale.rate
    rw [← log_le_log_iff (exp_pos _) (by positivity),log_exp,
      log_mul (exp_pos _).ne' hm.ne',log_exp]
    linarith only [hx]
  have hb' : 21 ≤ B.card := by
    exact_mod_cast (show (21:ℝ) ≤ B.card by linarith only [hb,hl,add_one_le_exp (log m/2)])
  obtain ⟨ht,_,hta,htr⟩ := ha.copies_bounds hp
  have hh : 1 ≤ h := q.h_pos
  have hd : 2*h*B.card ≤ d := span_bin hz hH ha hp
  have hd' : 21 ≤ d := hb'.trans ((Nat.le_mul_of_pos_left _ (by positivity : 0 < 2*h)).trans hd)
  refine ⟨bin d,t,(bin_properties ht hh hd').2,hta,?_⟩
  have ht' : (t:ℝ) ≤ 2^18*log m := by
    have hu : (t:ℝ) ≤ 2^17*q.H := by exact_mod_cast htr
    unfold Scale.x at hx
    linarith only [hu,hx,hz,
      mul_le_mul_of_nonneg_left half_le_log_two (Nat.cast_nonneg (α := ℝ) q.H)]
  have hh' : (1:ℝ) ≤ h := by exact_mod_cast hh
  have hd'' : 2*(h:ℝ)*B.card ≤ d := by exact_mod_cast hd
  have hov := absorb_overhead (by norm_num : (0:ℝ) ≤ 24) hl hb ht' hh'
  apply (fourier_estimate m A B h ha.disjoint hp ha.order hh hd hd').trans
  rw [mul_assoc ((2:ℝ)^m),mul_assoc ((2:ℝ)^m)]
  exact mul_le_mul_of_nonneg_left (combine_frequencies (by positivity) hh' hd'' hov) (by positivity)

/-- The upper endpoint fixes the new total mass. Increasing the height
lowers the required minimum size enough to include the other endpoint. -/
private lemma span_map {m n : ℕ} {q s : Scale} {L : ℝ}
    (hL : 3*(s.H:ℝ) ≤ L) (hH : L ≤ (q.H:ℝ))
    (hmass : q.p*m = exp (-(L/2))*n) (hlo : L/2 ≤ -log s.p) (hhi : -log s.p ≤ L)
    {A B : Finset (Fin n)} (ha : s.Admissible A B) (e : Fin n ↪ Fin m) :
    q.Admissible (A.map e) (B.map e) := by
  have hle : s.H ≤ q.H := by
    exact_mod_cast (show (s.H:ℝ) ≤ q.H by linarith [Nat.cast_nonneg (α := ℝ) s.H])
  refine ⟨?_,?_,by simpa only [card_map] using ha.order,?_,?_⟩
  · apply disjoint_left.mpr
    intro i hi hi'
    obtain ⟨j,hj,rfl⟩ := mem_map.mp hi
    obtain ⟨k,hk,h⟩ := mem_map.mp hi'
    exact disjoint_left.mp ha.disjoint hj (e.injective h ▸ hk)
  · rw [card_map,mul_assoc,hmass,← mul_assoc]
    refine le_trans ?_ ha.lower
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    rw [← exp_add,← log_le_log_iff (exp_pos _) (mul_pos (exp_pos _) s.pos),log_exp,
      log_mul (exp_pos _).ne' s.pos.ne',log_exp]
    have hd : 0 ≤ (q.H:ℝ) - s.H := sub_nonneg.mpr (by exact_mod_cast hle)
    linarith only [hL,hH,hhi,Nat.cast_nonneg (α := ℝ) s.H,
      mul_le_mul_of_nonneg_left half_le_log_two hd]
  · rw [card_map,mul_assoc,hmass,← mul_assoc]
    apply ha.upper.trans
    have hs : s.p ≤ exp (-(L/2)) := by
      rw [← log_le_log_iff s.pos (exp_pos _),log_exp]; linarith only [hlo]
    gcongr
  · rw [card_map,card_map]
    exact ha.ratio.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hle))

/-- A single ambient scale works for every extraction scale on a slice of
positive relative size. In particular it is chosen before the exceptional set. -/
theorem span_scale {K α : ℝ} (hk : 1 ≤ K) (ha : 0 < α) :
    ∃ γ : ℝ, 0 < γ ∧ ∀ᶠ m : ℕ in atTop, ∀ n : ℕ, α*m ≤ n → n ≤ m →
      ∃ q : Scale, q.MomentEstimate m ∧ γ ≤ q.rate ∧
        ∀ s : Scale, InRange K s → ∀ {A B : Finset (Fin n)}, s.Admissible A B →
          ∀ e : Fin n ↪ Fin m, q.Admissible (A.map e) (B.map e) := by
  let L := exp (12 * (cap K:ℝ) * log 2) * log 2
  have hL : 3 * (cap K:ℝ) ≤ L := by
    unfold L
    linarith only [add_one_le_exp (12 * (cap K:ℝ) * log 2),
      mul_le_mul_of_nonneg_left half_le_log_two (Nat.cast_nonneg (α := ℝ) (cap K)),
      mul_le_mul_of_nonneg_left half_le_log_two (exp_pos (12 * (cap K:ℝ) * log 2)).le]
  have hbig : 2048 ≤ L := by
    have h : (2:ℝ)^14 ≤ cap K := by exact_mod_cast cap_large hk
    linarith only [h,hL]
  let H := ⌈L⌉₊
  let p := exp (-(L/2))
  let X := 4 * (H:ℝ) * log 2 - log (p*α)
  refine ⟨exp (-X),exp_pos _,?_⟩
  have ht := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [eventually_gt_atTop 0,ht.eventually (eventually_ge_atTop (10^11*(24+1))),
    ht.eventually (eventually_ge_atTop (2*X))] with m hm hl hX n hn hnm
  have hm' : 0 < (m:ℝ) := by exact_mod_cast hm
  have hn' : 0 < (n:ℝ) := (mul_pos ha hm').trans_le hn
  have hp : 0 < p := exp_pos _
  have hu : p*n/m ≤ p := by
    rw [div_le_iff₀ hm']; exact mul_le_mul_of_nonneg_left (by exact_mod_cast hnm) hp.le
  let q : Scale := ⟨H,p*n/m,by positivity,hu.trans (exp_le_one_iff.mpr (by linarith only [hbig]))⟩
  have hmin : p*α ≤ q.p := by
    change p*α ≤ p*n/m
    rw [le_div_iff₀ hm',mul_assoc]; exact mul_le_mul_of_nonneg_left hn hp.le
  have hx : q.x ≤ X := sub_le_sub_left (log_le_log (mul_pos hp ha) hmin) _
  have hz : L/2 ≤ -log q.p := by
    have h := log_le_log q.pos (show q.p ≤ exp (-(L/2)) from hu)
    rw [log_exp] at h
    linarith only [h]
  have hH : (q.H:ℝ) ≤ 3 * (-log q.p) := by
    have h : (q.H:ℝ) < L+1 := Nat.ceil_lt_add_one (by linarith only [hbig])
    linarith only [h,hz,hbig]
  refine ⟨q,span_moment hm' hl ((mul_le_mul_of_nonneg_left hx (by norm_num : (0:ℝ) ≤ 2)).trans hX)
    (by linarith only [hz,hbig]) hH,exp_le_exp.mpr (neg_le_neg hx),?_⟩
  intro s hr A B hs e
  obtain ⟨he,hlo,hhi⟩ := hr
  rw [he] at hlo hhi
  exact span_map (L := L) (by rw [he]; exact hL) (Nat.le_ceil _)
    (div_mul_cancel₀ (p*n) hm'.ne') hlo hhi hs e

#print axioms span_scale
end Discovery
