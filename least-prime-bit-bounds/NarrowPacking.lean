module
public import NarrowTrace
public import NarrowCover
public import NarrowPay

@[expose] public section
noncomputable section
namespace LeastPrimeBitBounds.Narrow
open Finset Real GrowingBudget AdaptiveDivisorBounds SieveModel
open scoped Classical
variable {m k A b T w d e r : ℕ} {X Q H L : Finset ℕ} {c Z δ : ℝ}

lemma collect_payment (v : Layers m d e r X Q H L) (hc : 1/2 ≤ c) (z : 0 < Z)
    (P J : Finset (Input m)) (R : Finset (Finset (Input m)))
    (hj : J ⊆ Y m d X) (hδ : 0 ≤ δ) (hs : (2:ℝ)^m * δ ≤ Z)
    (hm : 4096*Z*harmonic X ≤ (J ∩ R.biUnion id).card)
    (hr : ∀ x, (R.filter (x ∈ ·)).card ≤ 1)
    (hsub : ∀ S ∈ R, S ⊆ P)
    (hb : ∀ S ∈ R, (∃ x ∈ S, x ∈ J) → (∑ x ∈ S, signal m r X Q H L c (value x)) ≤ S.card*δ)
    (he : (∑ x, extra m r Q H L x) ≤ Z * harmonic Q * (G L * G H)^2)
    (ht : (∑ x ∈ bad m d b Q, light Q (number x)) ≤ Z * harmonic Q) :
    Z*harmonic Q ≤ ((D m d b Q ∩ P).card:ℝ) := by
  let D' := D m d b Q ∩ P
  let W := (G L * G H)^2
  let T' := bad m d b Q
  let loss (x : Input m) := (extra m r Q H L x + W *
    ((if x ∈ D' then 1 else 0) + (if x ∈ T' then light Q (number x) else 0))) / harmonic Q
  have hp := v.qp
  have hx := v.xp
  have hw : 1 ≤ W := one_le_pow₀ (one_le_mul_of_one_le_of_one_le
    (G_ge fun p h => (prime_set v.subL p h).1) (G_ge fun p h => (prime_set v.subH p h).1))
  have wp : 0 < W := zero_lt_one.trans_le hw
  have pos (x) : 0 ≤ loss x := by
    have he' : 0 ≤ extra m r Q H L x := mul_nonneg
      (mul_nonneg (light_pos ..) (mul_nonneg (light_pos ..) (wgt_pos ..))) (wgt_pos ..)
    have hq := light_pos Q (number x)
    unfold loss;split_ifs <;> positivity
  have tot : (∑ x, loss x) = ((∑ x, extra m r Q H L x) + W *
      (D'.card + ∑ x ∈ T', light Q (number x))) / harmonic Q := by
    unfold loss
    rw [← sum_div,sum_add_distrib,← mul_sum,sum_add_distrib,sum_boole,filter_mem_eq_inter,univ_inter,
      ← sum_filter,filter_mem_eq_inter,univ_inter]
  have h := charge (k:=1) J R (fun x => signal m r X Q H L c (value x)) loss (W/(32*harmonic X)) δ
    (by positivity) hδ pos (fun x => (hr x).trans (by decide)) hb (by
      intro S hS x hs'
      have e : x ∈ D' ↔ x ∈ D m d b Q := by simp [D',hsub S hS hs']
      unfold loss;simp only [e]
      apply le_trans _ (pay (b:=b) v hc x)
      by_cases hJ : x ∈ J
      · rw [ite_eq_left hJ,ite_eq_left (hj hJ)]
      rw [ite_eq_right hJ];split <;> positivity)
  have h1 : 128*Z*W ≤ ((J ∩ R.biUnion id).card:ℝ) * (W/(32*harmonic X)) := by
    apply le_trans _ (mul_le_mul_of_nonneg_right hm (by positivity : 0 ≤ W/(32*harmonic X)))
    exact le_of_eq (by field_simp;ring)
  have h2 := h1.trans h
  rw [tot] at h2
  simp only [Input,Fintype.card_fun,Fintype.card_bool,Fintype.card_fin,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_one] at h2
  change 128*Z*W ≤ 2*1*((_ + W * ((D'.card:ℝ) + _)) / harmonic Q + (2:ℝ)^m*δ) at h2
  have h3 := mul_le_mul_of_nonneg_right h2 hp.le
  rw [mul_assoc (2*1:ℝ),add_mul,div_mul_cancel₀ _ hp.ne'] at h3
  apply le_of_mul_le_mul_right _ wp
  change _ ≤ (D'.card:ℝ)*W
  change (∑ x, extra m r Q H L x) ≤ Z*harmonic Q*W at he
  change (∑ x ∈ T', light Q (number x)) ≤ Z*harmonic Q at ht
  linarith only [h3,he,mul_le_mul_of_nonneg_right ht wp.le,mul_le_mul_of_nonneg_right hs hp.le,
    mul_le_mul_of_nonneg_left hw (mul_pos z hp).le,mul_pos z hp]

set_option maxHeartbeats 800000 in
lemma packed (v : Layers m (bits A m k) (low A m k) (depth A m k) X Q H L)
    (hA : 100 ≤ A) (hk : 8 ≤ k) (hm : Large A m k)
    (P : BP m w) (ht : T+2*m ≤ k*m) (hw : (w:ℝ)^rounds A k ≤ (2:ℝ)^(size A m k/4096))
    (z : 0 < Z) (hx : (2:ℝ)^(-size A m k/4096) ≤ harmonic X)
    (hq : (2:ℝ)^(-size A m k/4096) ≤ harmonic Q)
    (hs : 32*k*(2:ℝ)^m*(2:ℝ)^(-2*size A m k/4096) ≤ Z*(2:ℝ)^(-size A m k/4096))
    (hY : 10^6*Z*harmonic X ≤ (Y m (bits A m k) X).card)
    (he : (∑ x, extra m (depth A m k) Q H L x) ≤ Z*harmonic Q*(G L * G H)^2)
    (hb : (∑ x ∈ bad m (bits A m k) b Q, light Q (number x)) ≤ Z*harmonic Q)
    (ha : (Y m (bits A m k) X).card ≤ 2*(Y m (bits A m k) X ∩ P.accepted T).card) :
    Z*harmonic Q ≤ ((D m (bits A m k) b Q ∩ P.accepted T).card:ℝ) := by
  let d := bits A m k
  let r := depth A m k
  let s := size A m k
  have sp : 0 ≤ s := by unfold s size rate;positivity
  have inv (a : ℝ) (ha : (2:ℝ)^(-s/4096) ≤ a) : 1/a ≤ (2:ℝ)^(s/4096) := by
    rw [neg_div,Real.rpow_neg (by norm_num)] at ha
    simpa [one_div] using one_div_le_one_div_of_le (by positivity) ha
  obtain ⟨c,hc,hu,h0⟩ := high_mean v
  let F := signal m r X Q H L c
  obtain ⟨E,eh,reg⟩ := narrow_exception hA hk hm v.hl F
    (fun I J h1 _ h2 _ _ => signal_trace hA hk hm v (inv _ hx) (inv _ hq) (by rw [abs_of_nonneg (by linarith : 0 ≤ c)];exact hu) h0 I J h1 h2)
  let J := (Y m d X ∩ P.accepted T) \ E
  have hz := mul_pos z v.xp
  have hs' := hs.trans (mul_le_mul_of_nonneg_left hx z.le)
  let δ := (2:ℝ)^(-s/128)
  have hδ : (2:ℝ)^m*δ ≤ 32*k*(2:ℝ)^m*(2:ℝ)^(-2*s/4096) := by
    have hk' : (8:ℝ) ≤ k := by exact_mod_cast hk
    apply mul_le_mul _ _ (by unfold δ;positivity) (by positivity)
    · exact le_mul_of_one_le_left (by positivity) (by linarith)
    · exact rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  have hc' : (E.card:ℝ) ≤ Z*harmonic X := (eh.trans hδ).trans hs'
  have hJ : 65536*Z*harmonic X ≤ J.card := by
    have h1 : ((Y m d X ∩ P.accepted T).card:ℝ) ≤ J.card+(E.card:ℝ) := by
      exact_mod_cast (card_le_card_sdiff_add_card : (Y m d X ∩ P.accepted T).card ≤ J.card+E.card)
    have h2 : ((Y m d X).card:ℝ) ≤ 2*(Y m d X ∩ P.accepted T).card := by exact_mod_cast ha
    change 10^6*Z*harmonic X ≤ (Y m d X).card at hY
    linarith only [hc',h1,h2,hY,hz]
  obtain ⟨R,hr,over,prop⟩ := narrow_cover P J (fun _ h => (mem_inter.mp (mem_sdiff.mp h).1).2)
    hA hk ht hm (hs'.trans (by linarith only [hz,hJ])) hw
  have hr' : (J.card:ℝ) ≤ 16*(J ∩ R.biUnion id).card := by exact_mod_cast hr
  have hδ' : (2:ℝ)^m*δ ≤ Z := (hδ.trans hs).trans (mul_le_of_le_one_right z.le
    (Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by change -s/4096 ≤ 0;linarith)))
  refine collect_payment v hc z _ J R (fun _ h => (mem_inter.mp (mem_sdiff.mp h).1).1)
    (by unfold δ;positivity) hδ' (by linarith only [hJ,hr']) over (fun S h => (prop S h).1) ?_ he hb
  rintro S hS ⟨x,hx,hx'⟩
  exact reg _ (prop S hS).2 ⟨x,hx,(mem_sdiff.mp hx').2⟩

#print axioms packed
end LeastPrimeBitBounds.Narrow
