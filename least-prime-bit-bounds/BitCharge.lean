module
public import BitDensity

@[expose] public section
noncomputable section
namespace LeastPrimeBitBounds.SieveModel
open Real Finset GrowingBudget GrowingBudget.FreqModel AdaptiveDivisorBounds
open scoped Classical
variable {m k h : ℕ} {Q U : Finset ℕ}

namespace Band
variable (b : Band m k h Q U)
include b

set_option maxHeartbeats 600000 in
lemma trace : TraceEstimate m k h (signed Q U (depth m h)) := by
  intro A B ha
  let F := signed Q U (depth m h)
  let Y (x : ℕ) := trace4 (fun u v => let n := x + 4*(bitSum A u + bitSum B v)
    test Q (fun _ => 1) n * W U (depth m h) n)
  let shift (x : ℕ) := 4*x+1
  have eq (x : ℕ) : raw F A B x = Y (shift x) := by
    unfold raw Y; congr 1; funext u v; dsimp only [F,signed,shift]
    rw [show 4*(x+(bitSum A u+bitSum B v))+1 = 4*x+1+4*(bitSum A u+bitSum B v) by omega]
  have hu : ∀ p ∈ Q ∪ U, Nat.Prime p ∧ p ≤ 2^m := fun p hp =>
    ⟨(b.bound p hp).1,(b.bound p hp).2.trans (Nat.pow_le_pow_right (by decide) b.rd.2.1)⟩
  have hc : (1:ℝ) ≤ 6*m := by linarith [b.hm_small.2]
  have ht := mixed_moment A B ha.1 ha.2.2.1 (show 0 < h by have := b.hh;omega) Q U
    (fun p hp => b.bound _ (mem_union_left U hp)) b.pu' b.dj _ (level_sub U (depth m h))
    (level_card b.pu' _) (fun _ => 1) _ (fun a _ => taper_abs (depth m h) a)
    (6*m) (2^window m k h) hc (by positivity)
    (fun p hp => ⟨by simpa using hc,by exact_mod_cast (b.high _ hp).le⟩) 4 (8*2^m) (by decide)
  apply b.collect ha (b.sieve_factor _ hu)
  apply le_trans (b:=∑ x ∈ range (8*2^m), Y x ^ h)
  · change (∑ x ∈ range (2*2^m), raw F A B x ^ h) ≤ _
    simp_rw [eq]
    have inj : Function.Injective shift := by intro x y;unfold shift;omega
    rw [← sum_image (f:=fun x => Y x ^ h) inj.injOn]
    apply sum_le_sum_of_subset_of_nonneg
    · intro x hx; obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
      rw [mem_range] at *;unfold shift;omega
    · exact fun _ _ _ => pow_nonneg (trace4_nonneg _) _
  push_cast at ht
  exact ht

omit b in
lemma payment_pos (x : Input m) : 0 ≤ payment m k h Q U x := by
  unfold payment;apply add_nonneg (mul_nonneg (light_pos ..) (mul_nonneg (light_pos ..) (W_pos ..)))
  split <;> positivity

lemma pay (x : Input m) (hx : Squarefree (number x) → (number x).minFac ∉ Q) :
    (if x ∈ marks m (1024*window m k h) then (G U)^2/4096 else 0) ≤
      signed Q U (depth m h) (value x) + payment m k h Q U x := by
  have he : signed Q U (depth m h) (value x) =
      (harmonic Q - light Q (number x)) * W U (depth m h) (number x) := by
    simp only [signed,test,one_mul,sum_sub_distrib,number,light,harmonic]
  rw [he]
  have hw := W_pos U (depth m h) (number x)
  have hq := light_pos Q (number x)
  have hn := mul_nonneg (show 0 ≤ harmonic Q by linarith [b.low]) hw
  have pos := payment_pos (k:=k) (h:=h) (Q:=Q) (U:=U) x
  split
  next hm =>
    have h : Rough (Q ∪ U) (number x) := by rw [b.part];exact (mem_filter.mp hm).2
    rw [light_zero (U:=Q) (fun p hp => h p (mem_union_left _ hp)),sub_zero]
    have hl := (W_rough b.pu b.rd.2.2 b.rd.1 (fun p hp => h p (mem_union_right Q hp))).1
    linarith only [mul_le_mul b.low hl (by positivity) (by linarith [b.low]),pos]
  by_cases h : Rough U (number x)
  · by_cases h' : Rough Q (number x)
    · rw [light_zero h',sub_zero];exact add_nonneg hn pos
    have hr := (squarefree_or_repeat x b.part b.high h).resolve_left
      (fun sf => hx sf (least_in x b.part h h'))
    rw [payment,ite_eq_left hr,light_zero h,zero_mul,mul_zero]
    have hl := (W_rough b.pu b.rd.2.2 b.rd.1 h).2
    linarith only [mul_le_mul (light_bound x b.pq') hl hw (by positivity),hn]
  have ht := mul_le_mul_of_nonneg_left (light_one h) (mul_nonneg hq hw)
  unfold payment;split <;> linarith only [hn,ht,show 0 ≤ ((m:ℝ)+3)*(G U)^2 by positivity]

lemma slack : (k:ℝ)*lossRate m k ≤ 1/2^24 ∧ G U * exp (-s0 m k/2^16) ≤ 1/128 := by
  have h : 10^9*log m ≤ s0 m k := by nlinarith only [b.sizes.1,b.large]
  have hm := b.pos
  have hs : 0 ≤ s0 m k := by linarith [b.large]
  constructor
  · refine (mul_le_mul_of_nonneg_right b.kr (by unfold lossRate;positivity)).trans ?_
    unfold lossRate
    rw [← log_le_log_iff (by positivity) (by positivity),log_mul (by positivity) (by positivity),
      log_exp,log_div (by norm_num) (by positivity),log_pow,log_one]
    push_cast;linarith [b.large,log_two_le,mul_le_mul_of_nonneg_left half_le_log_two hs]
  · refine (mul_le_mul_of_nonneg_right b.gu (by positivity)).trans ?_
    rw [show (128:ℝ)=2^7 by norm_num,← log_le_log_iff (by positivity) (by positivity),
      log_mul (by positivity) (by positivity),log_exp,log_div (by norm_num) (by positivity),log_pow,log_pow,log_one]
    push_cast;linarith [b.large,log_two_le]
end Band

lemma charge {X : Type} [Fintype X] [DecidableEq X] (H : Finset X) (R : Finset (Finset X))
    (f loss : X → ℝ) (c δ : ℝ) (hc : 0 ≤ c) (hd : 0 ≤ δ) (hp : ∀ x, 0 ≤ loss x)
    (over : ∀ x, (R.filter (x ∈ ·)).card ≤ 2*k)
    (bound : ∀ S ∈ R, (∃ x ∈ S, x ∈ H) → (∑ x ∈ S, f x) ≤ S.card * δ)
    (pay : ∀ S ∈ R, ∀ x ∈ S, (if x ∈ H then c else 0) ≤ f x + loss x) :
    ((H ∩ R.biUnion id).card:ℝ)*c ≤ 2*k*((∑ x, loss x)+Fintype.card X*δ) := by
  let reward (x : X) := if x ∈ H then c else 0
  have lo : ((H ∩ R.biUnion id).card:ℝ)*c ≤ ∑ S ∈ R, ∑ x ∈ S, reward x := by
    have e (S : Finset X) : ∑ x ∈ S, reward x = ((S ∩ H).card:ℝ)*c := by
      unfold reward;rw [← sum_filter,filter_mem_eq_inter,sum_const,nsmul_eq_mul]
    have h : H ∩ R.biUnion id ⊆ R.biUnion (fun S => S ∩ H) := by
      intro x hx
      obtain ⟨ha,hb⟩ := mem_inter.mp hx
      obtain ⟨S,hS,hx⟩ := mem_biUnion.mp hb
      exact mem_biUnion.mpr ⟨S,hS,mem_inter.mpr ⟨hx,ha⟩⟩
    simp_rw [e]
    rw [← sum_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast (card_le_card h).trans card_biUnion_le) hc
  have hi (S) (hS : S ∈ R) : ∑ x ∈ S, reward x ≤ ∑ x ∈ S, (loss x + δ) := by
    by_cases h : ∃ x ∈ S, x ∈ H
    · apply (sum_le_sum (pay S hS)).trans
      rw [sum_add_distrib,sum_add_distrib,sum_const,nsmul_eq_mul,add_comm]
      exact add_le_add le_rfl (bound S hS h)
    push Not at h
    exact sum_le_sum fun x hx => (ite_eq_right (h x hx)).le.trans (add_nonneg (hp x) hd)
  apply (lo.trans (sum_le_sum hi)).trans
  have eq (S : Finset X) : ∑ x ∈ S, (loss x+δ) = ∑ x, if x ∈ S then (loss x+δ) else 0 := by
    rw [← sum_filter,filter_mem_eq_inter,univ_inter]
  simp_rw [eq];rw [sum_comm]
  have e : (∑ x, loss x)+Fintype.card X*δ = ∑ x, (loss x+δ) := by rw [sum_add_distrib,sum_const,nsmul_eq_mul,card_univ]
  rw [e,mul_sum]
  apply sum_le_sum;intro x _
  rw [← sum_filter,sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast over x) (add_nonneg (hp x) hd)

#print axioms Band.trace
#print axioms Band.pay
#print axioms charge
end LeastPrimeBitBounds.SieveModel
