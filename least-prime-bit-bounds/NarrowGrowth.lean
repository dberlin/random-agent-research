module
public import NarrowSignal
public import NarrowMoment
public import NarrowWeights

@[expose] public section
noncomputable section
namespace LeastPrimeBitBounds.Narrow
open Real Finset GrowingBudget SieveModel
open scoped Classical
variable {X Q H L U V S : Finset ℕ} {m d e r h : ℕ} {x y : ℕ} {B c : ℝ}

lemma active_recover (hu : ∀ p ∈ U, Nat.Prime p) (hs : S ⊆ U) : active U (periodOf S) = S := by
  have hp (p) (h : p ∈ S) := hu p (hs h)
  ext p
  rw [active,mem_filter]
  constructor
  · rintro ⟨h,hd⟩
    rw [← Nat.primeFactors_prod hp]
    exact Nat.mem_primeFactors.mpr ⟨hu p h,hd,(period_pos hp).ne'⟩
  · intro h;exact ⟨hs h,dvd_prod_of_mem id h⟩

lemma hit_agree (he : active V x = active V y) {p : ℕ} (hp : p ∈ V) : hit p x = hit p y := by
  have h : p ∈ active V x ↔ p ∈ active V y := by rw [he]
  simp only [active,mem_filter,hp,true_and] at h
  simp [hit,h]
lemma wgt_agree (m r : ℕ) (hu : U ⊆ V) (he : active V x = active V y) : wgt m r U x = wgt m r U y := by
  unfold wgt weight;congr 1;apply sum_congr rfl
  intro a ha;congr 1;apply prod_congr rfl
  intro p hp;rw [basis,basis,hit_agree he (hu ((wgt_support m r U a ha).1 hp))]
lemma light_agree (hu : U ⊆ V) (he : active V x = active V y) : light U x = light U y :=
  sum_congr rfl fun _ hp => hit_agree he (hu hp)
lemma high_agree (m r : ℕ) (c : ℝ) (he : active (X ∪ Q ∪ H) x = active (X ∪ Q ∪ H) y) :
    high m r X Q H c x = high m r X Q H c y := by
  rw [high,high,light_agree (subset_union_left.trans subset_union_left) he,
    light_agree (subset_union_right.trans subset_union_left) he,light_agree subset_union_right he,
    wgt_agree _ _ subset_union_right he]

lemma light_card (U : Finset ℕ) (n : ℕ) : light U n = (active U n).card := by
  unfold light hit active;rw [sum_boole]

lemma tariff (hl : 10^20 ≤ log m) (hU : U ⊆ primes d) (hd : d ≤ m)
    (hh : 1 ≤ h) (hm : h ≤ m) (hb : 0 < B) (t : ℕ) :
    B*(10*((100:ℝ)*h)^2)*exp (t/(100*(h:ℝ)))^3 * exp (log m^3) ≤
      (exp (log m^5)*B)*exp (-harmonic U)*exp (t/(2*((4*h:ℕ):ℝ))) := by
  have hp : 0 < m := by omega
  have hh' : (0:ℝ) < h := by exact_mod_cast hh
  have hr : harmonic U ≤ 16*log m := by
    have e := reciprocal_primes m U (fun p h =>
      ⟨(prime_set hU p h).1,(prime_set hU p h).2.trans (Nat.pow_le_pow_right (by decide) hd)⟩)
    unfold harmonic;linarith
  have he : 10*((100:ℝ)*h)^2 ≤ exp (4*log m) := by
    rw [show 4*log m = (4:ℕ)*log m by norm_num,exp_nat_mul,exp_log (by positivity)]
    have hm' : (h:ℝ) ≤ m := by exact_mod_cast hm
    have hl' : (10^5:ℝ) ≤ m := by linarith [log_le_sub_one_of_pos (show 0 < (m:ℝ) by positivity)]
    nlinarith only [pow_le_pow_left₀ (by positivity) hm' 2,
      mul_le_mul_of_nonneg_right hl' (sq_nonneg (m:ℝ)),show (m:ℝ)^3 ≤ m^4 from pow_le_pow_right₀ (by linarith) (by decide)]
  apply le_trans (b:=B*exp (4*log m)*exp (t/(100*(h:ℝ)))^3 * exp (log m^3))
  · gcongr
  rw [mul_comm (exp _ ) B,← exp_nat_mul,mul_assoc B,mul_assoc B,mul_assoc B,mul_assoc B]
  simp only [← exp_add]
  apply mul_le_mul_of_nonneg_left _ hb.le
  rw [exp_le_exp];push_cast
  have ht : 3*((t:ℝ)/(100*h)) ≤ t/(2*(4*(h:ℝ))) := by field_simp;linarith [Nat.cast_nonneg (α:=ℝ) t]
  have h1 : (log m)^3 ≤ (log m)^4 := pow_le_pow_right₀ (by linarith) (by decide)
  have h2 := mul_le_mul_of_nonneg_right hl (show 0 ≤ log m ^4 by positivity)
  have h3 : log m ≤ log m ^4 := by simpa using pow_le_pow_right₀ (show 1 ≤ log m by linarith) (by decide : 1 ≤ 4)
  linarith only [h1,h2,h3,hr,ht,hl]

namespace Layers
variable (v : Layers m d e r X Q H L)
include v
lemma hd : 3 ≤ e ∧ 3 ≤ d ∧ 0 < r ∧ d ≤ m := by
  have h : 3 ≤ e := by exact_mod_cast (show (3:ℝ) ≤ e by linarith [v.he,v.hl])
  have := v.ed;have := v.rd;have := v.rm;omega
lemma subL : L ⊆ primes d := by
  rw [v.eqL];intro p hp
  obtain ⟨h1,h2⟩ := mem_erase.mp hp
  obtain ⟨h3,h4⟩ := Nat.mem_primesLE.mp h2
  exact mem_erase.mpr ⟨h1,Nat.mem_primesLE.mpr ⟨h3.trans (Nat.pow_le_pow_right (by decide) (by have := v.ed;omega)),h4⟩⟩
lemma subH : H ⊆ primes d := by rw [v.eqH];exact sdiff_subset.trans sdiff_subset
lemma upper : X ∪ Q ∪ H ⊆ primes d ∧ Disjoint (X ∪ Q ∪ H) L ∧
    ∀ p ∈ X ∪ Q ∪ H, 2^e < p := by
  have h1 (p) (h : p ∈ X ∪ Q) : Nat.Prime p ∧ 2^e < p ∧ p < 2^d := by
    have a := (mem_union.mp h).elim (v.dx p) (v.dq p)
    exact ⟨a.1,(Nat.pow_le_pow_right (by decide) (by have := v.hd;have := v.ed;omega : e ≤ d-1)).trans_lt a.2.1,a.2.2⟩
  have h2 (p) (h : p ∈ X ∪ Q ∪ H) : p ∈ primes d ∧ 2^e < p := by
    rcases mem_union.mp h with hp|hp
    · obtain ⟨ha,hb,hc⟩ := h1 _ hp
      have he : 2^1 ≤ 2^e := Nat.pow_le_pow_right (by decide) (by have := v.hd;omega)
      exact ⟨mem_erase.mpr ⟨by omega,Nat.mem_primesLE.mpr ⟨hc.le,ha⟩⟩,hb⟩
    · have he := v.subH hp
      refine ⟨he,lt_of_not_ge fun h => ?_⟩
      rw [v.eqH,v.eqL] at hp
      exact (mem_sdiff.mp hp).2 (mem_erase.mpr ⟨(mem_erase.mp he).1,Nat.mem_primesLE.mpr ⟨h,(prime_set v.subH _ (by rwa [v.eqH,v.eqL])).1⟩⟩)
  refine ⟨fun p hp => (h2 p hp).1,disjoint_left.mpr ?_,fun p hp => (h2 p hp).2⟩
  intro p hp h;rw [v.eqL] at h
  exact (h2 p hp).2.not_ge (Nat.mem_primesLE.mp (mem_erase.mp h).2).1

lemma growth_low (hh : 1 ≤ h) (hm : h ≤ m) (hb : 1 ≤ B) :
    GrowthControl (4*h) L (exp (log m^5)*B) (fun S => wgt m r L (periodOf S)) := by
  intro S hs
  have pl := fun p h => (prime_set v.subL p h).1
  have he := wgt_growth v.hl v.subL v.hd.2.2.1 (by have := v.rd;omega) v.hd.2.2.2 h hh hm (periodOf S)
  rw [active_recover pl hs] at he
  rw [abs_of_nonneg (wgt_pos ..),env]
  apply he.trans
  apply le_trans _ (tariff v.hl v.subL v.hd.2.2.2 hh hm (zero_lt_one.trans_le hb) S.card)
  rw [mul_comm (exp (log m^3))]
  have hh' : (1:ℝ) ≤ h := by exact_mod_cast hh
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  exact (show exp ((S.card:ℝ)/(100*h)) ≤ exp ((S.card:ℝ)/(100*h))^3 from
    le_self_pow₀ (one_le_exp_iff.mpr (by positivity)) (by decide)).trans
      (le_mul_of_one_le_left (by positivity) (by nlinarith [mul_le_mul_of_nonneg_right hb (sq_nonneg (h:ℝ))]))

set_option maxHeartbeats 650000 in
lemma growth_high (hh : 1 ≤ h) (hm : h ≤ m) (hb : 1 ≤ B) (hc : |c| ≤ 1)
    (hx : 1/harmonic X ≤ B) (hq : 1/harmonic Q ≤ B) :
    GrowthControl (4*h) (X ∪ Q ∪ H) (exp (log m^5)*B) (fun S => high m r X Q H c (periodOf S)) := by
  intro S hs
  let n := periodOf S
  let t := (S.card:ℝ)
  let z := 100*(h:ℝ)
  let a := exp (t/z)
  have hh' : (1:ℝ) ≤ h := by exact_mod_cast hh
  have hz : 1 ≤ z := by unfold z;linarith
  have ha : 1 ≤ a := one_le_exp_iff.mpr (by unfold t z;positivity)
  have ht : t ≤ z*a := by
    have hz' : 0 < z := by linarith
    rw [mul_comm,← div_le_iff₀ hz']; exact (show t/z ≤ t/z+1 by linarith).trans (add_one_le_exp _)
  have hp := fun p h => (prime_set v.upper.1 p h).1
  have he : active (X ∪ Q ∪ H) n = S := active_recover hp hs
  have lt (U) (h : U ⊆ X ∪ Q ∪ H) : light U n ≤ t := by
    rw [light_card];exact Nat.cast_le.mpr (card_le_card ((active_mono h _).trans he.subset))
  have ux := lt X (subset_union_left.trans subset_union_left)
  have uq := lt Q (subset_union_right.trans subset_union_left)
  have uh := lt H subset_union_right
  have e1 : |c / harmonic X| ≤ B := by
    rw [abs_div,abs_of_pos v.xp];exact (div_le_div_of_nonneg_right hc v.xp.le).trans hx
  have e2 : |2 - light Q n - light X n - light H n| ≤ 5*(z*a) := by
    rw [abs_le];constructor <;> nlinarith [light_pos Q n,light_pos X n,light_pos H n]
  have e3 := wgt_growth v.hl v.subH v.hd.2.2.1 (by have := v.rd;omega) v.hd.2.2.2 h hh hm n
  have e4 : wgt m r H n ≤ exp (log m ^ 3)*a := by
    rw [light_card] at uh
    apply e3.trans;unfold a z;gcongr
  change |high m r X Q H c n| ≤ _
  rw [high,abs_mul,abs_of_nonneg (wgt_pos ..),env]
  apply le_trans _ (tariff v.hl v.upper.1 v.hd.2.2.2 hh hm (zero_lt_one.trans_le hb) S.card)
  apply le_trans (b:=(B*t+B*t*(5*(z*a)))*(exp (log m^3)*a))
  · apply mul_le_mul _ e4 (wgt_pos ..) (by unfold t;positivity)
    apply (abs_sub ..).trans
    simp only [abs_mul,abs_of_nonneg (light_pos ..),abs_of_pos (one_div_pos.mpr v.qp)]
    exact add_le_add (mul_le_mul e1 ux (light_pos ..) (by linarith))
      (mul_le_mul (mul_le_mul hq uq (light_pos ..) (by linarith)) e2 (abs_nonneg _) (by unfold t;positivity))
  change _ ≤ B*(10*z^2)*a^3*exp (log m^3)
  have h1 : 1 ≤ z*a := by nlinarith
  have h2 : t+t*(5*(z*a)) ≤ 10*(z*a)^2 := by nlinarith
  linarith only [mul_le_mul_of_nonneg_right h2 (show 0 ≤ B*exp (log m^3)*a by positivity)]

end Layers
#print axioms Layers.growth_high
end LeastPrimeBitBounds.Narrow
