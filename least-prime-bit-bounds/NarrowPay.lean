module
public import NarrowWeights
public import NarrowSignal
public import NarrowTailRepeat

@[expose] public section
noncomputable section
namespace LeastPrimeBitBounds.Narrow
open Real Finset GrowingBudget SieveModel
open scoped Classical

variable {m d e r b : ℕ} {X Q H L : Finset ℕ} {c : ℝ}

private lemma layer_sets (v : Layers m d e r X Q H L) :
    L ⊆ primes d ∧ H ⊆ primes d ∧ Disjoint X L ∧ Disjoint X H ∧ 0 < d := by
  have he : 0 < e := by
    have h : (0:ℝ) < e := by linarith [v.hl,v.he]
    exact_mod_cast h
  have hd := v.ed
  have hl : L ⊆ primes d := by
    rw [v.eqL]
    intro p hp
    obtain ⟨hn,hp⟩ := mem_erase.mp hp
    obtain ⟨h,pr⟩ := Nat.mem_primesLE.mp hp
    exact mem_erase.mpr ⟨hn,Nat.mem_primesLE.mpr ⟨h.trans (Nat.pow_le_pow_right (by decide) (by omega)),pr⟩⟩
  refine ⟨hl,by rw [v.eqH];exact sdiff_subset.trans sdiff_subset,disjoint_left.mpr ?_,
    disjoint_left.mpr ?_,by omega⟩
  · intro p hx hp
    rw [v.eqL] at hp
    exact (v.dx p hx).2.1.not_ge ((prime_set (Subset.refl _) p hp).2.trans
      (Nat.pow_le_pow_right (by decide) (by omega)))
  · intro p hx hp
    rw [v.eqH] at hp
    exact (mem_sdiff.mp (mem_sdiff.mp hp).1).2 (mem_union_left _ hx)

private lemma layer_weight (v : Layers m d e r X Q H L) (n : ℕ)
    (hl : Rough L n) (hh : Rough H n) :
    (G L * G H)^2/16 ≤ wgt m r H n * wgt m r L n ∧
    wgt m r H n * wgt m r L n ≤ (G L * G H)^2 := by
  obtain ⟨ls,hs,_,_,hd⟩ := layer_sets v
  have hr : 0 < r := by have := v.rd;omega
  have dr : 32*d ≤ r := by have := v.rd;omega
  have dm : d ≤ m := by have := v.rm;omega
  have h1 := (wgt_bounds v.hl ls hr dr dm).2.2.2 n hl
  have h2 := (wgt_bounds v.hl hs hr dr dm).2.2.2 n hh
  constructor
  · apply le_trans _ (mul_le_mul h2.1 h1.1 (by positivity) (wgt_pos ..))
    exact le_of_eq (by ring)
  · apply (mul_le_mul h2.2 h1.2 (wgt_pos ..) (sq_nonneg _)).trans
    exact le_of_eq (by ring)

private lemma positive_part (v : Layers m d e r X Q H L) (hc : 1/2 ≤ c) (x : Input m) :
    (if x ∈ Y m d X then (G L * G H)^2/(32*harmonic X) else 0) ≤
      c / harmonic X * light X (number x) * (wgt m r H (number x) * wgt m r L (number x)) := by
  have hX := v.xp
  have cp : 0 ≤ c := by linarith
  have hw := mul_nonneg (wgt_pos m r H (number x)) (wgt_pos m r L (number x))
  split
  next hx =>
    obtain ⟨p,hp,q,pq,hq,eq⟩ := (mem_filter.mp hx).2
    have hx' : 1 ≤ light X (number x) := light_one (fun h => h p hp (eq.symm ▸ dvd_mul_right ..))
    have rough (U : Finset ℕ) (hs : U ⊆ primes d) (dis : Disjoint X U) : Rough U (number x) := by
      intro t ht ht'
      obtain ⟨pt,lt⟩ := prime_set hs t ht
      rw [eq] at ht'
      rcases pt.dvd_mul.mp ht' with h|h
      · have e := (Nat.prime_dvd_prime_iff_eq pt (v.dx p hp).1).mp h
        exact disjoint_left.mp dis hp (e ▸ ht)
      · have := (Nat.prime_dvd_prime_iff_eq pt pq).mp h; omega
    obtain ⟨ls,hs,hxl,hxh,_⟩ := layer_sets v
    have lower := (layer_weight v _ (rough L ls hxl) (rough H hs hxh)).1
    have co := mul_le_mul (div_le_div_of_nonneg_right hc hX.le) hx' zero_le_one (div_nonneg cp hX.le)
    apply le_trans _ (mul_le_mul co lower (by positivity) (mul_nonneg (div_nonneg cp hX.le) (light_pos ..)))
    exact le_of_eq (by ring)
  exact mul_nonneg (mul_nonneg (div_nonneg cp hX.le) (light_pos ..)) hw

/-- Positivity of the high penalty forces exactly one hit from Q and none
from the other two high sets. -/
private lemma unique_high {n : ℕ} (hq : ¬ Rough Q n)
    (hc : 0 < 2 - light Q n - light X n - light H n) :
    light Q n = 1 ∧ Rough X n ∧ Rough H n ∧ ∀ p ∈ Q, p ∣ n → Rough (Q.erase p) n := by
  have h1 := light_one hq
  have h2 := light_pos X n
  have h3 := light_pos H n
  have e : light Q n = ((active Q n).card:ℝ) := by unfold light active hit;rw [sum_boole]
  have one : (active Q n).card = 1 := by
    have lo : (1:ℝ) ≤ (active Q n).card := by linarith
    have hi : ((active Q n).card:ℝ) < 2 := by linarith
    have a : 1 ≤ (active Q n).card := by exact_mod_cast lo
    have b : (active Q n).card < 2 := by exact_mod_cast hi
    omega
  refine ⟨by rw [e,one,Nat.cast_one],?_,?_,?_⟩
  · by_contra h;linarith [light_one h]
  · by_contra h;linarith [light_one h]
  intro p hp hd q hq' hd'
  obtain ⟨s,hs⟩ := card_eq_one.mp one
  have a : p ∈ active Q n := mem_filter.mpr ⟨hp,hd⟩
  have b : q ∈ active Q n := mem_filter.mpr ⟨(mem_erase.mp hq').2,hd'⟩
  rw [hs,mem_singleton] at a b
  exact (mem_erase.mp hq').1 (b.trans a.symm)

private lemma negative_part (v : Layers m d e r X Q H L) (x : Input m) :
    light Q (number x) * (2 - light Q (number x) - light X (number x) - light H (number x)) *
        (wgt m r H (number x) * wgt m r L (number x)) ≤
    extra m r Q H L x + (G L * G H)^2 * ((if x ∈ D m d b Q then 1 else 0) +
      (if x ∈ bad m d b Q then light Q (number x) else 0)) := by
  let n := number x
  let Z := (if x ∈ D m d b Q then (1:ℝ) else 0) + (if x ∈ bad m d b Q then light Q n else 0)
  have hq := light_pos Q n
  have hw := mul_nonneg (wgt_pos m r H n) (wgt_pos m r L n)
  have ez : 0 ≤ (G L * G H)^2 * Z := by unfold Z;split_ifs <;> positivity
  have ex : 0 ≤ extra m r Q H L x := mul_nonneg (mul_nonneg (light_pos ..)
    (mul_nonneg (light_pos ..) (wgt_pos ..))) (wgt_pos ..)
  change light Q n * (2 - light Q n - light X n - light H n) *
    (wgt m r H n * wgt m r L n) ≤ extra m r Q H L x + (G L * G H)^2 * Z
  by_cases h : Rough Q n
  · rw [light_zero h,zero_mul,zero_mul];exact add_nonneg ex ez
  by_cases hc : 0 < 2 - light Q n - light X n - light H n
  swap
  · exact (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hq (le_of_not_gt hc)) hw).trans
      (add_nonneg ex ez)
  obtain ⟨one,hx,hh,uniq⟩ := unique_high h hc
  rw [one,light_zero hx,light_zero hh,sub_zero,sub_zero,show (2:ℝ)-1=1 by norm_num,one_mul,one_mul]
  by_cases hl : Rough L n
  · have exact_hit (p) (hp : p ∈ Q) (hd : p ∣ n) : Rough ((primes d).erase p) n := by
      intro q hq' hd'
      obtain ⟨hne,hq''⟩ := mem_erase.mp hq'
      by_cases hqL : q ∈ L
      · exact hl q hqL hd'
      by_cases hqX : q ∈ X ∪ Q
      · rcases mem_union.mp hqX with u|u
        · exact hx q u hd'
        exact uniq p hp hd q (mem_erase.mpr ⟨hne,u⟩) hd'
      apply hh q _ hd'
      rw [v.eqH]
      exact mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨hq'',hqX⟩,hqL⟩
    have z : 1 ≤ Z := by
      unfold Z
      by_cases hD : x ∈ D m d b Q
      · rw [ite_eq_left hD,one];split <;> norm_num
      have hb : x ∈ bad m d b Q := mem_filter.mpr ⟨mem_univ _,exact_hit,hD⟩
      rw [ite_eq_right hD,ite_eq_left hb,one,zero_add]
    exact (layer_weight v n hl hh).2.trans ((le_mul_of_one_le_right (sq_nonneg _) z).trans
      (le_add_of_nonneg_left ex))
  apply le_trans _ (le_add_of_nonneg_right ez)
  unfold extra
  change _ ≤ light Q n * (light L n * wgt m r L n) * wgt m r H n
  rw [one,one_mul,mul_comm (wgt m r H n)]
  exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_left (wgt_pos ..) (light_one hl)) (wgt_pos ..)

/-- Pointwise transfer (15). The low-layer term pays for a small cofactor
prime; the bad-set term pays only on the exact sieve event outside D. -/
theorem pay (v : Layers m d e r X Q H L) (hc : 1/2 ≤ c) (x : Input m) :
    (if x ∈ Y m d X then (G L * G H)^2/(32*harmonic X) else 0) ≤
    signal m r X Q H L c (value x) + (extra m r Q H L x + (G L * G H)^2 *
      ((if x ∈ D m d b Q then 1 else 0) + (if x ∈ bad m d b Q then light Q (number x) else 0))) / harmonic Q := by
  apply (positive_part v hc x).trans
  have h := div_le_div_of_nonneg_right (negative_part (b:=b) v x) v.qp.le
  apply le_trans _ (add_le_add le_rfl h)
  unfold signal high number
  exact le_of_eq (by ring)

#print axioms pay
end LeastPrimeBitBounds.Narrow
