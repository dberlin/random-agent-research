module
public import NarrowGrowth
public import NarrowShort
public import NarrowMean
public import NarrowScalesMoment

@[expose] public section
noncomputable section
namespace LeastPrimeBitBounds.Narrow
open Finset Real GrowingBudget GrowingBudget.FreqModel SieveModel
open scoped Classical
variable {A m k : ℕ} {X Q H L : Finset ℕ} {c : ℝ}

set_option maxHeartbeats 900000 in
lemma signal_trace (hA : 100 ≤ A) (hk : 8 ≤ k) (hm : Large A m k)
    (v : Layers m (bits A m k) (low A m k) (depth A m k) X Q H L)
    (hx : 1/harmonic X ≤ (2:ℝ)^(size A m k/4096))
    (hq : 1/harmonic Q ≤ (2:ℝ)^(size A m k/4096))
    (hc : |c| ≤ 1) (h0 : avg (periodOf (X ∪ Q ∪ H)) (high m (depth A m k) X Q H c) = 0)
    (I J : Finset (Fin m)) (hd : Disjoint I J) (hi : I.card ≤ J.card) :
    RawBound A k (signal m (depth A m k) X Q H L c) I J := by
  let h := moments A k
  let B := (2:ℝ)^(size A m k/4096)
  let r := depth A m k
  let V := X ∪ Q ∪ H
  let p := high m r X Q H c
  let w := wgt m r L
  let g (n : ℕ) := p n * w n
  let F (S : Finset ℕ) := p (periodOf S)
  let G (S : Finset ℕ) := w (periodOf S)
  have hp : 1 ≤ h := by
    have e := (moments_bounds (by omega : 64 ≤ A) hk).1
    have k1 : (8:ℝ) ≤ k := by exact_mod_cast hk
    have k2 := log_le_log (by norm_num : (0:ℝ)<8) k1
    rw [show (8:ℝ)=2^3 by norm_num,log_pow] at k2
    push_cast at k2
    exact_mod_cast (show (1:ℝ) ≤ h by unfold h;nlinarith [half_le_log_two])
  have hh : h ≤ m := by
    have h1 := (bits_bounds (by omega : 64 ≤ A) hk hm).1
    have h2 : 1 ≤ bits A m k := by have := v.hd;omega
    exact (Nat.le_mul_of_pos_left h (show 0 < 256*A by omega)).trans
      ((Nat.le_mul_of_pos_right _ h2).trans h1)
  have hb : 1 ≤ B := Real.one_le_rpow (by norm_num) (by unfold size rate;positivity)
  have hv : ∀ p ∈ V, Nat.Prime p := fun p h => (prime_set v.upper.1 p h).1
  have hl : ∀ p ∈ L, Nat.Prime p := fun p h => (prime_set v.subL p h).1
  have hu : ∀ p ∈ V ∪ L, Nat.Prime p ∧ p ≤ 2^m := by
    intro p h
    obtain ⟨h1,h2⟩ := prime_set (union_subset v.upper.1 v.subL) _ h
    exact ⟨h1,h2.trans (Nat.pow_le_pow_right (by decide) v.hd.2.2.2)⟩
  have ep (n) : F (active V n) = p n := high_agree m r c (active_recover hv active_sub)
  have ew (n) : G (active L n) = w n := wgt_agree m r Subset.rfl (active_recover hl active_sub)
  have he (n) : g n = F (active V n) * G (active L n) := by rw [ep,ew]
  have hc0 : avg (periodOf V) (fun x => F (active V x)) = 0 := by simp_rw [ep];exact h0
  have hg : (16:ℝ) ≤ exp (log m^5) := by
    have e : log m ≤ log m^5 := by simpa using pow_le_pow_right₀ (show 1 ≤ log m by linarith [v.hl]) (by decide : 1 ≤ 5)
    linarith [v.hl,add_one_le_exp (log m^5)]
  let C := cost A m k
  have cl : exp (log m^5) ≤ C := le_mul_of_one_le_right (exp_pos _).le hb
  have cp : 0 < C := (exp_pos _).trans_le cl
  have hs (z) : Short (periodOf (V ∪ L)) (C*((2:ℝ)^r)^16) (fun x => g (x+z)) :=
    (high_short v hc hb hx hq z).mono (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hg (by positivity : 0 ≤ B)) (by positivity))
  have ht := wide_moment I J hd hi hp V L hv hl v.upper.2.1 C (2^low A m k) _ cp (by positivity) (by positivity)
    (fun p hp => by exact_mod_cast (v.upper.2.2 _ hp).le) F G (v.growth_high hp hh hb hc hx hq)
    (v.growth_low hp hh hb) hc0 g he hs 4 (8*2^m) (by decide)
  let Y (x : ℕ) := trace4 (fun u v => g (x+4*(bitSum I u + bitSum J v)))
  let shift (x : ℕ) := 4*x+1
  have eq (x : ℕ) : raw (signal m r X Q H L c) I J x = Y (shift x) := by
    unfold raw Y; congr 1; funext u w; dsimp only [signal,shift]
    rw [show 4*(x+(bitSum I u+bitSum J w))+1 = 4*x+1+4*(bitSum I u+bitSum J w) by omega]
  unfold RawBound
  dsimp only
  apply le_trans (b:=∑ x ∈ range (8*2^m), Y x ^ h)
  · change (∑ x ∈ range (2*2^m), raw (signal m r X Q H L c) I J x ^ h) ≤ _
    simp_rw [eq]
    have inj : Function.Injective shift := by intro x y;unfold shift;omega
    rw [← sum_image (f:=fun x => Y x ^ h) inj.injOn]
    apply sum_le_sum_of_subset_of_nonneg
    · intro x hx; obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
      rw [mem_range] at *;unfold shift;omega
    · exact fun _ _ _ => pow_nonneg (trace4_nonneg _) _
  push_cast at ht
  apply ht.trans
  rw [show (m:ℝ)+4+1=m+5 by ring]
  have fee := wideFee_bound v.hl hp hh hu cl
  gcongr

#print axioms signal_trace
end LeastPrimeBitBounds.Narrow
