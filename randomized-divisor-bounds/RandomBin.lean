module
public import RandomNumerics
public import SignedCharge
public import AdaptiveExtraction
public import PrimeMoment

@[expose] public section
noncomputable section
namespace RandomizedDivisorBounds
open Real Finset GrowingBudget AdaptiveDivisorBounds LeastPrimeBitBounds

variable {m h k T W : ℕ} {C : Type} [Fintype C]

theorem marked (hk : 8 ≤ k) (ht : T+2*m ≤ k*m) (hm : (k:ℝ)^2 ≤ m*(q k)^(4*k^2))
    (hW : log W * (k:ℝ)^2 ≤ m*(q k)^(4*k^2)/2^32) : Marked m W k T := by
  intro P H hs hH
  obtain ⟨S,hs',hm',hr⟩ := marked_cover P H hs hk ht hm hH hW
  refine ⟨S,hs',hm',fun Q hQ => ?_⟩
  obtain ⟨sub,A,B,z,U,V,hd,hlo,ho,hb,hhi,hu,hv,eq⟩ := hr Q hQ
  exact ⟨sub,A,B,z,U,V,⟨hd,hlo,ho,hb,hhi⟩,hu,hv,eq⟩

namespace Valid
variable (v : Valid m k h)
include v

lemma bin_bounds :
    let d := depth m h
    let Q := bin d
    let R := 2^(d-1)
    0 < Q.card ∧ R ≤ 2^((m+1)/6) ∧
    ∀ p ∈ Q, Nat.Prime p ∧ p ≤ 2^d ∧ p ≤ 2^((m+1)/6) ∧ R < p ∧
      2*(p:ℝ)^2*R^4 ≤ (2:ℝ)^m ∧ |coeff Q p| ≤ 6*m := by
  intro d Q R
  have hd : 21 ≤ d := v.depth_bounds.1
  have hd' : 128*h*d ≤ m := v.depth_bounds.2.1
  have he : 128*d ≤ m := by have := v.hh; nlinarith
  have hd6 : d ≤ (m+1)/6 := by omega
  have dens : R ≤ 3*d*Q.card := by
    have e := dyadic_density (d-1) (by omega)
    rw [Nat.sub_add_cancel (show 1 ≤ d by omega)] at e
    exact e
  have hp : 0 < R := by unfold R; positivity
  have hQ : 0 < Q.card := Nat.pos_of_ne_zero fun e => by rw [e,mul_zero] at dens; omega
  have pR : R ≤ 2^d := Nat.pow_le_pow_right (by decide) (by omega)
  have p2 := Nat.pow_le_pow_right (by decide : 0 < 2) hd6
  refine ⟨hQ,pR.trans p2,?_⟩
  intro p h
  obtain ⟨hi,pr⟩ := mem_filter.mp h
  obtain ⟨h1,h2⟩ := mem_Ioc.mp hi
  have eq : 2*R = 2^d := by unfold R; rw [← pow_succ',Nat.sub_add_cancel (by omega)]
  have h3 : p ≤ 2^d := h2.trans_eq eq
  refine ⟨pr,h3,h3.trans p2,h1,?_,?_⟩
  · have hle : 2*p^2*R^4 ≤ 2^m := by
      calc
        _ ≤ 2*(2^d)^2*(2^d)^4 := by gcongr
        _ = 2^(1+d*2+d*4) := by rw [pow_add,pow_add,pow_one,pow_mul,pow_mul]
        _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)
    exact_mod_cast hle
  · rw [coeff,abs_of_nonneg (by positivity),div_le_iff₀ (by positivity)]
    exact_mod_cast (show p ≤ 6*m*Q.card by
      have hq : d*Q.card ≤ m*Q.card := Nat.mul_le_mul_right _ (by omega)
      change p ≤ 2*R at h2
      nlinarith)

lemma trace_bin :
    let d := depth m h
    let Q := bin d
    let R := 2^(d-1)
    TraceEstimate m k h (fun n => test Q (coeff Q) n * square R n) := by
  intro d Q R A B ha
  let U := Nat.primesLE R
  have hu (p) (hp : p ∈ U) := Nat.prime_of_mem_primesLE hp
  have hq := v.bin_bounds.2.2
  have hp : ∀ p ∈ Q, Nat.Prime p ∧ p ≤ 2^d := fun p h => ⟨(hq p h).1,(hq p h).2.1⟩
  have dj : Disjoint Q U := disjoint_left.mpr fun p h h' =>
    (hq p h).2.2.2.1.not_ge (Nat.le_of_mem_primesLE h')
  have hl (a) (h : a ∈ support R) : a ⊆ U ∧ periodOf a ≤ R := by
    exact ⟨fun p h' => Nat.mem_primesLE.mpr ((support_spec h).1 p h').symm,(support_spec h).2⟩
  have hv : ∀ p ∈ Q ∪ U, Nat.Prime p ∧ p ≤ 2^m := by
    intro p h
    have e : 2^((m+1)/6) ≤ (2:ℕ)^m := Nat.pow_le_pow_right (by decide) (by omega)
    rcases mem_union.mp h with h|h
    · exact ⟨(hq p h).1,(hq p h).2.2.1.trans e⟩
    · exact ⟨hu p h,(Nat.le_of_mem_primesLE h).trans (v.bin_bounds.2.1.trans e)⟩
  have hp' (p) (ht : p ∈ Q) : |coeff Q p| ≤ 6*m ∧ (R:ℝ) ≤ p :=
    ⟨(hq p ht).2.2.2.2.2,by exact_mod_cast (hq p ht).2.2.2.1.le⟩
  have h1 := mixed_moment A B ha.1 ha.2.2.1 (show 0 < h by have := v.hh; omega) Q U hp hu dj
    (support R) hl (support_card R) (coeff Q) (fun _ => 1) (by simp) (6*m) R
    (by linarith [v.hm_small.2]) (by unfold R; positivity) hp' 1 (2*2^m) (by decide)
  apply v.collect ha (G := fee (Q ∪ U) h (6*m)) (v.sieve_factor _ hv)
  simpa only [raw,square,one_mul,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_one,d,R] using h1

lemma charged (P : RandomBP m W C) {Y : Finset (Input m)} {ε : ℝ}
    (hsep : P.Separates T Y (forbidden m) ε) (hY : Disjoint Y (forbidden m))
    (ht : T+2*m ≤ k*m) (hm : (k:ℝ)^2 ≤ m*(q k)^(4*k^2))
    (hW : log W * (k:ℝ)^2 ≤ m*(q k)^(4*k^2)/2^32) :
    (1-ε) * density Y / 2 ≤ small m k + 2*k *
      (ε * positiveDensity m (bin (depth m h)) (2^(depth m h-1)) + lossRate m k) := by
  obtain ⟨hq,hr,hQ⟩ := v.bin_bounds
  exact signed_tradeoff P hsep hY (marked v.hk ht hm hW) v.hk hq (by positivity) hr
    (fun p h => ⟨(hQ p h).1,(hQ p h).2.2.1⟩) v.hh v.scale v.trace_bin

/-- Equation (6), under an explicit size threshold for the additive loss. -/
theorem density_tradeoff (P : RandomBP m W C) {Y : Finset (Input m)} {ε : ℝ}
    (hsep : P.Separates T Y (forbidden m) ε) (hY : Disjoint Y (forbidden m))
    (ht : T+2*m ≤ k*m) (hm : (k:ℝ)^2 ≤ m*(q k)^(4*k^2))
    (hW : log W * (k:ℝ)^2 ≤ m*(q k)^(4*k^2)/2^32) (hy : small m k ≤ density Y / 8) :
    ((1-ε)/2 - 1/8) * density Y ≤ 2*k *
      (ε * positiveDensity m (bin (depth m h)) (2^(depth m h-1)) + (2:ℝ)^(-s0 m k/128)) := by
  have he : lossRate m k ≤ (2:ℝ)^(-s0 m k/128) := by
    rw [lossRate,rpow_def_of_pos (by norm_num : (0:ℝ) < 2),exp_le_exp]
    linarith only [mul_nonneg ((exp_pos _).le.trans v.half_le) (by positivity : 0 ≤ log 2)]
  linarith only [v.charged P hsep hY ht hm hW,hy,
    mul_le_mul_of_nonneg_left he (show (0:ℝ) ≤ 2*k by positivity)]

/-- The finite error/density tradeoff applies to the actual randomized
program with no assumptions on gap inputs or on the rectangles it selects. -/
theorem tradeoff (P : RandomBP m W C) {Y : Finset (Input m)} {ε : ℝ}
    (hε : 0 ≤ ε) (hsep : P.Separates T Y (forbidden m) ε) (hY : Disjoint Y (forbidden m))
    (ht : T+2*m ≤ k*m) (hm : (k:ℝ)^2 ≤ m*(q k)^(4*k^2))
    (hW : log W * (k:ℝ)^2 ≤ m*(q k)^(4*k^2)/2^32) :
    (1-ε) * density Y / 2 ≤ small m k + 2*k * (3*ε/normFactor (2^(depth m h-1)) + small m k) := by
  have hs := (exp_pos _).le.trans v.half_le
  have hl : lossRate m k ≤ small m k := by
    apply exp_le_exp.mpr
    nlinarith only [hs,mul_le_mul_of_nonneg_left half_le_log_two hs]
  obtain ⟨hq,_,hQ⟩ := v.bin_bounds
  have hg : 0 < normFactor (2^(depth m h-1)) := zero_lt_one.trans_le (norm_one (by positivity))
  have hp : positiveDensity m (bin (depth m h)) (2^(depth m h-1)) ≤ 3/normFactor (2^(depth m h-1)) := by
    rw [positiveDensity,div_le_iff₀ (by positivity)]
    apply le_trans (positive_mass (fun p t => ⟨(hQ p t).1,(hQ p t).2.2.2.1,(hQ p t).2.2.2.2.1⟩)
      hq (by positivity))
    exact le_of_eq (by field_simp)
  apply (v.charged P hsep hY ht hm hW).trans
  rw [mul_comm 3 ε,mul_div_assoc]
  gcongr

lemma norm_size : (m:ℝ) ≤ 2048*h*normFactor (2^(depth m h-1)) := by
  let d := depth m h
  have hd : 21 ≤ d := v.depth_bounds.1
  have he := norm_lower (R := 2^(d-1)) (by positivity)
  rw [Nat.cast_pow,Nat.cast_ofNat,log_pow,Nat.cast_sub (by omega),Nat.cast_one] at he
  have hp : (21:ℝ) ≤ d := by exact_mod_cast hd
  have hn : (d:ℝ) ≤ 8*normFactor (2^(d-1)) := by
    nlinarith only [he,hp,mul_le_mul_of_nonneg_left half_le_log_two (show 0 ≤ (d:ℝ)-1 by linarith)]
  have hm : (m:ℝ) ≤ 256*h*d := by exact_mod_cast v.depth_bounds.2.2.1
  change _ ≤ 2048*h*normFactor (2^(d-1))
  linarith only [hm,mul_le_mul_of_nonneg_left hn (Nat.cast_nonneg (α:=ℝ) h)]

end Valid
#print axioms Valid.trace_bin
#print axioms Valid.density_tradeoff
#print axioms Valid.tradeoff
end RandomizedDivisorBounds
