module

public import Stages

@[expose] public section

namespace GeodesicConsensus
open Real
noncomputable section

def weightPrice (K : ℕ) (c : ℝ) := ((K:ℝ)+1)*price c

def ell (x : ℝ) := 1 + log x/log 2

def bill (K : ℕ) (c : ℝ) := ((K:ℝ)+1)*(weightPrice K c)^4*ell (weightPrice K c)^2

variable {x c : ℝ} {K u : ℕ}

lemma weightPrice_ge (K : ℕ) (hc : c ∈ Set.Ioc (0:ℝ) 1) : 1 ≤ weightPrice K c := by
  unfold weightPrice
  nlinarith [price_ge hc,show (0:ℝ) ≤ K by positivity]

lemma ell_ge (hx : 1 ≤ x) : 1 ≤ ell x := by
  unfold ell
  exact le_add_of_nonneg_right (div_nonneg (Real.log_nonneg hx) (Real.log_nonneg (by norm_num)))

lemma ell_mono (hx : 0 < x) {y : ℝ} (le : x ≤ y) : ell x ≤ ell y := by
  exact add_le_add le_rfl (div_le_div_of_nonneg_right (Real.log_le_log hx le) (Real.log_nonneg (by norm_num)))

lemma ell_pow (u : ℕ) : ell (2^u) = (u:ℝ)+1 := by
  have p := Real.log_pos (show (1:ℝ) < 2 by norm_num)
  unfold ell; rw [Real.log_pow,mul_div_cancel_right₀ _ p.ne',add_comm]

/-- Keep both sides of the dyadic rounding: the lower side buys movement,
the upper side controls the fourth power in the final budget. -/
structure Window (u : ℕ) (x : ℝ) : Prop where
  large : 1 ≤ x
  lo : 2^16*x ≤ scale u
  hi : (scale u:ℝ) ≤ 2^17*x

lemma window_exists (hx : 1 ≤ x) : ∃ u, Window u x := by
  have e : ∃ u : ℕ, 2^16*x ≤ (scale u:ℝ) := by
    obtain ⟨n,hn⟩ := exists_nat_gt (2^16*x)
    exact ⟨n,hn.le.trans (by exact_mod_cast (show n ≤ scale n by have := scale_lower n; omega))⟩
  let u := Nat.find e
  have lo : 2^16*x ≤ (scale u:ℝ) := Nat.find_spec e
  refine ⟨u,hx,lo,?_⟩
  cases h : u with
  | zero => simp [scale]; linarith
  | succ v =>
    have p : v < Nat.find e := by change v < u; omega
    have prev : ¬2^16*x ≤ (scale v:ℝ) := Nat.find_min e p
    rw [show scale (v+1) = scale v*2 by simp [scale,pow_succ]]
    push_cast; linarith

lemma Window.logs (w : Window u x) : ell x ≤ (u:ℝ)+1 ∧ (u:ℝ)+1 ≤ 18*ell x := by
  have pos : 0 < x := by linarith [w.large]
  have low : x ≤ (2:ℝ)^u := by
    have lo := w.lo; unfold scale at lo; push_cast at lo; linarith
  have hi := w.hi; unfold scale at hi; push_cast at hi
  have q := Real.log_pos (show (1:ℝ) < 2 by norm_num)
  have upper := ell_mono (by positivity) hi
  rw [ell_pow] at upper
  have shift : ell (2^17*x) = 17+ell x := by
    unfold ell; rw [Real.log_mul (by norm_num) pos.ne',Real.log_pow,add_div,mul_div_cancel_right₀ _ q.ne']
    push_cast; ring
  rw [shift] at upper
  exact ⟨(ell_mono pos low).trans_eq (ell_pow u),by linarith [ell_ge w.large]⟩

lemma Window.fits (w : Window u (weightPrice K c)) (hc : c ∈ Set.Ioc (0:ℝ) 1) : ScaleFits u K c := by
  constructor
  · by_contra! no
    have zero : u = 0 := by omega
    have lo := w.lo; rw [zero] at lo; norm_num [scale] at lo; linarith [w.large]
  · refine le_trans ?_ w.lo
    have k : ((K/2:ℕ):ℝ) ≤ K := by exact_mod_cast Nat.div_le_self K 2
    unfold weightPrice
    nlinarith [price_ge hc,show (0:ℝ) ≤ K by positivity]

lemma Window.enough (w : Window u (weightPrice K c)) (hc : c ∈ Set.Ioc (0:ℝ) 1) :
    floorMass u/4 ≤ c := by
  have s := scale_pos u
  have s1 : (1:ℝ) ≤ scale u := by linarith [w.lo,w.large]
  have ds : (scale u:ℝ) ≤ depth u := by
    unfold depth; push_cast
    nlinarith [show 0 ≤ (scale u:ℝ)^2*u by positivity]
  have h : price c ≤ weightPrice K c := by
    unfold weightPrice; nlinarith [price_ge hc,show (0:ℝ) ≤ K by positivity]
  have p := hc.1
  have cost := w.lo
  have log2 : (1:ℝ)/2 ≤ log 2 := by
    have z := inner_log (by norm_num : (0:ℝ) < 1/2) le_rfl
    rw [one_div,Real.log_inv] at z; linarith
  have bound : floorMass u ≤ c := by
    rw [← Real.log_le_log_iff (floorMass_pos u) p]
    unfold floorMass; rw [Real.log_pow,one_div,Real.log_inv]
    unfold price at h; rw [one_div,Real.log_inv] at h
    nlinarith [w.large]
  linarith

lemma floorMass_half (u : ℕ) : floorMass u ≤ 1/2 := by
  simpa only [floorMass,pow_one] using pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num) (show 1 ≤ depth u from depth_pos u)

lemma stage_width (u : ℕ) : stageCost u ≤ 2^45*(scale u)^4*(u+1)^2 := by
  have h : 1 ≤ depth u := depth_pos u
  have m : 1 ≤ scale u := by have := scale_lower u; omega
  have sm : depth u ≤ depth u*scale u := by simpa using Nat.mul_le_mul_left (depth u) m
  have sh : scale u ≤ depth u*scale u := by simpa using Nat.mul_le_mul_right (scale u) h
  have sign : signCost u ≤ 64*depth u*scale u := by unfold signCost; nlinarith
  have bound : 192 ≤ batches u := by unfold batches; nlinarith
  have step : stageCost u ≤ batches u*(256*depth u*scale u) := by
    unfold stageCost amplificationCost
    have b : 192*signCost u ≤ batches u*signCost u := Nat.mul_le_mul_right _ bound
    have e : depth u+signCost u+signCost u ≤ 256*depth u*scale u := by nlinarith only [sign,sm,h]
    exact (Nat.add_le_add_left b _).trans (by rw [← Nat.mul_add]; exact Nat.mul_le_mul_left _ e)
  refine step.trans_eq ?_
  unfold batches depth; ring

lemma Window.cost (w : Window u (weightPrice K c)) :
    (↑((K+1)*stageCost u):ℝ) ≤ 2^139*bill K c := by
  have e : (stageCost u:ℝ) ≤ 2^45*(scale u:ℝ)^4*((u:ℝ)+1)^2 := by exact_mod_cast stage_width u
  have p : 0 < weightPrice K c := by linarith [w.large]
  have q : 0 < ell (weightPrice K c) := by linarith [ell_ge w.large]
  push_cast
  refine (mul_le_mul_of_nonneg_left e (by positivity : 0 ≤ (K:ℝ)+1)).trans ?_
  calc
    _ ≤ ((K:ℝ)+1)*(2^45*(2^17*weightPrice K c)^4*(18*ell (weightPrice K c))^2) := by
      gcongr
      · exact w.hi
      · exact w.logs.2
    _ ≤ _ := by
      unfold bill
      linarith only [show 0 ≤ ((K:ℝ)+1)*(weightPrice K c)^4*ell (weightPrice K c)^2 by positivity]

end
end GeodesicConsensus
