module
public import RankWitness
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr

@[expose] public section
namespace DivisorProfiles
open Finset Real Filter GrowingBudget
open scoped Classical
noncomputable section
variable {m s k b : ℕ} {S : Finset (Fin m)} {η ε : ℝ}

def Balanced (η : ℝ) (S : Finset (Fin m)) :=
  η*m ≤ S.card ∧ η*m ≤ (Sᶜ).card

def primality (x : Input m) := decide (value x).Prime

def divisor (x : Input m) := !(rough (2^((m+1)/6)) x)

/-- Bounds on *every* real approximant and *every* public lottery over
protocols. `m+1` counts the leading bit as in the paper. -/
def Hard (S : Finset (Fin m)) (ε : ℝ) (k : ℕ) (f : Input m → Bool) :=
  (∀ M : Matrix (Bits Sᶜ) (Bits S) ℝ, Near ε (table S f) M → 2^k ≤ M.rank) ∧
  (∀ b (M : Bits Sᶜ → Bits S → ℝ), Public b M → Near ε (table S f) M → k ≤ b)

private theorem primetest (hm : 2^64 ≤ m+1) : PrimeTest (primality (m := m)) ∧
    PrimeTest (rough (2^((m+1)/6)) (m := m)) := by
  have h := rough_prime (threshold hm).2
  refine ⟨⟨fun x hx => decide_eq_true hx,fun x hx => ?_⟩,⟨h,fun x hx => ?_⟩⟩
  · simpa only [rough,decide_eq_true_eq] using h x (of_decide_eq_true hx)
  · simpa only [rough,decide_eq_true_eq] using hx

private theorem hard_of_mix {f : Input m → Bool} (he : 0 ≤ ε) (hu : ε < 1/2)
    (h : ∀ b ≤ k+1, ∀ M, Mix b M → Near (2*ε/(1+2*ε)) (table S f) M → False) :
    Hard S ε k f := by
  constructor
  · intro M near
    by_contra! le
    obtain ⟨N,hN,err⟩ := rescale ((RankLE.of_matrix M).mono le.le) he near
    exact h _ le_rfl N hN err
  · intro b M hp hn
    by_contra! le
    refine h b (by omega) M hp.mix fun x y => (hn x y).trans ?_
    rw [le_div_iff₀ (by linarith)]
    nlinarith

private theorem parameters {d H : ℕ} (hd : 16384 ≤ d) (hη : 512 ≤ η*d) (he : 0 < η)
    (hH : 1 ≤ H) (h : Balanced η S) (hm : (1000*d)^2 + d*(600*d+4*H) ≤ m) :
    ∃ A B : Finset (Fin m), Fits A B (m/d) ∧ A ⊆ Sᶜ ∧ B ⊆ S ∧
      m+1 ≤ (2*d)*(m/d) ∧ 300*(2*d) ≤ m/d ∧ H*((m+1)/(8*d*H)+3) ≤ m/d := by
  let s := m/d
  have hd' : 0 < d := by omega
  have fit : d*s ≤ m := Nat.mul_div_le _ _
  have lo : 600*d+4*H ≤ s := (Nat.le_div_iff_mul_le hd').mpr (by rw [mul_comm]; omega)
  have up : m < (s+1)*d := (Nat.div_lt_iff_lt_mul hd').mp (Nat.lt_succ_self s)
  have nm : m+1 ≤ (2*d)*s := by rw [Nat.succ_mul,mul_comm s] at up; rw [mul_assoc]; nlinarith
  have right : (512:ℝ)*s ≤ η*m := by
    have t : (d:ℝ)*s ≤ m := by exact_mod_cast fit
    exact (mul_le_mul_of_nonneg_right hη (by positivity : 0 ≤ (s:ℝ))).trans
      (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left t he.le)
  obtain ⟨A,ha,ea⟩ := exists_subset_card_eq (by exact_mod_cast right.trans h.2 : 512*s ≤ (Sᶜ).card)
  obtain ⟨B,hb,eb⟩ := exists_subset_card_eq (by exact_mod_cast right.trans h.1 : 512*s ≤ S.card)
  refine ⟨A,B,⟨Disjoint.mono ha hb disjoint_compl_left,ea,eb,by omega,
    (Nat.mul_le_mul_right s hd).trans fit,?_⟩,ha,hb,nm,by omega,?_⟩
  · have sq0 : (1000*(d:ℝ))^2 ≤ m := by exact_mod_cast (show (1000*d)^2 ≤ m by omega)
    have sm := (Real.le_sqrt (by positivity) (by positivity)).mpr sq0
    have mid : 1000*(d:ℝ)*√(m:ℝ) ≤ m := by
      simpa only [← sq,sq_sqrt (Nat.cast_nonneg m)] using mul_le_mul_of_nonneg_right sm (sqrt_nonneg (m:ℝ))
    have hi : (m:ℝ)+1 ≤ 2*d*(s:ℝ) := by exact_mod_cast nm
    have lm := Real.log_le_rpow_div (by positivity : 0 ≤ (m:ℝ)) (by norm_num : (0:ℝ) < 1/2)
    rw [← Real.sqrt_eq_rpow] at lm
    apply le_of_mul_le_mul_left _ (show 0 < (d:ℝ) by positivity)
    change (d:ℝ)*(48*log m) ≤ d*(s:ℝ)
    linarith only [mid,hi,mul_le_mul_of_nonneg_left lm (Nat.cast_nonneg d),
      mul_nonneg (Nat.cast_nonneg d) (sqrt_nonneg (m:ℝ))]
  · let r := (m+1)/(8*d*H)
    have tmp := (Nat.div_mul_le_self (m+1) (8*d*H)).trans nm
    have mul : 4*(H*r) ≤ s := by
      apply Nat.le_of_mul_le_mul_left _ (show 0 < 2*d by omega)
      exact le_trans (le_of_eq (show 2*d*(4*(H*r)) = r*(8*d*H) by ring)) tmp
    change H*(r+3) ≤ s
    rw [mul_add]; omega

/-- Uniform in the placement of the free digits, including scattered
positions. The existential integer is the reciprocal exponential rate. -/
theorem balanced_rank_and_communication (hη : 0 < η) (_hu : η < 1/2) (he : 0 ≤ ε) (hu : ε < 1/2) :
    ∃ C : ℕ, 0 < C ∧ ∀ᶠ m : ℕ in atTop, ∀ S : Finset (Fin m), Balanced η S →
      Hard S ε ((m+1)/C) divisor ∧ Hard S ε ((m+1)/C) primality := by
  obtain ⟨d₀,hd₀⟩ := exists_nat_gt (512/η)
  let d := d₀ + 16384
  have hd : 16384 ≤ d := by unfold d; omega
  have hη' : 512 ≤ η*d := by
    have a := (div_lt_iff₀ hη).mp hd₀
    rw [mul_comm]
    exact a.le.trans (mul_le_mul_of_nonneg_right
      (show (d₀:ℝ) ≤ d by exact_mod_cast Nat.le_add_right d₀ 16384) hη.le)
  let δ := 2*ε/(1+2*ε)
  have hδ : δ < 1/2 := (div_lt_iff₀ (by linarith : 0 < 1+2*ε)).mpr (by linarith)
  have hδ' : 0 ≤ δ := by unfold δ; positivity
  obtain ⟨H,hH,amp⟩ := amplify hδ' hδ (by positivity : 0 < 1/(300*((2*d:ℕ):ℝ)))
  refine ⟨8*d*H,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop ((1000*d)^2+d*(600*d+4*H)),eventually_ge_atTop (2^64)] with m hm hm' S hS
  obtain ⟨A,B,h,ha,hb,hn,hs,lim⟩ := parameters hd hη' hη hH hS hm
  let k := (m+1)/(8*d*H)
  have stop {f : Input m → Bool} (hf : PrimeTest f) {b : ℕ} (le : b ≤ k+2)
      {M} (hm : Mix b M) (near : Near δ (table S f) M) : False := by
    obtain ⟨U,hmix,hnear⟩ := amp hm near
    have lt := obstruction h ha hb (by omega : 1 ≤ 2*d) hn hs hf hmix hnear
    exact lt.not_ge ((Nat.mul_le_mul_left H (show b+1 ≤ k+3 by omega)).trans lim)
  have primeh : 2^64 ≤ m+1 := le_trans hm' (Nat.le_succ m)
  obtain ⟨hp,hr⟩ := primetest primeh
  constructor
  · apply hard_of_mix he hu
    intro b le M hm near
    have err := near.flip
    simp only [table,divisor,Bool.not_not] at err
    exact stop hr (b := b+1) (by change b ≤ k+1 at le; omega) hm.flip err
  · exact hard_of_mix he hu fun b le _ hm near => stop hp (le.trans (Nat.le_succ _)) hm near

#print axioms balanced_rank_and_communication
end
end DivisorProfiles
