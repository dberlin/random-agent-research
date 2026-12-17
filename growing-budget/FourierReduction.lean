module

public import Parameters
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Positivity

@[expose] public section
noncomputable section
namespace GrowingBudget
open Real Filter Finset

/-- The raw fourth-trace estimate of the frequency expansion, before
Markov or any parameter simplification. The overhead constant `C` is
independent of the dimensions, lift, moment order and placement. -/
def FourierEstimate (C : ℝ) (m : ℕ) :=
  ∀ (A B : Finset (Fin m)) (h : ℕ),
    let t := copies A.card B.card
    let d := binExp m t h
    Disjoint A B → 0 < A.card → A.card ≤ B.card → 0 < h → 2*h*B.card ≤ d → 21 ≤ d →
    ∑ z : Input m, (trace4 (lifted A B z (bin d) t))^h ≤
      (2:ℝ)^m * exp (2*((t:ℝ)*A.card+B.card)*h*log 2) * exp (C*t*h*log m) *
        (exp (-(h*(B.card:ℝ)/8*log 2)) + exp (((B.card:ℝ)-d)*log 2))

lemma bin_properties {m t h : ℕ} (ht : 1 ≤ t) (hh : 1 ≤ h)
    (hd : 21 ≤ binExp m t h) :
    (2^(binExp m t h-1) ≤ 3 * binExp m t h * (bin (binExp m t h)).card) ∧
    ∀ q ∈ bin (binExp m t h), q.Prime ∧ q ≤ 2^((m+1)/6) := by
  let d := binExp m t h
  have dp : 21 ≤ d := hd
  constructor
  · have h := dyadic_density (d-1) (by omega)
    rw [Nat.sub_add_cancel (show 1 ≤ d by omega)] at h
    exact h
  intro q hq
  obtain ⟨h₁,h₂⟩ := mem_filter.mp hq
  refine ⟨h₂,(mem_Ioc.mp h₁).2.trans ?_⟩
  have hmul : 16 ≤ 16*t*h := by nlinarith
  have hs : d*(16*t*h) ≤ m := Nat.div_mul_le_self _ _
  have he : d ≤ (m+1)/6 := by
    have := Nat.mul_le_mul_left d hmul
    omega
  change 2*2^(d-1) ≤ 2^((m+1)/6)
  rw [mul_comm, ← pow_succ, Nat.sub_add_cancel (show 1 ≤ d by omega)]
  exact Nat.pow_le_pow_right (by decide) he

lemma absorb_overhead {C l b t h : ℝ} (hc : 0 ≤ C) (hl : 10^11 * (C+1) ≤ l)
    (hb : exp (l/2) ≤ b) (ht : t ≤ 2^18*l) (hh : 1 ≤ h) :
    C*t*h*l + log 2 ≤ h*b*log 2 / 24 := by
  have hp : 1 ≤ l := by linarith
  have base : (l/6)^3 ≤ exp (l/2) := by
    rw [show l/2 = (3:ℕ)*(l/6) by push_cast; ring,exp_nat_mul]
    exact pow_le_pow_left₀ (by linarith) (by linarith [add_one_le_exp (l/6)]) _
  have hC : C*t*l + 1 ≤ b/48 := by
    have h₁ := mul_le_mul_of_nonneg_right hl (sq_nonneg l)
    have h₂ := mul_le_mul_of_nonneg_right ht (show 0 ≤ C*l by nlinarith)
    nlinarith only [h₁,h₂,base.trans hb,show 1 ≤ l^2 by nlinarith,mul_nonneg hc (sq_nonneg l)]
  have hbp : 0 < b := (exp_pos _).trans_le hb
  nlinarith only [mul_le_mul_of_nonneg_left hC (show 0 ≤ h by linarith),hh,log_two_le,
    mul_le_mul_of_nonneg_left half_le_log_two (show 0 ≤ h*b by positivity)]

lemma combine_frequencies {C l a b t h d : ℝ} (hb : 0 ≤ b) (hh : 1 ≤ h)
    (hd : 2*h*b ≤ d) (hover : C*t*h*l + log 2 ≤ h*b*log 2/24) :
    exp (2*(t*a+b)*h*log 2) * exp (C*t*h*l) *
      (exp (-(h*b/8*log 2)) + exp ((b-d)*log 2)) ≤
      exp ((2*(t*a+b)-b/12)*h*log 2) := by
  have e : exp ((b-d)*log 2) ≤ exp (-(h*b/8*log 2)) := by
    apply exp_le_exp.mpr
    rw [← neg_mul]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    nlinarith
  apply (mul_le_mul_of_nonneg_left (add_le_add_right e _) (by positivity)).trans
  rw [← two_mul, ← exp_log (show (0:ℝ) < 2 by norm_num)]
  simp only [log_exp]
  rw [← exp_add, ← exp_add, ← exp_add, exp_le_exp]
  linarith

/-- Uniformly in `K` and in the whole scale interval, the frequency
estimate has enough slack to pay the polynomial prefactor and bad bins. -/
theorem eventual_moments {C : ℝ} (hc : 0 ≤ C)
    (hf : ∀ᶠ m : ℕ in atTop, FourierEstimate C m) :
    ∀ᶠ m : ℕ in atTop, ∀ K : ℝ, 1 ≤ K → tower K < m →
      ∀ s, InRange K s → s.MomentEstimate m := by
  have ht := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [hf,ht.eventually (eventually_ge_atTop (10^11*(C+1)))] with m hF hl K hk hm s hr A B ha
  change 10^11*(C+1) ≤ log m at hl
  let t := copies A.card B.card
  let h := s.h
  let d := binExp m t h
  have large := ha.large hk hr hm
  have ha' : 21 ≤ A.card := by
    exact_mod_cast (show (21:ℝ) ≤ A.card by linarith [add_one_le_exp (log m/2)])
  have hp : 0 < A.card := by omega
  have hba := ha.order
  have hb : exp (log m / 2) ≤ (B.card:ℝ) := large.trans (by exact_mod_cast hba)
  obtain ⟨ht',_,hta,htr⟩ := ha.copies_bounds hp
  have hh : 1 ≤ h := s.h_pos
  have hd : 2*h*B.card ≤ d := ha.bin_large hk hr hm
  have hd' : 21 ≤ d := by nlinarith
  have hbprop := bin_properties ht' hh hd'
  refine ⟨bin d,t,hbprop.2,hta,?_⟩
  have hx : (t:ℝ) ≤ 2^18*log m := by
    have hup : (t:ℝ) ≤ 2^17*s.H := by exact_mod_cast htr
    linarith [range_lower hk hr,range_upper hk hr hm,Nat.cast_nonneg (α := ℝ) s.H]
  have hh' : (1:ℝ) ≤ h := by exact_mod_cast hh
  have hd'' : 2*(h:ℝ)*B.card ≤ d := by exact_mod_cast hd
  have hov := absorb_overhead hc hl hb hx hh'
  apply (hF A B h ha.disjoint hp hba hh hd hd').trans
  rw [mul_assoc ((2:ℝ)^m),mul_assoc ((2:ℝ)^m)]
  exact mul_le_mul_of_nonneg_left (combine_frequencies (by positivity) hh' hd'' hov) (by positivity)

/-- Polynomial-size deadline theorem reduced to the unaggregated
restriction and Fourier inputs. All asymptotic limits and logs in the
conclusion refer to the full bit length, including the leading bit. -/
theorem asymptotic_deadline
    (restriction : ∀ᶠ m : ℕ in atTop, ∀ K : ℝ, 1 ≤ K → tower K < m → RestrictionEstimate m K)
    (fourier : ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ m : ℕ in atTop, FourierEstimate C m) (d : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ {N T : ℕ} (P : Program n N),
      N ≤ n^d → P.TestsPrimes T →
      (1 / 10^14 : ℝ) * (n * log (log n) / (log (log (log n)))^2) ≤ T := by
  obtain ⟨C,hc,hf⟩ := fourier
  exact Program.full_width_lower_bound restriction (eventual_moments hc hf) d

#print axioms bin_properties
#print axioms eventual_moments
#print axioms asymptotic_deadline
end GrowingBudget
