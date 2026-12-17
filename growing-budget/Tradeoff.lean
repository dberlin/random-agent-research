module

public import FirstHit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
namespace GrowingBudget
open Real Finset Filter

def segments (K : ℝ) : ℕ := 2 ^ depth K
def width (K : ℝ) (m : ℕ) : ℕ := ⌈K * m / segments K⌉₊

/-- `u ≤ p ≤ √u`, with `u=2^(-2^(12H))`. -/
def InRange (K : ℝ) (s : Scale) := s.H = cap K ∧
  exp (12 * (s.H:ℝ) * log 2) * log 2 / 2 ≤ -log s.p ∧
  -log s.p ≤ exp (12 * (s.H:ℝ) * log 2) * log 2

/-- The remaining list problem: find one-sided variation, before the
choice of `B`. The scale must be chosen before the exception. There is
no graph, primality assumption or conclusion about a product here. -/
def ListEstimate (m : ℕ) (K : ℝ) :=
  ∀ L : Lists m (segments K) (width K m), L.domain.Nonempty →
    log ((2:ℝ)^m / L.domain.card) ≤ log (K*m+1) +
      ((segments K:ℝ)+1) * ((m:ℝ) / tower K * log 2) →
    ∃ s : Scale, InRange K s ∧ ∀ E : Finset (Input m),
      (E.card:ℝ) ≤ (2:ℝ)^m * exp (-(s.rate*m*log 2)) → Nonempty (Cells L s E)

namespace Program
variable {m N T : ℕ} {K : ℝ} (P : Program m N)

lemma inverse_density_nonneg (hne : (P.accepted T).Nonempty) :
    0 ≤ log ((2:ℝ)^m / (P.accepted T).card) := by
  have hp : 0 < ((P.accepted T).card:ℝ) := by exact_mod_cast card_pos.mpr hne
  apply log_nonneg
  rw [one_le_div hp]
  exact_mod_cast (show (P.accepted T).card ≤ 2^m by simpa [Input] using card_le_univ (P.accepted T))

/-- A nonempty sound program cannot have a zero-length source-to-sink path. -/
theorem cost_one (hm : 5 ≤ m) (hs : P.Sound T) (hne : (P.accepted T).Nonempty) :
    1 ≤ P.cost T := by
  have hne' : P.source ≠ P.sink := by
    intro he
    let x := digits m 0
    have acc : P.Accept T x := ⟨[], he ▸ Path.nil _, by simp [Hits], Nat.zero_le _⟩
    apply hs _ acc 2 Nat.prime_two (by
      exact (pow_one 2).symm.le.trans (Nat.pow_le_pow_right (by decide) (by omega)))
    simp [x,value]
    omega
  have hN : 2 ≤ N := by omega
  have hn := log_le_log (by norm_num : (0:ℝ) < 2) (show (2:ℝ) ≤ N by exact_mod_cast hN)
  unfold cost
  rw [le_div_iff₀ (by positivity : 0 < log 2)]
  linarith [P.inverse_density_nonneg hne]

lemma fiber_deficiency {r : ℕ} {H : Finset (Input m)} (ht : (T:ℝ) ≤ K*m)
    (hne : (P.accepted T).Nonempty) (hcost : P.cost T < (m:ℝ) / tower K)
    (hcard : (P.accepted T).card ≤ ((T+1)*N^(r+1))*H.card) :
    H.Nonempty ∧ log ((2:ℝ)^m / H.card) ≤ log (K*m+1) +
      ((r:ℝ)+1) * ((m:ℝ) / tower K * log 2) := by
  have hH := (Nat.pos_of_mul_pos_left ((card_pos.mpr hne).trans_le hcard))
  have hH' : 0 < (H.card:ℝ) := by exact_mod_cast hH
  have hN : 0 < (N:ℝ) := by exact_mod_cast Nat.zero_lt_of_lt P.source.isLt
  have hA : 0 < ((P.accepted T).card:ℝ) := by exact_mod_cast card_pos.mpr hne
  have he : ((P.accepted T).card:ℝ) ≤ ((T:ℝ)+1)*N^(r+1)*H.card := by exact_mod_cast hcard
  have hh := log_le_log hA he
  rw [log_mul (by positivity) hH'.ne', log_mul (by positivity) (by positivity),log_pow] at hh
  push_cast at hh
  have hinv := P.inverse_density_nonneg hne
  unfold cost at hcost
  rw [div_lt_iff₀ (by positivity : 0 < log 2)] at hcost
  have hnc : log N ≤ m / tower K * log 2 := by linarith
  have hstep := log_le_log (show 0 < (T:ℝ)+1 by positivity) (add_le_add_left ht 1)
  refine ⟨card_pos.mp hH,?_⟩
  rw [log_div (by positivity) hH'.ne']
  rw [log_div (by positivity) hA.ne'] at hcost
  nlinarith only [hh,hcost,hstep,mul_le_mul_of_nonneg_left hnc (Nat.cast_nonneg (α := ℝ) r)]

/-- Finite reduction of Theorem 1 to a one-sided list estimate and a
fixed-position arithmetic moment estimate. Both hypotheses are independent
of the program; neither asks for a branching-program lower bound. -/
theorem tradeoff (hm : 5 ≤ m) (ht : (T:ℝ) ≤ K*m)
    (hs : P.Sound T) (hne : (P.accepted T).Nonempty)
    (lists : tower K < m → ListEstimate m K)
    (moments : tower K < m → ∀ s, InRange K s → s.MomentEstimate m) :
    (m:ℝ) / tower K ≤ P.cost T := by
  by_contra! small
  have hlarge : tower K < (m:ℝ) :=
    (one_lt_div (show 0 < tower K from exp_pos _)).mp ((P.cost_one hm hs hne).trans_lt small)
  have hr : 0 < segments K := by unfold segments; positivity
  have hw : T ≤ segments K * width K m := by
    have hh := (div_le_iff₀ (show (0:ℝ) < segments K by positivity)).mp
      (Nat.le_ceil (K*m / segments K))
    change K*m ≤ (width K m:ℝ)*segments K at hh
    rw [mul_comm (width K m:ℝ)] at hh
    exact_mod_cast ht.trans hh
  obtain ⟨t,v,H,ht',hsrc,hsink,hfit,hcount⟩ := P.common_cut hr hw hne
  obtain ⟨hne',hsmall⟩ := P.fiber_deficiency ht hne small hcount
  obtain ⟨L,hL,paths⟩ := decision_lists H hfit
  subst H
  obtain ⟨s,hrange,hsucc⟩ := lists hlarge L hne' hsmall
  obtain ⟨C⟩ := hsucc _ (s.exceptional_bound P hs (moments hlarge s hrange))
  obtain ⟨z,A,B,hz,ha,hprod⟩ := C.rectangle paths hsrc hsink ht'
  exact s.not_product P A B ha hz hprod

/-- The asymptotic implication in full bit length `n=m+1`. Polynomial
size, completeness on all `n`-bit primes and soundness are eventual; the
constant and the threshold are uniform in the program and deadline. -/
theorem growing_budget
    (lists : ∀ᶠ m : ℕ in atTop, ∀ K : ℝ, 1 ≤ K → tower K < m → ListEstimate m K)
    (moments : ∀ᶠ m : ℕ in atTop, ∀ K : ℝ, 1 ≤ K → tower K < m →
      ∀ s, InRange K s → s.MomentEstimate m)
    (d : ℕ) : ∀ᶠ m : ℕ in atTop, ∀ {N T : ℕ} (P : Program m N),
      N ≤ (m+1)^d → P.Complete T → P.Sound T → rateConstant * timeScale (m+1) ≤ T := by
  filter_upwards [lists,moments,polynomial_time_lower_bound d,eventually_ge_atTop 20]
    with m hL hM hinv hm N T P hsize hp hs
  let K := max 1 ((T:ℝ)/m)
  have hk : 1 ≤ K := le_max_left ..
  have ht : (T:ℝ) ≤ K*m := (div_le_iff₀ (show 0 < (m:ℝ) by exact_mod_cast (by omega : 0 < m))).mp
    (le_max_right ..)
  apply hinv P hsize hp
  exact P.tradeoff (by omega) ht hs (P.accepted_nonempty hm hp) (hL K hk) (hM K hk)

#print axioms tradeoff
#print axioms growing_budget
end Program
end GrowingBudget
