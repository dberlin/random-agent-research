module
public import ObservedRead

@[expose] public section
noncomputable section
namespace ThresholdCounting.Recover.Observed
open Matrix Submodule ImplicitRecovery ProjectionGuard ProjectionGuard.GuardPanel ProductPanel
open ThresholdCounting.Gcost

private theorem phase {n S t q b : ℕ} (hn : 2 ≤ n) (hs : S ≤ n^11) (hb : b ≤ (S+t)^q) :
    b ≤ (n+t)^(12*q) := by
  rw [pow_mul]
  refine hb.trans (Nat.pow_le_pow_left ?_ _)
  have hi := hs.trans (Nat.pow_le_pow_left (Nat.le_add_right n t) _)
  have lo : t ≤ (n+t)^11 := (Nat.le_add_left t n).trans (Nat.le_self_pow (by decide : (11 : ℕ) ≠ 0) _)
  rw [pow_succ (n+t) 11]
  exact (Nat.add_le_add hi lo).trans ((mul_two _).symm.le.trans (Nat.mul_le_mul_left _ (by omega)))

private theorem scaled_mono {n m : ℕ} (s p : ℕ) (h : n ≤ m) : s*n^p ≤ s*m^p :=
  Nat.mul_le_mul_left s (Nat.pow_le_pow_left h p)

private theorem cap_mono {n m r : ℕ} (h : n ≤ m) : recoveryCap r n ≤ recoveryCap r m :=
  scaled_mono (((r+2)^(r+1))^4000) 10000 h

/-- `n` and the query price are measured on the observed input. The
extension to a recovered record is used only in the intermediate proof. -/
private theorem combine {n r S t k P d a b c : ℕ}
    (hn : 2 ≤ n) (hr : r+2 ≤ n) (hk : 1 ≤ k) (hs : S ≤ n^11) (ht : 2 ≤ S+t)
    (coarse : S+t ≤ (S^(r+k)+P)^15) (ha : a ≤ recoveryCap r n)
    (hb : b ≤ (S+t)^(exponent7*2^d)) (hc : c ≤ (S+t)^128) :
    b ≤ (n+t)^(12*(exponent7*2^d)) ∧ c ≤ (n+t)^(12*128) ∧
    a+b+c ≤ recoveryCap r n + (n+t)^(12*((exponent7+1)*2^d)) ∧
    a+b+c ≤ (n^(r+k)+P)^(14001*((exponent7+1)*2^d)) := by
  have paid := Query.include_query ht (by decide : 128 ≤ exponent7) hb hc
  have pos : 0 < (exponent7+1)*2^d := by positivity
  refine ⟨phase hn hs hb,phase hn hs hc,?_⟩
  rw [Nat.add_assoc a]
  exact compose_cost hn hr hk pos hs ha paid coarse

variable {K : Type} [Fintype K] [DecidableEq K] [Nonempty K] {d v : ℕ} {C : Input K d v}
    {L E : Matrix (Fin C.s) (Fin v) ℚ}

/-- Tariffs in the observed representation. The only exponential in the
rank in the first estimate multiplies the recovery term alone. -/
theorem Promise.prices (h : Promise C L E) (ko : Order K) (po : Order (K → Bool))
    (event : (K → Bool) → Bool) :
    let n := C.size
    let t := C.overhead L
    let r := L.rank
    let a := C.setup.cost
    let b := C.publish.cost
    let c := (C.read ko (Certified.Records.truth ko po event)).cost
    a ≤ recoveryCap r (inputSize C.W d C.γ) ∧
    b ≤ (n+t)^(12*(exponent7*2^d)) ∧ c ≤ (n+t)^(12*128) ∧
    a+b+c ≤ recoveryCap r n + (n+t)^(12*((exponent7+1)*2^d)) ∧
    a+b+c ≤ (n^(r+Fintype.card K)+⌈1/C.ε⌉₊)^(14001*((exponent7+1)*2^d)) := by
  have big : 2 ≤ C.size := by unfold Input.size circuitSize; omega
  have input : inputSize C.W d C.γ ≤ C.size := by unfold Input.size circuitSize; omega
  have rank : L.rank + 2 ≤ C.size := by
    have := rank_le_height L
    unfold Input.size circuitSize inputSize
    omega
  have spanRank : Module.finrank ℝ (span ℝ (Set.range (realRows L))) = L.rank := by
    change Module.finrank ℝ (span ℝ (Set.range (L.map (Rat.castHom ℝ)).row)) = _
    rw [← Matrix.rank_eq_finrank_span_row,rank_cast_real]
  have lo := (budget_of_base (L:=L) (E:=E) (θ:=C.θ) (β:=C.β) (τ:=C.τ) (μ:=C.μ)
    C.pos h.one (le_refl _)).two
  have high := coarse_base (L:=L) (E:=E) (θ:=C.θ) (β:=C.β) (τ:=C.τ) (μ:=C.μ)
    (ε:=C.ε) (r:=L.rank) (fun i => (Guard7.independentSet_card_le i).trans_eq spanRank) (le_refl _)
  have pub := h.sample.2.2.1
  have ask := (h.read ko po event).2
  rw [h.base_eq] at lo high pub ask
  exact ⟨h.setup.2,combine big rank Fintype.card_pos h.source lo high
    (h.setup.2.trans (cap_mono input)) pub ask⟩

end ThresholdCounting.Recover.Observed
