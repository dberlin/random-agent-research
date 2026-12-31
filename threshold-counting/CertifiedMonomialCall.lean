module
public import CertifiedMonomialRun
public import MonoFamiliesCall

@[expose] public section
namespace ThresholdCounting.Certified.Succinct
open Counted Finset ProductPanel Families
variable {I K : Type} [DecidableEq I] [Fintype I] [Fintype K] [DecidableEq K]
  {J : K → Type} [∀ i, Fintype (J i)] {d : ℕ} {τ : ℚ}
  (c : Cube) (io : Order I) (ko : Order K) (js : ∀ i, Order (J i)) (po : Order (K → Bool))
  (f : ∀ i, J i → Monomial I) (hd : ∀ i j, ((f i j).support c).card ≤ d)
  (a : K → ℚ) (D U : K → ℕ) (ht : 0 < τ) (s : Finset I) (x : I → Bool)

def estimate (o : K → Bool) : ℚ :=
  eventFrequency (run c io ko js f hd a D U (Families.pin fairLaw s x) ht).val.1
    fun y => decide (comparisons (Monomial.value c) f a y = o)

lemma valid (h : Multiples f a D) (hu : Bounded c f a D U) :
    (∀ o, 0 ≤ estimate c io ko js f hd a D U ht s x o) ∧
    ∀ S : Finset (K → Bool), |∑ o ∈ S, estimate c io ko js f hd a D U ht s x o -
      eventMass (Families.pin fairLaw s x) (fun y => decide (comparisons (Monomial.value c) f a y ∈ S))| ≤ τ := by
  have cert := (run_spec c io ko js f hd a D U (Families.pin fairLaw s x) ht h hu
    (pin_nonneg (fun _ _ => by norm_num [fairLaw]) s x)
    (pin_total (fun _ => by norm_num [fairLaw]) s x)).2.2.2
  refine ⟨fun o => (cert fun p => decide (p = o)).1.1, fun S => ?_⟩
  unfold estimate
  rw [frequency_sum _ (comparisons (Monomial.value c) f a) S]
  exact (cert fun p => decide (p ∈ S)).2.trans (by linarith)

/-- Derive the conditional probabilities from the answers of this very run.
    The count consumed by `cread` comes from the stored `SizedRun` size. -/
def call : Counted ((K → Bool) → ℚ) := do
  let μ ← MonoFamilies.cpin io s x
  (run c io ko js f hd a D U μ ht).readout fun _ r => MonoFamilies.cread ko po r.2

lemma call_val (h : Multiples f a D) (hu : Bounded c f a D U) :
    (call c io ko js po f hd a D U ht s x).val = estimate c io ko js f hd a D U ht s x := by
  simp only [call,SizedRun.readout_eq,bind_val,MonoFamilies.cpin_val]
  refine MonoFamilies.cread_val ko po _ (run c io ko js f hd a D U (Families.pin fairLaw s x) ht).val.1
    (comparisons (Monomial.value c) f a) (fun j => funext ?_)
  exact (run_spec c io ko js f hd a D U (Families.pin fairLaw s x) ht h hu
    (pin_nonneg (fun _ _ => by norm_num [fairLaw]) s x)
    (pin_total (fun _ => by norm_num [fairLaw]) s x)).2.2.1 j

private lemma overhead {X v k p m : ℕ} (hX : 2 ≤ X) (hv : v ≤ X) (hk : k ≤ X) (hp : p ≤ X)
    (hm : m ≤ X ^ 266) :
    v * (2 * v + 4 + 1) + p * (MonoFamilies.readB m k + 1) ≤ X ^ 1000 := by
  have : Fact (2 ≤ X) := ⟨hX⟩
  have : Fact (1 ≤ 1) := ⟨le_rfl⟩
  have : Pw X 1 v 1 0 := ⟨by simpa using hv⟩
  have : Pw X 1 k 1 0 := ⟨by simpa using hk⟩
  have : Pw X 1 p 1 0 := ⟨by simpa using hp⟩
  have : Pw X 1 m 266 0 := ⟨by simpa only [pow_zero,mul_one] using hm⟩
  exact Pw.bound1 X _ hX (by decide)

private lemma combine {x a b i j : ℕ} (work : a ≤ x^i) (read : b ≤ x^j)
    (big : 2 ≤ x) (expo : j ≤ i) : a+b ≤ x^(i+1) := by
  have extra := read.trans (Nat.pow_le_pow_right (by omega) expo)
  rw [pow_succ]
  exact (Nat.add_le_add work extra).trans (by rw [← mul_two]; exact Nat.mul_le_mul_left _ big)

omit [Fintype I] in
private lemma pin_bits (i : I) (b : Bool) : scalarBits (Families.pin fairLaw s x i b) ≤ 3 := by
  unfold Families.pin
  split_ifs
  · decide
  · decide
  · exact (scalarBits_fair i b).le

theorem call_cost (h : Multiples f a D) (hu : Bounded c f a D U) :
    let X := budget io ko js f a D U τ
    let n := CScore.ecount io ko (widths U) ht
    (call c io ko js po f hd a D U ht s x).cost ≤ X ^ (18620 * 2^d + 1) ∧
    n ≤ X ^ 266 ∧ ∀ o, Fits ((call c io ko js po f hd a D U ht s x).val o) (2 * (Nat.log 2 n + 1)) := by
  intro X n
  have raw : monoInputSize io ko js f a τ ≤ X := (Nat.le_succ _).trans
    ((raw_le io ko js f a D U τ).trans ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _)))
  have big := (mis_two io ko js f a τ).trans raw
  obtain ⟨hc,hm⟩ := run_cost c io ko js f hd a D U (Families.pin fairLaw s x) ht (pin_bits s x)
  change _ ≤ X ^ (18620 * 2 ^ d) at hc
  have countX := rebase (y:=X) hm rfl
  refine ⟨?_,countX,?_⟩
  · have hp : po.items.length ≤ X := by
      rw [po.length]
      exact (panel_parameters (widths U)).1.trans (Nat.le_add_left _ _)
    have hor := overhead big (io.length.le.trans ((mis_io io ko js f a τ).trans raw))
      ((mis_ko io ko js f a τ).trans raw) hp countX
    have hr := MonoFamilies.cread_cost ko po (run c io ko js f hd a D U (Families.pin fairLaw s x) ht).val.2
    have ho := (Nat.add_le_add (MonoFamilies.cpin_cost io s x) hr).trans hor
    have exp : 1000 ≤ 18620 * 2 ^ d := by have := Nat.one_le_two_pow (n := d); omega
    have accounted := combine hc (rebase (y:=X) ho rfl) big exp
    simp only [call,SizedRun.readout_eq,bind_cost,MonoFamilies.cpin_val]
    rw [add_left_comm]
    exact accounted
  · intro o
    rw [call_val c io ko js po f hd a D U ht s x h hu,estimate]
    exact eventFrequency_fits _ _

end ThresholdCounting.Certified.Succinct
