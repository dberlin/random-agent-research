module

public import CertifiedPrefix

@[expose] public section
namespace ThresholdCounting.Certified.Panel
open Counted Finset ProductPanel Families

abbrev bits {K : Type} (U : K → ℕ) (i : K) := extraBits (U i)

/-- The copy is quadratic in the roster lengths times the scalar size.
The histogram also pays for every lookup of every matching row. -/
private lemma overhead {X k p m : ℕ} (hX : 2 ≤ X) (hk : k ≤ X) (hp : p ≤ X)
    (hm : m ≤ X ^ 266) :
    X * (X * (7*X+3+1) + 1) + p * (MonoFamilies.readB m k + 1) ≤ X ^ 1000 := by
  have : Fact (2 ≤ X) := ⟨hX⟩
  have : Fact (1 ≤ 1) := ⟨le_rfl⟩
  have : Pw X 1 X 1 0 := ⟨by simp⟩
  have : Pw X 1 k 1 0 := ⟨by simpa using hk⟩
  have : Pw X 1 p 1 0 := ⟨by simpa using hp⟩
  have : Pw X 1 m 266 0 := ⟨by simpa only [pow_zero, mul_one] using hm⟩
  exact Pw.bound1 X _ hX (by decide)

variable {I : Type} {A : I → Type} [DecidableEq I] [∀ i, DecidableEq (A i)]
  [Fintype I] [∀ i, Fintype (A i)] {K : Type} [Fintype K] [DecidableEq K]
  {J : K → Type} [∀ i, Fintype (J i)] {d : ℕ} {τ : ℚ}
  (w : ∀ i, A i → ℚ) (letters : ∀ i, Roster (A i)) (io : Order I)
  (s : Finset I) (x : Word A) (ko : Order K) (js : ∀ i, Order (J i)) (po : Order (K → Bool))
  (f : ∀ i, J i → RationalTable A d) (a : K → ℚ) (D U : K → ℕ) (ht : 0 < τ)

abbrev input (ε : ℚ) := 2 * tableInputSize w letters io ko js f a ε + certificateSize D U

abbrev budget (ε : ℚ) := input w letters io ko js f a D U ε + ⌈1/ε⌉₊ + PanelCost.size (bits U)

private lemma changeBase {n x y e : ℕ} (h : n ≤ x^e) (eq : x = y) : n ≤ y^e :=
  h.trans (Nat.pow_le_pow_left eq.le e)

private lemma combine_cost {X a b d e : ℕ} (ha : a ≤ X^d) (hb : b ≤ X^e)
    (hX : 2 ≤ X) (he : e ≤ d) : a+b ≤ X^(d+1) := by
  have h : b ≤ X^d := hb.trans (Nat.pow_le_pow_right (by omega) he)
  rw [pow_succ]
  exact (Nat.add_le_add ha h).trans ((mul_two _).symm.le.trans (Nat.mul_le_mul_left _ hX))

theorem query_cost (hd : Clears (frac f a) D)
    (hu : ∀ y i, (scores (cleared (frac f a) D) y i).natAbs ≤ U i)
    (hw : ∀ i b, 0 ≤ w i b) (total : ∀ i, ∑ b, w i b = 1) :
    let X := budget (Families.pin w s x) letters io ko js f a D U τ
    let n := CScore.ecount io ko (bits U) ht
    (query w letters io s x ko js po f a D U ht).cost ≤ X ^ (2 * (18620 * 2^d) + 1) ∧
    n ≤ X ^ 266 ∧ ∀ o, Fits ((query w letters io s x ko js po f a D U ht).val o)
      (2 * (Nat.log 2 n + 1)) := by
  intro X n
  let μ := Families.pin w s x
  let L := input μ letters io ko js f a D U τ
  have raw : tableInputSize μ letters io ko js f a τ ≤ L := by unfold L input; omega
  have large := (tis_two μ letters io ko js f a τ).trans raw
  have hI := (tis_io μ letters io ko js f a τ).trans raw
  have hK := (tis_ko μ letters io ko js f a τ).trans raw
  have hS : ∑ i, bits U i ≤ L^2 := by
    have each (i : K) : bits U i ≤ L := by
      have := certificate_le D U i
      unfold bits L input
      omega
    refine (sum_le_sum (s := univ) fun i _ => each i).trans ?_
    rw [sum_const, card_univ, smul_eq_mul, sq]
    exact Nat.mul_le_mul_right _ (ko.length.ge.trans hK)
  have nbound := CScore.ecount_le io ko (termOrder ko js) (bits U) ht L
    large hI hK ((tis_len μ letters io ko js f a τ).trans raw)
    ((tis_eps μ letters io ko js f a τ).trans raw) hS (Nat.zero_le _) (Nat.zero_le _)
  have count := changeBase (y:=X) nbound rfl
  refine ⟨?_, count, fun o => ?_⟩
  · have lx : L ≤ X := (Nat.le_add_right _ _).trans (Nat.le_add_right _ _)
    have big := large.trans lx
    have hp : po.items.length ≤ X := by
      rw [po.length]
      exact (panel_parameters (bits U)).1.trans (Nat.le_add_left _ _)
    have pin := copy_cost w letters io s x (io.length.le.trans (hI.trans lx))
      (fun i => (tis_letters μ letters io ko js f a τ i).trans (raw.trans lx))
      (fun i b => (tis_weight μ letters io ko js f a τ i b).trans (raw.trans lx))
    have read := MonoFamilies.cread_cost ko po (tablesRun letters io f a μ ko js D U ht).val.2
    have fee := (Nat.add_le_add pin read).trans (overhead big (hK.trans lx) hp count)
    have price : (tablesRun letters io f a μ ko js D U ht).cost ≤ X ^ (2 * (18620 * 2^d)) :=
      (tables letters io f a μ ko js D U hd hu (pin_nonneg hw s x) (pin_total total s x) ht).2.2.2.2
    have exp : 1000 ≤ 2 * (18620 * 2^d) := by have := Nat.one_le_two_pow (n:=d); omega
    simp only [query, SizedRun.readout_eq, bind_cost, copy_val]
    rw [add_left_comm]
    exact combine_cost price fee big exp
  · rw [query_val w letters io s x ko js po f a D U ht hd hu hw total, estimate]
    exact eventFrequency_fits _ _

end ThresholdCounting.Certified.Panel
