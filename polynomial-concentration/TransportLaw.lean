module

public import SignedPairing
public import TernaryDerivative

@[expose] public section
noncomputable section
namespace TransportLaw
open Finset JumpCharge SignedPairing Function
open scoped BigOperators

variable {I : Type*} [Fintype I] [DecidableEq I]

def encode (H : Finset I) (z : Cube I) : State I := fun i => if i ∈ H then none else some (z i)

def sites (x : State I) : Finset I := univ.filter fun i => x i = none

@[simp] theorem sites_encode (H : Finset I) (z : Cube I) : sites (encode H z) = H := by
  ext i
  simp [sites, encode]

omit [Fintype I] in
theorem encode_erase (H : Finset I) (i : I) (z : Cube I) (s : Bool) :
    encode (H.erase i) (update z i s) = update (encode H z) i (some s) := by
  funext j
  by_cases he : j = i <;> simp [encode, he]

private def agrees (x : State I) (i : I) (s : Bool) : ℝ :=
  if x i = none ∨ x i = some s then 1 else 0

private theorem indicator (x : State I) (z : Cube I) :
    (if encode (sites x) z = x then (1 : ℝ) else 0) = ∏ i, agrees x i (z i) := by
  split
  · rename_i he
    symm
    apply prod_eq_one
    intro i _
    have hi := congrFun he i
    cases hx : x i <;> simp [encode, sites, hx, agrees] at hi ⊢
    exact hi.symm
  · rename_i he
    obtain ⟨i,hi⟩ : ∃ i, encode (sites x) z i ≠ x i := Function.ne_iff.mp he
    symm
    apply prod_eq_zero (mem_univ i)
    cases hx : x i <;> simp [encode, sites, hx, agrees] at hi ⊢
    exact Ne.symm hi

private theorem atom (a : ℝ) (x : State I) :
    ternaryMean (fun H z => if encode H z = x then 1 else 0) a = prob a x := by
  unfold ternaryMean
  rw [sum_eq_single_of_mem (sites x) (mem_univ _)]
  · simp only [indicator, expect_eq_sum_div_card, card_univ, Cube, Fintype.card_fun,
      Fintype.card_bool, Nat.cast_pow, Nat.cast_ofNat, ← Fintype.prod_sum]
    have hprod : (∏ i, (∑ s, agrees x i s)) = (2 : ℝ) ^ (sites x).card := by
      rw [← prod_filter_mul_prod_filter_not univ (fun i => x i = none)]
      have hh : (∏ i ∈ univ.filter (fun i => ¬x i = none), ∑ s, agrees x i s) = 1 := by
        apply prod_eq_one
        intro i hi
        have hn := (mem_filter.mp hi).2
        cases hx : x i with
        | none => exact (hn hx).elim
        | some b => cases b <;> simp [agrees, hx]
      rw [hh, mul_one, ← prod_const]
      exact prod_congr rfl fun i hi => by simp [agrees, (mem_filter.mp hi).2]
    have hw : prob a x = a ^ (sites x).card * ((1-a)/2) ^ (Fintype.card I - (sites x).card) := by
      unfold prob
      rw [← prod_filter_mul_prod_filter_not univ (fun i => x i = none)]
      have hc : univ.filter (fun i => ¬x i = none) = (sites x)ᶜ := by ext; simp [sites]
      rw [hc, ← card_compl, ← prod_const, ← prod_const]
      congr 1
      · exact prod_congr rfl fun i hi => by rw [(mem_filter.mp hi).2]; rfl
      · apply prod_congr rfl
        intro i hi
        have hn : x i ≠ none := by simpa [sites] using hi
        cases hx : x i with
        | none => exact (hn hx).elim
        | some b => rfl
    rw [hprod, hw, div_pow]
    have hp : (2 : ℝ) ^ (Fintype.card I - (sites x).card) * 2 ^ (sites x).card = 2 ^ Fintype.card I := by
      rw [← pow_add, Nat.sub_add_cancel (card_le_univ _)]
    rw [← hp]
    field_simp
  · intro H _ hH
    have hn (z : Cube I) : encode H z ≠ x := fun he => hH (by rw [← he, sites_encode])
    simp [hn]

/-- The product of ternary weights is the live-mask law with unused uniform
signs integrated out. This is an identity of polynomials in the live rate. -/
theorem mean_eq (f : Test I) : (fun a => mean a f) = ternaryMean (fun H z => f (encode H z)) := by
  funext a
  unfold mean
  simp only [← atom, ternaryMean, sum_mul, mul_assoc, expect_mul, ite_mul, one_mul, zero_mul]
  rw [sum_comm]
  simp only [← mul_sum, ← expect_sum_comm, sum_ite_eq, mem_univ, ite_true]

theorem differentiable (f : Test I) : Differentiable ℝ (fun a => mean a f) := by
  rw [mean_eq]
  exact differentiable_ternaryMean _

def fair (f : Test I) (i : I) (x : State I) : ℝ :=
  (f (update x i (some true)) + f (update x i (some false))) / 2

def generator (f : Test I) (x : State I) : ℝ := ∑ i ∈ sites x, (f x - fair f i x)

theorem generator_eq (f : Test I) (a : ℝ) :
    a * deriv (fun t => mean t f) a = mean a (generator f) := by
  rw [mean_eq, mul_deriv_ternaryMean_fair, show mean a (generator f) = _ from congrFun (mean_eq _) a]
  congr 1
  funext H z
  rw [generator, sites_encode]
  exact sum_congr rfl fun i _ => by rw [encode_erase, encode_erase, fair]

theorem mono {a : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1) {f g : Test I} (h : ∀ x, f x ≤ g x) :
    mean a f ≤ mean a g := by
  apply sum_le_sum
  intro x _
  apply mul_le_mul_of_nonneg_left (h x)
  apply prod_nonneg
  intro i _
  cases x i with
  | none => exact ha
  | some _ => exact div_nonneg (sub_nonneg.mpr ha') (by norm_num)

theorem mean_zero (f : Test I) (hz : ∀ x, sites x = ∅ → f x = 0) : mean 0 f = 0 := by
  apply sum_eq_zero
  intro x _
  by_cases h : sites x = ∅
  · rw [hz x h, mul_zero]
  obtain ⟨i,hi⟩ := nonempty_iff_ne_empty.mpr h
  have hp : prob 0 x = 0 := prod_eq_zero (mem_univ i) (by rw [(mem_filter.mp hi).2]; rfl)
  rw [hp, zero_mul]

end TransportLaw

#print axioms TransportLaw.generator_eq
