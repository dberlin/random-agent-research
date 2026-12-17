import WireBound
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! A union bound for candidate words; coin laws are independent of the two
uniform primes and need not have finite support. -/
noncomputable section
namespace Wire
open Finset Real Filter MeasureTheory
open scoped Classical BigOperators Topology

lemma prob_union {b n : ℕ} (P : Fin n → ℕ × ℕ → Prop) (Q : ℕ × ℕ → Prop)
    (cover : ∀ z, Q z → ∃ j, P j z) : prob b Q ≤ ∑ j, prob b (P j) := by
  let S := fun j => (pairs b).filter (P j)
  have sub : (pairs b).filter Q ⊆ univ.biUnion S := by
    intro z hz; obtain ⟨h,hz'⟩ := mem_filter.mp hz
    obtain ⟨j,hj⟩ := cover z hz'
    exact mem_biUnion.mpr ⟨j,mem_univ _,mem_filter.mpr ⟨h,hj⟩⟩
  unfold prob; simp only [div_eq_mul_inv, ← sum_mul]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  exact_mod_cast (card_le_card sub).trans card_biUnion_le

theorem polynomial_list (d q : ℕ) (δ η K L : ℝ) (hd : 2 ≤ d) (hδ : 0 < δ) (hδ' : δ ≤ 1/2)
    (hη : 0 < η) (hη' : η < 1/(D d : ℝ)) :
    ∀ᶠ b : ℕ in atTop, ∀ (n : ℕ) (C : Fin n → Word (2*b) → Word b),
      (n:ℝ) ≤ L * (b:ℝ)^q →
      (∀ j, ∃ w, DAG b (d-1) (Fin (2*b)) (C j) w ∧ w ≤ K * (b:ℝ)^(1+1/(D d:ℝ)-η)) →
      prob b (fun z => ∃ j, succeeds δ (C j) z) ≤ exp (-((b:ℝ)^(η/8))) := by
  filter_upwards [strong_bound d δ η K hd hδ hδ' hη hη',
    exp_dominates (show 0 < η/8 by linarith) (360*L) (q+2)] with b h he
  intro n C hn hc
  apply (prob_union (fun j => succeeds δ (C j)) _ (fun _ h => h)).trans
  have each (j : Fin n) : prob b (succeeds δ (C j)) ≤ 360*(b:ℝ)^2 * exp (-(3*(b:ℝ)^(η/8))) := by
    obtain ⟨w,net,hw⟩ := hc j; exact h (C j) w net hw
  apply (sum_le_sum (s:=univ) fun j _ => each j).trans
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,← mul_assoc]
  rw [pow_add] at he
  have coeff : (n:ℝ)*(360*(b:ℝ)^2) ≤ exp ((b:ℝ)^(η/8)) := by
    linarith only [he,mul_le_mul_of_nonneg_right hn (sq_nonneg (b:ℝ))]
  apply (mul_le_mul_of_nonneg_right coeff (exp_pos _).le).trans
  rw [← exp_add,exp_le_exp]; linarith [Real.rpow_nonneg (Nat.cast_nonneg (α:=ℝ) b) (η/8)]

/-- The common coin is sampled first. Even the list length can depend on it. -/
theorem randomized_list (d q : ℕ) (δ η K L : ℝ) (hd : 2 ≤ d) (hδ : 0 < δ) (hδ' : δ ≤ 1/2)
    (hη : 0 < η) (hη' : η < 1/(D d : ℝ)) :
    ∀ᶠ b : ℕ in atTop, ∀ (Ω : Type*) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      (n : Ω → ℕ) (C : ∀ ω, Fin (n ω) → Word (2*b) → Word b),
      (∀ ω, (n ω:ℝ) ≤ L * (b:ℝ)^q) →
      (∀ ω j, ∃ w, DAG b (d-1) (Fin (2*b)) (C ω j) w ∧ w ≤ K * (b:ℝ)^(1+1/(D d:ℝ)-η)) →
      Integrable (fun ω => prob b (fun z => ∃ j, succeeds δ (C ω j) z)) μ →
      (∫ ω, prob b (fun z => ∃ j, succeeds δ (C ω j) z) ∂μ) ≤ exp (-((b:ℝ)^(η/8))) := by
  filter_upwards [polynomial_list d q δ η K L hd hδ hδ' hη hη'] with b h
  intro Ω inst μ hp n C hn hc hi
  have a := integral_mono hi (integrable_const (exp (-((b:ℝ)^(η/8)))))
    (fun ω => h _ (C ω) (hn ω) (hc ω))
  simpa only [integral_const,probReal_univ,one_smul] using a

/-- A lower bound at every sufficiently large length, not just infinitely often. -/
theorem inverse_polynomial (d q : ℕ) (δ η K c : ℝ) (hd : 2 ≤ d) (hδ : 0 < δ) (hδ' : δ ≤ 1/2)
    (hη : 0 < η) (hη' : η < 1/(D d : ℝ)) (hc : 0 < c)
    (C : ∀ b : ℕ, Word (2*b) → Word b) (W : ℕ → ℝ)
    (net : ∀ᶠ b in atTop, DAG b (d-1) (Fin (2*b)) (C b) (W b))
    (ok : ∀ᶠ b : ℕ in atTop, c ≤ (b:ℝ)^q * prob b (succeeds δ (C b))) :
    ∀ᶠ b : ℕ in atTop, K * (b:ℝ)^(1+1/(D d:ℝ)-η) < W b := by
  filter_upwards [net,ok,threshold_wire_bound d δ η K hd hδ hδ' hη hη',
    exp_dominates (show 0 < η/8 by linarith) (2/c) q] with b hn ho h he
  by_contra! hw
  have a := ho.trans (mul_le_mul_of_nonneg_left (h _ _ hn hw) (by positivity))
  rw [exp_neg,← div_eq_mul_inv,le_div_iff₀ (exp_pos _)] at a
  rw [div_mul_eq_mul_div,div_le_iff₀ hc] at he
  linarith only [a,he,mul_pos hc (exp_pos ((b:ℝ)^(η/8)))]

#print axioms polynomial_list
#print axioms randomized_list
#print axioms inverse_polynomial
end Wire
