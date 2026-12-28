module

public import MajorityImage

@[expose] public section

namespace LeakyCovers.Promise
open Finset
open scoped Classical
noncomputable section

private theorem signs_card : Fintype.card Signs = 1024 := by
  rw [Fintype.card_fun,Fintype.card_bool,Fintype.card_fin]; decide

private theorem error_count (h : Bool) (x : Signs) :
    (univ.filter fun σ => gate h x σ ≠ h).card ≤ 56 := by
  let A := fun σ : Signs => univ.filter fun j => (x j ^^ σ j) = h
  let few := (range 3).biUnion fun i => powersetCard i (univ : Finset Pins)
  have maps : Set.MapsTo A (↑(univ.filter fun σ => gate h x σ ≠ h)) ↑few := by
    intro σ hσ
    have bad := (mem_filter.mp hσ).2
    have eq := card_filter_add_card_filter_not (s := univ) (fun j => (x j ^^ σ j) = true)
    simp only [card_univ,Fintype.card_fin,Bool.not_eq_true] at eq
    have small : (A σ).card < 3 := by
      unfold A
      unfold gate at bad
      cases h <;> simp only [Bool.false_eq_true,↓reduceIte,ne_eq,decide_eq_true_eq,
        decide_eq_false_iff_not,not_not] at bad <;> omega
    exact mem_biUnion.mpr ⟨_,mem_range.mpr small,mem_powersetCard.mpr ⟨subset_univ _,rfl⟩⟩
  have inj : Function.Injective A := by
    intro σ τ e
    funext j
    have eq : j ∈ A σ ↔ j ∈ A τ := by rw [e]
    simp only [A,mem_filter,mem_univ,true_and] at eq
    cases h <;> cases a : x j <;> cases b : σ j <;> cases c : τ j <;> simp_all
  apply (card_le_card_of_injOn A maps inj.injOn).trans
  apply card_biUnion_le.trans
  simp only [card_powersetCard,card_univ,Fintype.card_fin,sum_range_succ,sum_range_zero]
  decide

private def penalty (h : Bool) (x σ : Signs) : ℕ := if gate h x σ ≠ h then 2 else 1

private theorem penalty_sum (h : Bool) (x : Signs) : (∑ σ, penalty h x σ) ≤ 1080 := by
  have eq (σ) : penalty h x σ = (if gate h x σ ≠ h then 1 else 0) + 1 := by
    unfold penalty; split <;> rfl
  simp only [eq,sum_add_distrib,sum_boole,sum_const,card_univ,signs_card,smul_eq_mul,mul_one,Nat.cast_id]
  have bound := error_count h x
  omega

variable {n : ℕ}

private def cost (a : Wiring n) (σ : Gates n → Signs) (z : Bool × Input (Fin n)) :=
  ∏ i, penalty z.1 (z.2 ∘ a i) (σ i)

private theorem cost_eq (a : Wiring n) (σ : Gates n → Signs) (h : Bool) (x : Input (Fin n)) :
    cost a σ (h,x) = 2^(univ.filter fun i => output a σ h x i ≠ h).card := by
  unfold cost penalty output
  rw [← prod_filter,prod_const]

private theorem cost_sum (a : Wiring n) (z : Bool × Input (Fin n)) :
    (∑ σ, cost a σ z) ≤ 1080^(16*n) := by
  let g := fun i σ => penalty z.1 (z.2 ∘ a i) σ
  change (∑ σ : Gates n → Signs, ∏ i, g i (σ i)) ≤ _
  rw [← Fintype.prod_sum g]
  calc
    _ ≤ ∏ _i : Gates n, 1080 := by
      exact prod_le_prod₀ (fun _ _ => Nat.zero_le _) (fun i _ => penalty_sum _ _)
    _ = _ := by rw [prod_const,card_univ,Fintype.card_fin]

/-- A single signing works for every assignment, even when pins repeat. -/
theorem accurate (hn : 0 < n) (a : Wiring n) :
    ∃ σ : Gates n → Signs, ∀ h x,
      4 * (univ.filter fun i => output a σ h x i ≠ h).card ≤ Fintype.card (Gates n) := by
  have avg : (∑ σ, ∑ z, cost a σ z) < ∑ _σ : Gates n → Signs, 2^(4*n) := by
    rw [sum_comm]
    apply lt_of_le_of_lt (sum_le_sum (s := univ) fun z _ => cost_sum a z)
    rw [sum_const,sum_const,card_univ,card_univ,smul_eq_mul,smul_eq_mul,Fintype.card_prod,
      Fintype.card_bool,Fintype.card_fun,Fintype.card_bool,Fintype.card_fin,Fintype.card_fun,
      Fintype.card_fin,signs_card]
    have le : 2 ≤ (2:ℕ)^n := by simpa using Nat.pow_le_pow_right (by decide : 0 < 2) hn
    apply lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ le))
    rw [pow_mul,pow_mul,pow_mul,← mul_pow,← mul_pow,← mul_pow]
    exact Nat.pow_lt_pow_left (by decide) hn.ne'
  by_contra! bad
  apply avg.not_ge
  apply sum_le_sum
  intro σ _
  obtain ⟨h,x,hx⟩ := bad σ
  rw [Fintype.card_fin] at hx
  apply le_trans _ (single_le_sum (f := cost a σ) (fun _ _ => Nat.zero_le _) (mem_univ (h,x)))
  rw [cost_eq]
  exact Nat.pow_le_pow_right (by decide) (by omega)

end
end LeakyCovers.Promise
