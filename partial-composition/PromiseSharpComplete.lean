module

public import PromiseSharpFilter
public import PromiseSharpTransfer

@[expose] public section
noncomputable section
namespace PartialComposition.Sharp
open Finset ParityReset
open scoped Classical
variable {G : ℕ}

abbrev AllSigns (G M : ℕ) := Fin M × Signs G (100*G)

def bin (a : AllSigns G M) := Nat.log 2 (actual (repeatInner M gate) a)

lemma bin_high (a : AllSigns G M) : level a.2.1 ≤ bin a + 6 := by
  let w := actual gate a.2
  have p : 0 < w := gate_pos a.2
  have a₁ : 2^level a.2.1 ≤ 36*w := (gate_bounds a.2).1
  have a₂ : w < 2^(Nat.log 2 w+1) := Nat.lt_pow_succ_log_self (by decide : 1 < 2) w
  change _ ≤ Nat.log 2 w + 6
  by_contra! low
  have c : 2^(Nat.log 2 w+1+6) ≤ (2:ℕ)^level a.2.1 := Nat.pow_le_pow_right (by decide) (by omega)
  rw [pow_add _ _ 6] at c
  omega

private lemma enlarge {I : Type} [Fintype I] {φ : Cube I → ℝ}
    {A B : Finset I} {n : ℕ} (h : Suffix.Requires φ A n) (inc : A ⊆ B) :
    Suffix.Requires φ B n := by
  intro S nz
  apply (h S nz).trans
  apply card_le_card
  intro i hi
  exact mem_inter.mpr ⟨(mem_inter.mp hi).1,inc (mem_inter.mp hi).2⟩

/-- Prices here are the actual bounded degrees of all the repeated
inners. The nominal levels can move left by at most six dyadic bins. -/
theorem actual_order (E : Concrete G) (M : ℕ) (r : Fin G) :
    Suffix.Requires (Suffix.repeated M E.law) (univ.filter fun a : AllSigns G M =>
      r.val-6 ≤ bin a) (M*need counts r) := by
  apply enlarge ((E.all_total M).2 r)
  intro a ha
  have h : r.val ≤ level a.2.1 := (mem_filter.mp ha).2
  exact mem_filter.mpr ⟨mem_univ _,Nat.sub_le_iff_le_add.mpr (h.trans (bin_high a))⟩

/-- Finite all-total instance, with true prices, physical degree, arity,
ordinary/wildcard agreement and a *single* simultaneous-suffix test.
There is no hypothesis about scalar filters or good random codes. -/
theorem complete_example (h : 0 < G) :
    ∃ E : Concrete G, let M := copies G (100*G)
      (∀ z, ∃ b, E.finalOuter M z = some b) ∧
      Defined (repeatInner M (gate (G:=G) (q:=100*G))) ∧
      wildcard (E.finalOuter M) (repeatInner M gate) = composition (E.finalOuter M) (repeatInner M gate) ∧
      Fintype.card (Σ a : AllSigns G M, bundle a.2) ≤ (2^(100*G))^506 ∧
      finalD E M ≤ factor*M*(160*2^(100*G)) ∧
      (M:ℝ)*2^(100*G)*Real.sqrt G ≤ 2304000*(E.W M:ℝ) ∧
      (finalD E M:ℝ)*Real.sqrt G ≤ 368640000*(factor:ℝ)*(E.W M:ℝ) ∧
      Suffix.Test (E.finalOuter M) (Suffix.repeated M E.law) ∧
      ∀ r : Fin G, Suffix.Requires (Suffix.repeated M E.law)
        (univ.filter fun a : AllSigns G M => r.val-6 ≤ bin a) (M*need counts r) := by
  obtain ⟨P⟩ := filter_exists h
  obtain ⟨E,all,defined,size,up,lo,ratio⟩ := compare h P
  exact ⟨E,all,defined,forced _ _ defined,size,up,lo,ratio,(E.all_total _).1.test,actual_order E _⟩

end PartialComposition.Sharp
