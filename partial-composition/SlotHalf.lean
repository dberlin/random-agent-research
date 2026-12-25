module
public import SlotSharp
public import SlotApprox

@[expose] public section
namespace PartialComposition.Secret.Linear.Slot
open Unbounded
open scoped Classical
noncomputable section
variable {N u t : ℕ}

/-- The first expansion is the last entry of the stored schedule. -/
def Plenty (N : ℕ) := ∀ l u t, plan N = l ++ [u,t] → bits N ≤ 3*t+27

private theorem half_room (space : bits N ≤ 3*t+27) :
    Fintype.card (Group N × Bool) * (groups N / 2) ≤ weight (bits N) [t] := by
  rw [Fintype.card_prod,Fintype.card_bool,Fintype.card_fin,mul_assoc,weight_dyadic]
  refine (Nat.mul_le_mul_left _ (Nat.mul_div_le (groups N) 2)).trans ?_
  rw [groups,← pow_add,weightBits]
  apply Nat.pow_le_pow_right (by decide)
  simp only [List.length_cons,List.length_nil,List.sum_cons,List.sum_nil,zero_add,one_mul]
  omega

private theorem half_count (N : ℕ) :
    Fintype.card ((Group N × Bool) × Fin (groups N / 2) × Group N × Fin (2^(8*bits N+23))) ≤
      2^bill N [] := by
  simp only [Fintype.card_prod,Fintype.card_fin,Fintype.card_bool]
  refine (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.div_le_self (groups N) 2))).trans ?_
  rw [groups,← pow_succ,← pow_add,← pow_add,← pow_add]
  apply Nat.pow_le_pow_right (by decide)
  simp only [bill,List.length_nil,List.map_nil,List.sum_nil]; omega

/-- Half as many slots as groups per seed wire buy the full sign multiplier. -/
theorem half_second (large : 32 ≤ depth N) (v : Valid N) (fit : Fits N [t])
    (base : budget N ≤ 32*u) (space : bits N ≤ 3*t+27) :
    ∃ (I : Type) (_ : Fintype I) (f : Promise (Cube I)) (_ : Rails v [u,t] f),
      Fintype.card I ≤ 2^bill N [] ∧ groups N ^ 2 ≤ 2 * sdeg (ordinary _) f := by
  have h : 16 ≤ depth N := by omega
  obtain ⟨f,⟨r⟩,low⟩ := seed_sign h v t
  let S := Fin (groups N / 2)
  let A := Fin (2^(8*bits N+23))
  have even : 2 ∣ groups N := by
    have b : bits N ≠ 0 := by
      intro e; have g := (group_bound h).2.1; simp [groups,e] at g
    exact dvd_pow_self _ b
  have price : groups N ≤ sdeg (ordinary _) (gate S (Group N) A) := by
    rw [sharp_gate]
    · simp only [S,Fintype.card_fin,Nat.mul_div_cancel' even,le_refl,min_self]
    · refine le_trans (Nat.mul_le_mul (show 1152 ≤ (2:ℕ)^11 by decide)
        (Nat.pow_le_pow_left (min_le_left _ _) 2)) ?_
      simp only [A,Fintype.card_fin,groups,← pow_mul,← pow_add]
      exact Nat.pow_le_pow_right (by decide) (by omega)
  obtain ⟨next,_⟩ := step_slots (t:=u) (S:=S) (A:=A) r (label_room h fit (by simp))
    (by rw [Fintype.card_fin]; exact half_room space)
    (by rw [Fintype.card_fin]; exact fine_space large base)
  refine ⟨_,inferInstance,_,next,half_count N,?_⟩
  have step := lift_sign f _ (show 0 < groups N by unfold groups; positivity) price
  rw [sq]
  exact (Nat.mul_le_mul_right _ low).trans (by rw [mul_assoc]; exact Nat.mul_le_mul_left 2 step)

#check half_second
#print axioms half_second
end
end PartialComposition.Secret.Linear.Slot
