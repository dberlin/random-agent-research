module
public import SlotSecond
public import SlotTransport
public import SlotBudget
public import SlotFine
public import SlotPrecision

@[expose] public section
namespace PartialComposition.Secret.Linear.Slot
open Unbounded
open scoped Classical
noncomputable section
variable {N u t : ℕ} {ε : ℝ}

def regime (N : ℕ) (ε : ℝ) := 0 ≤ ε ∧ ε * (1 + 1/(groups N : ℝ)^2) < 1

theorem sign_le {I : Type} [Fintype I] (f : Promise (Cube I)) (lo : 0 ≤ ε) (hi : ε < 1) :
    sdeg (ordinary _) f ≤ udeg (ordinary _) f ε := by
  obtain ⟨p,d,h⟩ := udeg_spec (ordinary _) f lo
  apply sdeg_le d
  intro x b hx
  have u := abs_le.mp (h x b hx)
  cases b <;> norm_num [sgn] at u ⊢ <;> linarith

private theorem fine_space (large : 32 ≤ depth N) (base : budget N ≤ 32*u) :
    2^(8*bits N+23) ≤ alphabet u / 2 := by
  have step := Nat.le_mul_of_pos_left (8*bits N+50) (show 0 < 1+4*(depth N+1) by omega)
  have := (scale_room large).2
  apply (Nat.le_div_iff_mul_le (by decide : 0 < 2)).mpr
  rw [← pow_succ,alphabet]
  exact Nat.pow_le_pow_right (by decide) (by omega)

private theorem count_base (N : ℕ) :
    Fintype.card ((Group N × Bool) × Unit × Group N × Fin (2^(8*bits N+23))) ≤ 2^bill N [] := by
  simp only [Fintype.card_prod,Fintype.card_fin,Fintype.card_bool,Fintype.card_unit,one_mul,
    groups,← pow_succ,← pow_add,bill,List.length_nil,List.map_nil,List.sum_nil]
  exact Nat.pow_le_pow_right (by decide) (by omega)

/-- A large within-half alphabet replaces the missing pool of stage-two
    slots. Precision is spent only here, on the `2k` seed variables. -/
theorem approx_second (large : 32 ≤ depth N) (v : Valid N) (fit : Fits N [t])
    (base : budget N ≤ 32*u) (he : regime N ε) :
    ∃ (I : Type) (_ : Fintype I) (f : Promise (Cube I)) (_ : Rails v [u,t] f),
      Fintype.card I ≤ 2^bill N [] ∧ groups N ^ 2 ≤ 2 * udeg (ordinary _) f ε := by
  have h : 16 ≤ depth N := by omega
  let _ : Nonempty (Group N) := Fin.pos_iff_nonempty.mp (by unfold groups; positivity)
  let A := Fin (2^(8*bits N+23))
  let _ : Nonempty A := Fin.pos_iff_nonempty.mp (by positivity)
  obtain ⟨f,⟨r⟩,low⟩ := seed_sign h v t
  obtain ⟨M,L,pos,gap,grow,bound⟩ := fine h
  obtain ⟨next,_⟩ := step_slots (t:=u) (S:=Unit) (A:=A) r (label_room h fit (by simp))
    (by rw [Fintype.card_unit,mul_one]; exact seed_room N t)
    (by rw [Fintype.card_fin]; exact fine_space large base)
  refine ⟨_,inferInstance,_,next,count_base N,?_⟩
  have growth' : Growth (Group N) A (Fintype.card (Group N)) M := by
    rw [Fintype.card_fin]; exact grow
  have step := precision growth' pos gap he.1 f
  have size : Fintype.card (Group N × Bool) = 2*groups N := by
    rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_bool,mul_comm]
  rw [size,Fintype.card_fin] at step
  have eh := (mul_le_mul_of_nonneg_left bound he.1).trans_lt he.2
  have el := mul_nonneg he.1 (pow_nonneg (pos.trans gap).le (2*groups N))
  have cost := low.trans (Nat.mul_le_mul_left 2 (sign_le f el eh))
  rw [sq]
  exact (Nat.mul_le_mul_right _ cost).trans (by rw [mul_assoc]; exact Nat.mul_le_mul_left 2 step)

#check approx_second
#print axioms approx_second
end
end PartialComposition.Secret.Linear.Slot
