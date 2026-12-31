module

public import TariffMachine

@[expose] public section
noncomputable section
namespace PartialComposition.Secret.Linear.ParityPrice.Tariff
open LocalRead PrefixRank.Borrow Sweep.SequentialSweep.Routing.Uniform
variable {N : ℕ} {l : List ℕ}

lemma visit_sum {k M S : ℕ} (hk : 1 ≤ k) (hs : 1 ≤ S) (bound : k*S^2 ≤ M) :
    layerVisits M k S ≤ 8*M := by
  have s := Nat.le_self_pow (by decide : 2 ≠ 0) S
  have m := (Nat.le_mul_of_pos_left _ hk).trans bound
  have e := Nat.mul_le_mul_left k (show S*S + S + 1 ≤ 3*S^2 by rw [← sq]; omega)
  rw [show k * (3*S^2) = 3*(k*S^2) by ring] at e
  unfold layerVisits
  omega

lemma visits_le (large : 16 ≤ depth N) (fit : Fits N l) :
    visits N l ≤ (8*l.length+2)*2^labels N := by
  induction l with
  | nil =>
    have := Nat.two_pow_pos (labels N)
    simp only [visits,List.length_nil,Nat.mul_zero,Nat.zero_add]
    omega
  | cons t l ih =>
    rw [visits,List.length_cons]
    have a := visit_sum (show 1 ≤ groups N from Nat.two_pow_pos _) (Nat.two_pow_pos _)
      (slots_squared large fit.tail.1)
    exact (Nat.add_le_add a (ih fit.tail.1)).trans_eq (by ring)

lemma additional (large : 16 ≤ depth N) :
    visit (groups N) * (2^labels N * (groups N+2) + visits N (plan N)) ≤
      2^35*N^8*(Nat.log 2 N+1)^2 := by
  obtain ⟨hs,hk,_⟩ := Sweep.bit_scale large
  have v := visits_le large (show Fits N (plan N) from (plan_spec large).2.2.2.2.2.1.le)
  have q : groups N + 2 + (8*(plan N).length+2) ≤ 10*groups N := by
    have := plan_fits large
    have := (group_bound large).2.1
    omega
  have h := Nat.add_le_add_left v (2^labels N*(groups N+2))
  rw [Nat.mul_comm (2^labels N),← Nat.add_mul] at h
  have le := h.trans (Nat.mul_le_mul q hs)
  have e (k : ℕ) : visit k = 256*k := by unfold visit; ring
  rw [e,Nat.mul_comm (2^labels N) (groups N+2)]
  calc
    _ ≤ 256*(2048*(Nat.log 2 N+1)) * (10*(2048*(Nat.log 2 N+1))*(2*N^8)) :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ hk) (le.trans
        (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hk)))
    _ = (256*10*2048^2*2)*N^8*(Nat.log 2 N+1)^2 := by ring
    _ ≤ 2^35*N^8*(Nat.log 2 N+1)^2 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
      (by decide : 256*10*2048^2*2 ≤ 2^35))

lemma construction (large : 16 ≤ depth N) :
    columnCost (labels N) (groups N) ≤ 2^31*N^8*(Nat.log 2 N+1)^2 := by
  have h := (prescribed_directory large).2
  rw [construct_spec (valid large)] at h
  unfold directoryCost at h
  exact (Nat.le_add_right _ _).trans ((Nat.le_add_right _ _).trans h)

lemma machine_bound (large : 16 ≤ depth N) :
    (machine N).2 ≤ 2^36*N^8*(Nat.log 2 N+1)^2 := by
  have n := base_size large
  have h := (header_run large).2
  have r := setup_bound large
  have sq := Nat.pow_le_pow_right (by omega : 0 < N) (by decide : 2 ≤ 8)
  have cu := Nat.pow_le_pow_right (by omega : 0 < N) (by decide : 3 ≤ 8)
  have lm : N^8 ≤ N^8*(Nat.log 2 N+1)^2 := Nat.le_mul_of_pos_right _ (by positivity)
  have a := construction large
  have b := additional large
  rw [machine_spec]
  dsimp only
  rw [Nat.mul_assoc (2^31)] at a
  rw [Nat.mul_assoc (2^35)] at b
  rw [Nat.mul_assoc (2^36)]
  omega

/-- Proposition `termexact`, algorithmic part. The sequential prefix has
    the binary size as its only input. The table calculation thereafter
    uses the manuscript's random-access bit model, not sequential tape
    time. It performs no term enumeration or directory lookup. -/
theorem exact_table (large : 16 ≤ depth N) : Prepared N ∧ Safe N (plan N) (start N) ∧
    (machine N).2 ≤ 2^36*N^8*(Nat.log 2 N+1)^2 ∧
    ∃ T : ℕ, (machine N).1 = (T : Cost) ∧ ∀ d, Recovers large d ↔ T ≤ d := by
  obtain ⟨T,e,iff⟩ := answer_exact large
  exact ⟨prepared large,(safe large).2.2.2,machine_bound large,T,
    (congrArg Prod.fst (machine_spec N)).trans e,iff⟩

end PartialComposition.Secret.Linear.ParityPrice.Tariff
