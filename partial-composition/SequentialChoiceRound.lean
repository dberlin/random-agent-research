module
public import SequentialChoice

@[expose] public section
namespace PartialComposition.Secret.Linear.Sweep.SequentialSweep
open BitTime.Addresses.StageSynthesis.IndexConversion.SequentialArithmetic (Path)
variable {m w : ℕ}

/-- The single transition between the two phases transfers control with
    the selected index and original row already at home. -/
inductive ChoiceRound where
  | pick (pc : Choice)
  | update (pc : Update)

def ChoiceRound.live : ChoiceRound → Prop
  | .pick _ => True
  | .update pc => pc.live

def roundStep : ChoiceRound → ChoiceRound
  | .pick (.halt i s) => .update (.perm (.copy i s []))
  | .pick pc => .pick (choiceStep pc)
  | .update pc => .update (updateStep pc)

def roundTime (m w : ℕ) := choiceTime m w + 1 + updateTime m w

private theorem chain {s t : Track} {i : List Bool}
    (p : Path choiceStep Choice.live (.seed s [] []) (choiceTime m w) (.halt i s))
    (q : Path updateStep Update.live (.perm (.copy i s [])) (updateTime m w) (.halt i s t)) :
    Path roundStep ChoiceRound.live (.pick (.seed s [] [])) (roundTime m w)
      (.update (.halt i s t)) := by
  have pick : Path roundStep ChoiceRound.live _ _ _ := p.lift .pick (by
    intro pc live; cases pc <;> first | exact ⟨trivial,rfl⟩ | exact live.elim)
  have upd : Path roundStep ChoiceRound.live _ _ _ :=
    q.lift ChoiceRound.update (by intro pc h; exact ⟨h,rfl⟩)
  exact (pick.last trivial).trans upd

/-- From a single encoded bank to the original, earliest minimizing
    index and updated bank. No index or scratch initialization input. -/
theorem choice_update_run (a : Vector ℕ (2^m)) (fit : ∀ i : Fin (2^m), a[i.val] < 2^w) :
    let s := row w (List.ofFn fun i : Fin (2^m) => a[i.val])
    let t := row w (List.ofFn fun i : Fin (2^m) => (updateBank w a (choose a))[i.val])
    Path roundStep ChoiceRound.live (.pick (.seed s [] [])) (roundTime m w)
      (.update (.halt (mask m (choose a).val) s t)) :=
  chain (choose_run a fit) (updateBank_run w a (choose a))

/-- Agreement with the indexed machine's actual selected label. -/
theorem machine_choice (a : BitTime.Row m w) :
    let s := row w (List.ofFn fun i : Fin (2^m) => (BitTime.values a)[i.val])
    Path choiceStep Choice.live (.seed s [] []) (choiceTime m w)
      (.halt (mask m (BitTime.select a).1.val) s) := by
  rw [BitTime.select_spec]
  apply choose_run
  intro i
  rw [BitTime.values,Vector.getElem_map]
  exact a[i.val].isLt

/-- One complete select/update pair of the indexed machine; history
    emission and preparing the tapes for another round are separate. -/
theorem machine_round (m k t : ℕ) :
    let a := (BitTime.machine m k t).1
    let s := row (2*k+1) (List.ofFn fun i : Fin (2^m) => (BitTime.values a)[i.val])
    Path roundStep ChoiceRound.live (.pick (.seed s [] [])) (roundTime m (2*k+1))
      (.update (.halt (mask m (BitTime.select a).1.val) s
        (row (2*k+1) (List.ofFn fun i : Fin (2^m) =>
          (BitTime.values (BitTime.machine m k (t+1)).1)[i.val])))) :=
  chain (machine_choice _) (machine_update m k t)

/-- Selection alone takes linear time in the number of records times
    the sum of the two widths. This includes returning the row home. -/
theorem choices_budget {N : ℕ} (large : 16 ≤ depth N) :
    groups N * choiceTime (labels N) (2*groups N+1) ≤
      2^27 * N^8 * (Nat.log 2 N+1)^2 := by
  let d := Nat.log 2 N+1
  have pd : 1 ≤ d := Nat.succ_pos _
  obtain ⟨size,width,_⟩ := bit_scale large
  have bound : labels N ≤ 8*d := by
    apply Nat.clog_le_of_le_pow
    rw [Nat.mul_comm 8,pow_mul]
    exact Nat.pow_le_pow_left (Nat.lt_pow_succ_log_self (by decide : 1 < 2) N).le _
  have unit : choiceTime (labels N) (2*groups N+1) ≤ 2^labels N * (16416*d) := by
    have ticks := choiceTime_eq (labels N) (2*groups N+1)
    have extra := Nat.le_mul_of_pos_left (2*groups N+1+3) (Nat.two_pow_pos (labels N))
    refine le_trans (b := 2^labels N * (3*(2*groups N+1)+2*labels N+4) +
      2^labels N * (2*groups N+1+3)) (by omega) ?_
    rw [← Nat.mul_add]
    exact Nat.mul_le_mul_left _ (by omega)
  refine (Nat.mul_le_mul width (unit.trans (Nat.mul_le_mul_right _ size))).trans ?_
  calc
    _ = (2048*2*16416) * N^8 * d^2 := by unfold d; ring
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide))

/-- Sum of the pair clocks, including one handoff per pair. -/
theorem rounds_budget {N : ℕ} (large : 16 ≤ depth N) :
    groups N * roundTime (labels N) (2*groups N+1) ≤
      2^30 * N^8 * (Nat.log 2 N+1)^3 := by
  have picks := choices_budget large
  have updates := updates_budget large
  have each : 1 ≤ choiceTime (labels N) (2*groups N+1) := by unfold choiceTime; omega
  have handoff := Nat.mul_le_mul_left (groups N) each
  have sq : (Nat.log 2 N+1)^2 ≤ (Nat.log 2 N+1)^3 :=
    Nat.pow_le_pow_right (Nat.succ_pos _) (by decide : 2 ≤ 3)
  have scaled := picks.trans (Nat.mul_le_mul_left _ sq)
  rw [roundTime,Nat.mul_add,Nat.mul_add,Nat.mul_one]
  rw [Nat.mul_assoc (2^27)] at scaled
  rw [Nat.mul_assoc (2^29)] at updates
  rw [Nat.mul_assoc (2^30)]
  omega

#check choice_update_run
#print axioms choice_update_run
#check machine_choice
#print axioms machine_choice
#check machine_round
#print axioms machine_round
#check choices_budget
#print axioms choices_budget
#check rounds_budget
#print axioms rounds_budget
end PartialComposition.Secret.Linear.Sweep.SequentialSweep
