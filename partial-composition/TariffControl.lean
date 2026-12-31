module

public import TariffTape

@[expose] public section
noncomputable section
namespace PartialComposition.Secret.Linear.ParityPrice.Tariff
open LocalRead PrefixRank.Borrow Sweep.SequentialSweep Sweep.SequentialSweep.Routing.Uniform
variable {N : ℕ}

/-- Run the priced tables from the generated tape, not a supplied list.
    N indexes the bank sizes computed by the binary header. -/
def continuation (N : ℕ) (tape : List Bool) : Cost × ℕ :=
  let schedule := parse (bits N) tape
  let H := generateColumns N
  let W := store (weights N H.1)
  let a := pass N W schedule.stages (store (start N))
  (a.1,visit (groups N) * (tape.length * schedule.stages.length) + H.2 +
    visit (groups N) * ((scan (labels N)).length * (groups N+2) + a.2))

/-- No schedule, character weights, table contents or term indices are
    external inputs. Both sequential setup paths and the random-access
    continuation are paid for in the same bound. -/
theorem binary_table (large : 16 ≤ depth N) :
    let d := Nat.log 2 N+1
    let src := Sweep.SequentialSweep.mask d N
    ∃ a k r b e tape, ∃ T : ℕ,
      Within headerStep HeaderPC.live (.init (.copy (.go src []))) (headerTime N)
        (.done src a k r b e) ∧ k = groups N ∧ k-r = labels N ∧
      Within planStep PlanPC.live (.fuel a b e 4) (setupPrice N) (.spend a (.done tape)) ∧
      (parse a tape).stages = plan N ∧ (parse a tape).widths = widthsFor a (plan N) ∧
      Safe N (parse a tape).stages (start N) ∧
      headerTime N + setupPrice N + (continuation N tape).2 ≤ 2^36*N^8*(Nat.log 2 N+1)^2 ∧
      (continuation N tape).1 = (T : Cost) ∧ ∀ d, Recovers large d ↔ T ≤ d := by
  intro d src
  obtain ⟨⟨head,stages⟩,safe,le,T,result,threshold⟩ := exact_table large
  refine ⟨bits N,groups N,groups N-labels N,d-68,Nat.clog 2 d-1,Sweep.SequentialSweep.Routing.Uniform.pack (plan N) [],T,
    head,rfl,Nat.sub_sub_self (valid large).le,stages,?_,?_,?_,?_,?_,threshold⟩
  · rw [parse_tape]
  · rw [parse_tape]
  · rw [parse_tape]; exact safe
  · refine le_trans ?_ le
    simp only [continuation,parse_tape,machine,← Nat.add_assoc]
    exact Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_left (tape_cost large) _) _) _
  · simpa only [continuation,parse_tape,machine] using result

end PartialComposition.Secret.Linear.ParityPrice.Tariff
