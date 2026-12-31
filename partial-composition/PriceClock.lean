module

public import PriceRegisters

@[expose] public section
noncomputable section
namespace PartialComposition.Secret.Linear.ParityPrice.Tariff.Quote
open LocalRead PrefixRank.Borrow Sweep.SequentialSweep.Routing.Uniform
variable {N : ℕ}

structure Result where
  report : Report
  threshold : Cost
  exactProduct : Bool
  time : ℕ

/-- For each level: initialize the coordinate mask and fetch the target;
    each descending mask visit tests its prefix and performs two weight
    reads and one compare-select. Read the minimum and write the price.
    Each product takes k conditional shifted additions (scan the factor
    from high to low; double the current product and conditionally add
    the old accumulator). No intermediate exceeds the final product.
    Eight other actions per level cover the stack, factor addition and
    stores. Eight terminal actions cover initial units, the flagged
    equality test, products, threshold and flag outputs. -/
def overhead (k M h : ℕ) := visit k * (h * (M + 2*k + 8) + 8)

/-- The price scan and the exact threshold pass share the same column
    generation, schedule and stored weight bank. -/
def joint (N : ℕ) (tape : List Bool) : Result :=
  let schedule := parse (bits N) tape
  let H := generateColumns N
  let W := store (weights N H.1)
  let a := pass N W schedule.stages (store (start N))
  let z := quotePlan N W schedule.stages
  let k := groups N
  let M := (scan (labels N)).length
  let h := schedule.stages.length
  ⟨z,a.1,decide (a.1 = (z.lower : Cost)),visit k * (tape.length*h) + H.2 +
    visit k * (M * (k+2) + a.2) + overhead k M h⟩

private lemma raw_bound {k M h : ℕ} (hk : 128 ≤ k) (hm : k ≤ M) (hh : h ≤ k) :
    overhead k M h ≤ 1280*k^2*M := by
  have q := Nat.mul_le_mul hh (by omega : M + 2*k + 8 ≤ 4*M)
  have sz := Nat.le_mul_of_pos_right k (by omega : 0 < M)
  rw [show k * (4*M) = 4*(k*M) by ring] at q
  have c : h*(M + 2*k + 8) + 8 ≤ 5*(k*M) := by omega
  exact (Nat.mul_le_mul_left (visit k) c).trans_eq (by unfold visit; ring)

lemma overhead_bound (large : 16 ≤ depth N) :
    overhead (groups N) (2^labels N) (plan N).length ≤ 2^34*N^8*(Nat.log 2 N+1)^2 := by
  obtain ⟨hm,hk,_⟩ := Sweep.bit_scale large
  have gn : groups N ≤ N := (Nat.le_mul_of_pos_left _ (by decide : 0 < 2^51)).trans (scale large).1
  have m := (gn.trans (Nat.le_self_pow (by decide : 8 ≠ 0) N)).trans (label_bound N)
  calc
    _ ≤ 1280*groups N^2*2^labels N := raw_bound (group_bound large).2.1 m (plan_fits large)
    _ ≤ 1280*(2048*(Nat.log 2 N+1))^2*(2*N^8) :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hk 2)) hm
    _ = (1280*2048^2*2)*N^8*(Nat.log 2 N+1)^2 := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide))

theorem joint_clock (large : 16 ≤ depth N) :
    headerTime N + setupPrice N + (joint N (Sweep.SequentialSweep.Routing.Uniform.pack (plan N) [])).time ≤
      2^37*N^8*(Nat.log 2 N+1)^2 := by
  have a := machine_bound large
  rw [machine_spec] at a
  have b := overhead_bound large
  have t := tape_cost large
  have e : (generateColumns N).2 = columnCost (labels N) (groups N) :=
    congrArg Prod.snd (generateColumns_spec N)
  simp only [joint,parse_tape,show weights N (generateColumns N).1 = bank N from rfl,
    pass_spec,scan_length,e]
  rw [Nat.mul_assoc (2^36)] at a
  rw [Nat.mul_assoc (2^34)] at b
  rw [Nat.mul_assoc (2^37)]
  omega

end PartialComposition.Secret.Linear.ParityPrice.Tariff.Quote
