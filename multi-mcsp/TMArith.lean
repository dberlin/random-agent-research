module

public import TMCalc

@[expose] public section
namespace Multi.TM

variable {X : Type} {m : X → ℕ} {Γ : X → Store} {a b n k : X → ℕ}

/-- Iterate a unary accumulator. Only its value before each step needs a bound;
    the loop body supplies the bound on the output of the last step. -/
private theorem U.loop (hn : U m Γ n) (v : X → ℕ → ℕ) (hz : U m Γ (fun x => v x 0))
    (hk : Bound m k) (hle : ∀ x i, i < n x → v x i ≤ k x)
    (step : ∀ {Y : Type} {d : Y → ℕ} {Δ : Y → Store} (r : Y → X) (i : Y → ℕ),
      (∀ {f : X → ℕ}, U m Γ f → U d Δ (fun y => f (r y))) →
      U d Δ (fun y => v (r y) (i y)) → U d Δ (fun y => v (r y) (i y + 1))) :
    U m Γ (fun x => v x (n x)) := by
  let s := fun x => unary (n x)
  let w := fun x i => unary (v x i)
  have hacc : U (fun y : StepsOf s => m y.1) (frame Γ s w) (fun y => v y.1 y.2.val) := by
    apply C.acc s w
    refine (hk.pull (fun y : StepsOf s => y.1)).mono ?_
    intro y
    simp only [w, unary_length]
    exact hle y.1 y.2.val (by simpa [s] using y.2.isLt)
  have hs := step (fun y : StepsOf s => y.1) (fun y => y.2.val) (fun h => h.up s w) hacc
  exact (hn.bits.fold w hz.bits hs.bits).congr (fun x => by simp [w])

private theorem U.succ (ha : U m Γ a) : U m Γ (fun x => a x + 1) :=
  (ha.bits.cons true).congr fun x => (unary_succ (a x)).symm

private theorem U.add (ha : U m Γ a) (hb : U m Γ b) : U m Γ (fun x => a x + b x) := by
  refine hb.loop (fun x i => a x + i) ha (ha.bound.add hb.bound)
    (fun _ _ hi => Nat.add_le_add_left hi.le _) ?_
  intro Y d Δ r i lift acc
  exact acc.succ

private theorem U.sub (ha : U m Γ a) (hb : U m Γ b) : U m Γ (fun x => a x - b x) :=
  (ha.bits.drop hb).length.congr fun x => by simp

private theorem U.mul (ha : U m Γ a) (hb : U m Γ b) : U m Γ (fun x => a x * b x) := by
  refine hb.loop (fun x i => a x * i) (by simpa using (U.const (m := m) (Γ := Γ) 0))
    (ha.bound.mul hb.bound) (fun x _ hi => Nat.mul_le_mul_left (a x) hi.le) ?_
  intro Y d Δ r i lift acc
  exact (acc.add (lift ha)).congr fun y => (Nat.mul_succ ..).symm

private theorem U.zeroCase (ha : U m Γ a) (hy : U m Γ n) (hn : U m Γ k) :
    U m Γ (fun x => if a x = 0 then n x else k x) := by
  apply (ha.bits.cond none hy.bits hn.bits).congr
  intro x
  cases h : a x <;> simp [h, unary]

private theorem U.leCase (ha : U m Γ a) (hb : U m Γ b) (hy : U m Γ n) (hn : U m Γ k) :
    U m Γ (fun x => if a x ≤ b x then n x else k x) :=
  ((ha.sub hb).zeroCase hy hn).congr fun x => by simp [Nat.sub_eq_zero_iff_le]

theorem U.min (ha : U m Γ a) (hb : U m Γ b) : U m Γ (fun x => min (a x) (b x)) :=
  (ha.leCase hb ha hb).congr fun x => by split <;> omega

private theorem cap_mul (u c b : ℕ) : min (min u c * b) c = min (u * b) c := by
  by_cases h : b = 0
  · simp [h]
  rw [← Nat.mul_min_mul_right, min_assoc, min_eq_right (Nat.le_mul_of_pos_right c (by omega : 0 < b))]

/-- The machine multiplies only the capped prefix by the base. -/
private theorem U.cappedPow (ha : U m Γ a) (hn : U m Γ n) (hb : U m Γ b) :
    U m Γ (fun x => Min.min (a x ^ n x) (b x)) := by
  refine hn.loop (fun x i => Min.min (a x ^ i) (b x)) (by simpa using (U.const 1).min hb)
    hb.bound (fun _ _ _ => min_le_right ..) ?_
  intro Y d Δ r i lift acc
  exact ((acc.mul (lift ha)).min (lift hb)).congr fun y => by rw [cap_mul, Nat.pow_succ]

theorem U.pow2 (ha : U m Γ a) (hb : U m Γ b) : U m Γ (fun x => Min.min (2 ^ a x) (b x)) :=
  (U.const 2).cappedPow ha hb

/-- Count up to a bounded target using only a test for reaching the next value. -/
private theorem U.search (hn : U m Γ n) (f : X → ℕ) (hle : ∀ x, f x ≤ n x)
    (probe : ∀ {Y : Type} {d : Y → ℕ} {Δ : Y → Store} (r : Y → X) (u : Y → ℕ),
      (∀ {g : X → ℕ}, U m Γ g → U d Δ (fun y => g (r y))) →
      U d Δ u → U d Δ (fun y => if u y + 1 ≤ f (r y) then u y + 1 else u y)) :
    U m Γ f := by
  have h := hn.loop (fun x i => Min.min i (f x)) (by simpa using (U.const (m := m) (Γ := Γ) 0))
    hn.bound (fun _ _ hi => (min_le_left ..).trans hi.le) (by
      intro Y d Δ r i lift acc
      exact (probe r _ lift acc).congr fun y => by split <;> omega)
  exact h.congr fun x => min_eq_right (hle x)

private theorem U.div (ha : U m Γ a) (hb : U m Γ b) : U m Γ (fun x => a x / b x) := by
  refine ha.search _ (fun _ => Nat.div_le_self ..) ?_
  intro Y d Δ r u lift acc
  have h := (acc.succ.mul (lift hb)).leCase (lift ha) acc.succ acc
  apply ((lift hb).zeroCase acc h).congr
  intro y
  by_cases hz : b (r y) = 0
  · simp [hz]
  simp only [ite_eq_right hz, Nat.le_div_iff_mul_le (Nat.pos_of_ne_zero hz)]

private theorem U.log (ha : U m Γ a) (hb : U m Γ b) : U m Γ (fun x => Nat.log (a x) (b x)) := by
  refine hb.search _ (fun _ => Nat.log_le_self ..) ?_
  intro Y d Δ r u lift acc
  have power := (lift ha).cappedPow acc.succ (lift hb).succ
  have h := power.leCase (lift hb) acc.succ acc
  apply ((lift ha).leCase (U.const 1) acc h).congr
  intro y
  by_cases hbase : a (r y) ≤ 1
  · simp [hbase, Nat.log_of_left_le_one hbase]
  have hp := lt_of_not_ge hbase
  rw [ite_eq_right hbase]
  by_cases hz : b (r y) = 0
  · have hpos := Nat.pow_pos (show 0 < a (r y) by omega) (n := u y + 1)
    rw [hz, Nat.log_zero_right]
    split_ifs <;> omega
  simp only [Nat.le_log_iff_pow_le hp hz]
  split_ifs <;> omega

theorem U.op (ha : U m Γ a) (hb : U m Γ b) (op : Multi.Exec.Op) :
    U m Γ (fun x => op.apply (a x) (b x)) := by
  have z : U m Γ (fun _ => 0) := U.const 0
  have o : U m Γ (fun _ => 1) := U.const 1
  cases op <;> simp only [Exec.Op.apply]
  · exact ha.add hb
  · exact ha.sub hb
  · exact ha.mul hb
  · exact ha.div hb
  · exact (ha.sub (hb.mul (ha.div hb))).congr fun _ => Nat.mod_eq_sub_mul_div.symm
  · exact (ha.leCase hb (hb.leCase ha o z) z).congr fun _ => by split_ifs <;> omega
  · exact (hb.leCase ha z o).congr fun _ => by split_ifs <;> omega
  · exact ha.leCase hb o z
  · exact (ha.zeroCase z (hb.zeroCase z o)).congr fun _ => by split_ifs <;> omega
  · exact (ha.zeroCase (hb.zeroCase z o) o).congr fun _ => by split_ifs <;> omega
  · exact ha.log hb

end Multi.TM
