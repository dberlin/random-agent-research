module

public import ArityGate

/-! Compilation of a mixed bottom layer. Upper gates keep their indices, so
all probes strictly above the bottom can be replayed without changing depth. -/

@[expose] public section

namespace SelectiveLookup.Arity
open Finset
noncomputable section

variable {b B d f : ℕ}

/-- The upper circuit supplies the widths, pins, and rules. Its old layer
zero values are replaced, not fed as extra inputs to the mixed circuit. -/
structure Mixed (b B d f : ℕ) where
  shape : Circuit b B d
  bottom : ℕ → Gate b B f

namespace Mixed

variable (C : Mixed b B d f)

def vals (C : Mixed b B d f) (x : LookupInput b B) : ℕ → ℕ → ℕ → Bool
  | 0 => fun _ _ => false
  | j + 1 => fun l i =>
    if l < j then C.vals x j l i
    else if l = j then
      (if j = 0 then (C.bottom i).val x else (C.shape.upper j i).val (C.vals x j))
    else false

def eval (x : LookupInput b B) : Bool := C.vals x d (d - 1) 0

def corr : ℝ :=
  |Finset.expect (univ : Finset (LookupInput b B)) fun x =>
    tableSign (C.eval x) * ∏ i, tableSign (x.1 (x.2 i))|

def pins (a : UpperGate) : List Pin :=
  List.ofFn fun t : Fin (a.pins.length * width f) =>
    let u : Fin a.pins.length × Fin (width f) := finProdFinEquiv.symm t
    expandPin C.bottom u.2 (a.pins.get u.1)

def slots (a : UpperGate) : Fin (C.pins a).length ≃ Fin a.pins.length × Fin (width f) :=
  (finCongr (by simp [pins] : (C.pins a).length = a.pins.length * width f)).trans
    finProdFinEquiv.symm

theorem get_pin (a : UpperGate) (k : Fin (C.pins a).length) :
    (C.pins a).get k = expandPin C.bottom (C.slots a k).2 (a.pins.get (C.slots a k).1) := by
  rw [List.get_eq_getElem]
  simp only [pins, List.getElem_ofFn]
  rfl

def upper (a : UpperGate) : UpperGate :=
  ⟨C.pins a, expandRule (C.slots a) a.rule⟩

theorem upper_val (a : UpperGate) {x : LookupInput b B} {v w : ℕ → ℕ → Bool}
    (h : Related C.bottom x v w) : (C.upper a).val w = a.val v := by
  change (expandRule (C.slots a) a.rule).val (fun k => ((C.pins a).get k).val w) = _
  simp only [C.get_pin, expandPin_val h]
  exact expandRule_val (C.slots a) a.rule (fun i => selected C.bottom x (a.pins.get i))
    (fun i => (a.pins.get i).val v)

def compile : Circuit b B d where
  width l := if l = 0 then C.shape.width 0 * width f else C.shape.width l
  bottom k := (C.bottom (k / width f)).row ⟨k % width f, Nat.mod_lt _ (width_pos f)⟩
  upper l i := C.upper (C.shape.upper l i)

theorem row_index (i : ℕ) (t : Fin (width f)) :
    C.compile.bottom (i * width f + t.val) = (C.bottom i).row t := by
  have he : (i * width f + t.val) / width f = i := by
    rw [Nat.mul_comm, Nat.mul_add_div (width_pos f), Nat.div_eq_of_lt t.isLt, Nat.add_zero]
  have hm : (i * width f + t.val) % width f = t.val := by
    rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt t.isLt]
  simp only [compile, he]
  congr 1
  exact Fin.ext hm

theorem related (x : LookupInput b B) (j : ℕ) :
    Related C.bottom x (C.vals x (j + 1)) (C.compile.vals x (j + 1)) := by
  induction j with
  | zero =>
    constructor
    · intro i; simp [vals]
    · intro i t
      simp only [Circuit.vals, lt_self_iff_false, ite_false, ite_true, C.row_index]
    · intro l i; simp [Circuit.vals, vals]
  | succ j ih =>
    constructor
    · intro i; simpa only [vals, Nat.zero_lt_succ, ite_true] using ih.original i
    · intro i t; simpa only [Circuit.vals, Nat.zero_lt_succ, ite_true] using ih.rows i t
    · intro l i
      by_cases h : l + 1 < j + 1
      · simpa only [Circuit.vals, vals, h, ite_true] using ih.upper l i
      by_cases e : l + 1 = j + 1
      · simp only [Circuit.vals, vals, e, lt_self_iff_false, Nat.succ_ne_zero, ite_true, ite_false]
        exact C.upper_val (C.shape.upper (j + 1) i) ih
      · simp only [Circuit.vals, vals, h, e, ite_false]

theorem upper_eq (x : LookupInput b B) {j l : ℕ} (hj : 0 < j) (hl : 1 ≤ l) (i : ℕ) :
    C.compile.vals x j l i = C.vals x j l i := by
  cases j with
  | zero => omega
  | succ j =>
    cases l with
    | zero => omega
    | succ l => exact (C.related x j).upper l i

theorem eval_eq (h : C.shape.WF) (x : LookupInput b B) : C.compile.eval x = C.eval x :=
  C.upper_eq x (by have := h.two_le; omega) (by have := h.two_le; omega) _

theorem corr_eq (h : C.shape.WF) : C.compile.corr = C.corr := by
  simp only [Circuit.corr, corr, C.eval_eq h]

theorem order {q : ℕ} (h : C.shape.GroupOrderLe q) : C.compile.GroupOrderLe q := by
  intro j hj hd i hi
  apply (expandRule_order (C.slots (C.shape.upper j i)) _).mpr
  exact h j hj hd i (by simpa [compile, show j ≠ 0 by omega] using hi)

private theorem expand_source {j : ℕ} {p : Pin}
    (h : ∀ l i neg, p = .wire l i neg → l < j ∧ i < C.shape.width l)
    (t : Fin (width f)) {l i : ℕ} {neg : Bool}
    (hp : expandPin C.bottom t p = .wire l i neg) : l < j ∧ i < C.compile.width l := by
  cases p with
  | const c =>
    simp only [expandPin] at hp
    split at hp <;> cases hp
  | wire a k sign =>
    obtain ⟨ha, hk⟩ := h a k sign rfl
    cases a with
    | succ a =>
      simp only [expandPin] at hp
      split at hp <;> cases hp
      exact ⟨ha, by simpa [compile] using hk⟩
    | zero =>
      have hidx : k * width f + t.val < C.shape.width 0 * width f := by
        calc
          _ < (k + 1) * width f := by rw [Nat.succ_mul]; exact Nat.add_lt_add_left t.isLt _
          _ ≤ _ := Nat.mul_le_mul_right _ hk
      simp only [expandPin] at hp
      split at hp <;> split at hp <;> cases hp <;> exact ⟨ha, hidx⟩

theorem wf (h : C.shape.WF) : C.compile.WF := by
  refine ⟨h.two_le, ?_, ?_⟩
  · have hd := h.two_le
    simpa [compile, show d - 1 ≠ 0 by omega] using h.output
  · intro j hj hd i hi l k neg hp
    have hi' : i < C.shape.width j := by simpa [compile, show j ≠ 0 by omega] using hi
    change Pin.wire l k neg ∈ C.pins (C.shape.upper j i) at hp
    obtain ⟨t, ht⟩ := List.mem_iff_get.mp hp
    rw [C.get_pin] at ht
    refine C.expand_source (fun l' k' neg' he => h.wires j hj hd i hi' l' k' neg' ?_) _ ht
    rw [← he]
    exact List.get_mem _ _

private theorem pin_cost (Q : Pin → Bool) (hc : ∀ c, Q (.const c) = false)
    (hw : ∀ l i neg i' neg', Q (.wire l i neg) = Q (.wire l i' neg'))
    (p : Pin) (t : Fin (width f)) :
    (if Q (expandPin C.bottom t p) then 1 else 0 : ℕ) ≤ (if Q p then 1 else 0) := by
  cases p with
  | const c => simp only [expandPin]; split <;> simp [hc]
  | wire l k s =>
    cases l with
    | succ l => simp only [expandPin]; split <;> simp [hc]
    | zero =>
      simp only [expandPin]
      have hwire : ∀ i neg, Q (.wire 0 i neg) = Q (.wire 0 k s) := fun i neg => hw 0 i neg k s
      split <;> split <;> simp [hc, hwire]

theorem count (a : UpperGate) (Q : Pin → Bool) (hc : ∀ c, Q (.const c) = false)
    (hw : ∀ l i neg i' neg', Q (.wire l i neg) = Q (.wire l i' neg')) :
    ((C.pins a).filter Q).length ≤ width f * (a.pins.filter Q).length := by
  rw [Wires4.length_filter_eq_sum, Wires4.length_filter_eq_sum, ← Wires4.sum_fin_get,
    ← Wires4.sum_fin_get, ← (C.slots a).symm.sum_comp, Fintype.sum_prod_type, mul_sum]
  refine sum_le_sum fun i _ => ?_
  simp only [C.get_pin, Equiv.apply_symm_apply]
  apply le_trans (sum_le_sum fun t _ => C.pin_cost Q hc hw (a.pins.get i) t)
  simp

theorem outWires (l : ℕ) : C.compile.outWires l ≤ width f * C.shape.outWires l := by
  unfold Circuit.outWires
  rw [mul_sum]
  refine sum_le_sum fun j hj => ?_
  have hn : j ≠ 0 := by have := (mem_filter.mp hj).2; omega
  rw [show C.compile.width j = C.shape.width j by simp [compile, hn], mul_sum]
  exact sum_le_sum fun i _ => C.count (C.shape.upper j i)
    (fun | .wire l' _ _ => l' == l | .const _ => false) (fun _ => rfl) (by intros; rfl)

theorem wires : C.compile.wires ≤ 2 ^ f * C.shape.wires := by
  unfold Circuit.wires
  rw [← width_eq, mul_sum]
  exact sum_le_sum fun l _ => C.outWires l

theorem fanIn : C.compile.outputFanIn ≤ width f * C.shape.outputFanIn :=
  C.count (C.shape.upper (d - 1) 0) (fun | .wire _ _ _ => true | .const _ => false)
    (fun _ => rfl) (by intros; rfl)

/-- Only the logarithm of the replication factor is paid at a symmetric output. -/
theorem outputCost : C.compile.outputCost ≤ C.shape.outputCost + Real.log (width f) := by
  have ho : (1 : ℝ) ≤ width f := by exact_mod_cast (show 1 ≤ width f from width_pos f)
  have hp : (0 : ℝ) < width f := by linarith
  have hn := Real.log_nonneg ho
  have hf : (C.compile.outputFanIn : ℝ) ≤ width f * (C.shape.outputFanIn : ℝ) := by
    exact_mod_cast C.fanIn
  have ha : Real.log (1 + C.compile.outputFanIn) ≤
      Real.log (1 + C.shape.outputFanIn) + Real.log (width f) := by
    rw [← Real.log_mul (by positivity) hp.ne']
    exact Real.log_le_log (by positivity) (by nlinarith)
  unfold Circuit.outputCost
  rw [show (C.compile.upper (d - 1) 0).rule =
    expandRule (C.slots (C.shape.upper (d - 1) 0)) (C.shape.upper (d - 1) 0).rule from rfl]
  cases (C.shape.upper (d - 1) 0).rule <;> simp only [expandRule, zero_add] <;> assumption

end Mixed
end
end SelectiveLookup.Arity
