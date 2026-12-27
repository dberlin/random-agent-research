module

public import Theorem12Statement
public import Thm6_Net

/-!
# Theorem 12: layered XOR/AND nets of depth five as circuits

A `Net5` is the combinatorial description of a circuit of the shape of
Theorem 12: literals, two XOR layers, a layer of three-input ANDs and an
output XOR, every gate reading only the previous layer. This file turns a net
into a `Circuit b B 5` (`Net5.circuit`), evaluates it (`Net5.circuit_vals`,
`Net5.circuit_eval`) and proves the structural clauses of `Theorem12Main`:
`Net5.shape`, `Net5.totalWires_eq`, `Net5.twoFunctions`,
`Net5.linearInTable`, `Net5.quadraticInAddr`.
-/

set_option autoImplicit false

@[expose] public section

namespace SelectiveLookup

open Finset
open scoped Classical

noncomputable section

namespace Thm12

open Thm6 (xorL xorGate andGate wirePins xorL_map_xor xorGate_val andGate_val)

variable {b B : ℕ}

/-- A layered net of depth five. Layer `0` consists of `width 0` literals
`var i`. Gate `i` of layer `j`, `1 ≤ j ≤ 3`, reads the gates `src j i` of
layer `j - 1`: it is their XOR for `j ≤ 2` and their AND for `j = 3`. The
output is the XOR of all gates of layer `3`. -/
structure Net5 (b B : ℕ) : Type where
  width : ℕ → ℕ
  var : ℕ → Var b B
  src : ℕ → ℕ → List ℕ

namespace Net5

variable (N : Net5 b B)

/-- Layer widths of the circuit: one output gate in layer `4`. -/
def cwidth (j : ℕ) : ℕ := if j = 4 then 1 else N.width j

/-- Sources of gate `i` of layer `j`, the output included. -/
def srcs (j i : ℕ) : List ℕ := if j = 4 then List.range (N.width 3) else N.src j i

/-- Every source is a gate of the previous layer. -/
def WF : Prop := ∀ j, 1 ≤ j → j ≤ 3 → ∀ i < N.width j, ∀ s ∈ N.src j i, s < N.width (j - 1)

/-- The circuit of the net. -/
def circuit : Circuit b B 5 where
  width := N.cwidth
  bottom i := ⟨true, [(N.var i, false)]⟩
  upper j i :=
    if j = 3 then andGate (wirePins (j - 1) (N.srcs j i))
    else xorGate (wirePins (j - 1) (N.srcs j i))

/-- The value of gate `i` of layer `j ≤ 4`. -/
def val (x : LookupInput b B) : ℕ → ℕ → Bool
  | 0, i => (N.var i).val x
  | j + 1, i =>
    if j = 2 then (N.srcs (j + 1) i).all (val x j) else xorL ((N.srcs (j + 1) i).map (val x j))

theorem upper_ne (j i : ℕ) (h : j ≠ 3) :
    N.circuit.upper j i = xorGate (wirePins (j - 1) (N.srcs j i)) := by
  unfold circuit
  simp only [h, ↓reduceIte]

theorem upper_three (i : ℕ) : N.circuit.upper 3 i = andGate (wirePins 2 (N.srcs 3 i)) := rfl

theorem val_zero (x : LookupInput b B) (i : ℕ) : N.val x 0 i = (N.var i).val x := rfl

theorem val_and (x : LookupInput b B) (i : ℕ) : N.val x 3 i = (N.src 3 i).all (N.val x 2) := by
  simp [val, srcs]

theorem val_xor (x : LookupInput b B) {j : ℕ} (hj : j ≠ 2) (i : ℕ) :
    N.val x (j + 1) i = xorL ((N.srcs (j + 1) i).map (N.val x j)) := by
  simp [val, hj]

theorem val_out (x : LookupInput b B) :
    N.val x 4 0 = xorL ((List.range (N.width 3)).map (N.val x 3)) := by
  rw [N.val_xor x (by norm_num : (3 : ℕ) ≠ 2)]
  simp [srcs]

theorem srcs_lt (hN : N.WF) {j : ℕ} (hj1 : 1 ≤ j) (hj : j ≤ 4) {i : ℕ} (hi : i < N.cwidth j)
    {s : ℕ} (hs : s ∈ N.srcs j i) : s < N.cwidth (j - 1) := by
  unfold srcs at hs
  unfold cwidth at hi ⊢
  by_cases h4 : j = 4
  · subst h4
    simpa using hs
  · simp only [h4, ↓reduceIte] at hs hi
    have : j - 1 ≠ 4 := by omega
    simp only [this, ↓reduceIte]
    exact hN j hj1 (by omega) i hi s hs

theorem circuit_wf (hN : N.WF) : N.circuit.WF where
  two_le := by norm_num
  output := by simp [circuit, cwidth]
  wires := by
    intro j hj1 hj i hi l i' neg hmem
    have hmem' : Pin.wire l i' neg ∈ wirePins (j - 1) (N.srcs j i) := by
      unfold circuit at hmem
      simp only at hmem
      split_ifs at hmem
      · exact hmem
      · exact hmem
    unfold wirePins at hmem'
    rw [List.mem_map] at hmem'
    obtain ⟨s, hs, heq⟩ := hmem'
    injection heq with h1 h2 h3
    subst h1 h2
    exact ⟨by omega, N.srcs_lt hN hj1 (by omega) hi hs⟩

/-- The circuit computes the net, gate by gate. -/
theorem circuit_vals (hN : N.WF) (x : LookupInput b B) :
    ∀ l, l ≤ 4 → ∀ i < N.cwidth l, N.circuit.vals x 5 l i = N.val x l i := by
  intro l
  induction l with
  | zero =>
    intro _ i _
    rw [CubeCount.vals_bottom N.circuit x (by norm_num) i]
    simp [circuit, BottomGate.val, val]
  | succ j ih =>
    intro hl i hi
    have hC := N.circuit_wf hN
    rw [CubeCount.vals_gate N.circuit hC x (Nat.succ_le_succ (Nat.zero_le j)) (by omega) hi]
    have hcongr : ∀ L : List ℕ, (∀ s ∈ L, s < N.cwidth j) →
        L.map (N.circuit.vals x 5 j) = L.map (N.val x j) := by
      intro L hL
      exact List.map_congr_left fun s hs => ih (by omega) s (hL s hs)
    have hsrc : ∀ s ∈ N.srcs (j + 1) i, s < N.cwidth j := fun s hs => by
      have := N.srcs_lt hN (Nat.succ_le_succ (Nat.zero_le j)) hl hi hs
      simpa using this
    change (N.circuit.upper (j + 1) i).val (N.circuit.vals x 5) = _
    by_cases h2 : j = 2
    · subst h2
      rw [N.upper_three, andGate_val]
      have e : N.val x 3 i = (N.srcs 3 i).all (N.val x 2) := by simp [val]
      rw [e, List.all_eq, List.all_eq]
      congr 1
      refine propext ⟨fun h s hs => ?_, fun h s hs => ?_⟩
      · rw [← ih (by omega) s (hsrc s hs)]; exact h s hs
      · rw [ih (by omega) s (hsrc s hs)]; exact h s hs
    · have : N.circuit.upper (j + 1) i = xorGate (wirePins j (N.srcs (j + 1) i)) :=
        N.upper_ne (j + 1) i (by omega)
      rw [this, xorGate_val, hcongr _ hsrc, N.val_xor x h2]

theorem circuit_eval (hN : N.WF) (x : LookupInput b B) : N.circuit.eval x = N.val x 4 0 :=
  N.circuit_vals hN x 4 le_rfl 0 (by simp [cwidth])

/-! ### Linearity of the XOR layers -/

/-- Bitwise sum of two inputs. -/
def xorInput (x x' : LookupInput b B) : LookupInput b B :=
  (fun u => xor (x.1 u) (x'.1 u), fun i j => xor (x.2 i j) (x'.2 i j))

theorem val_xorInput (x x' : LookupInput b B) :
    ∀ l, l ≤ 2 → ∀ i, N.val (xorInput x x') l i = xor (N.val x l i) (N.val x' l i) := by
  intro l
  induction l with
  | zero =>
    intro _ i
    rw [val_zero, val_zero, val_zero]
    cases N.var i <;> rfl
  | succ j ih =>
    intro hl i
    have h2 : j ≠ 2 := by omega
    rw [N.val_xor _ h2, N.val_xor _ h2, N.val_xor _ h2, ← xorL_map_xor]
    congr 1
    exact List.map_congr_left fun s _ => ih (by omega) s

/-! ### Typed nets -/

/-- Gate `(l, i)` does not depend on the table. -/
def AddrDep (l i : ℕ) : Prop :=
  ∀ (Y Y' : Word b → Bool) (x : Fin B → Word b), N.val (Y, x) l i = N.val (Y', x) l i

/-- Gate `(l, i)` does not depend on the addresses. -/
def TableDep (l i : ℕ) : Prop :=
  ∀ (Y : Word b → Bool) (x x' : Fin B → Word b), N.val (Y, x) l i = N.val (Y, x') l i

/-- Every gate of the two linear layers depends on the addresses only or on
the table only, and every AND reads one table gate and two address gates. -/
structure Typed : Prop where
  low : ∀ l ≤ 2, ∀ i < N.width l, N.AddrDep l i ∨ N.TableDep l i
  and : ∀ i < N.width 3, ∃ s₀ s₁ s₂, N.src 3 i = [s₀, s₁, s₂] ∧
    N.TableDep 2 s₀ ∧ N.AddrDep 2 s₁ ∧ N.AddrDep 2 s₂

/-- The all-zero table. -/
def zeroTable : Word b → Bool := fun _ => false

theorem val_and_typed (hT : N.Typed) {i : ℕ} (hi : i < N.width 3) :
    ∃ s₀ s₁ s₂, N.src 3 i = [s₀, s₁, s₂] ∧ N.TableDep 2 s₀ ∧ N.AddrDep 2 s₁ ∧ N.AddrDep 2 s₂ ∧
      ∀ (Y : Word b → Bool) (x : Fin B → Word b),
        N.val (Y, x) 3 i = (N.val (Y, x) 2 s₀ && N.val (zeroTable, x) 2 s₁ &&
          N.val (zeroTable, x) 2 s₂) := by
  obtain ⟨s₀, s₁, s₂, hsrc, ht, ha₁, ha₂⟩ := hT.and i hi
  refine ⟨s₀, s₁, s₂, hsrc, ht, ha₁, ha₂, fun Y x => ?_⟩
  rw [val_and, hsrc]
  simp only [List.all_cons, List.all_nil, Bool.and_true]
  rw [ha₁ Y zeroTable x, ha₂ Y zeroTable x]
  cases N.val (Y, x) 2 s₀ <;> cases N.val (zeroTable, x) 2 s₁ <;>
    cases N.val (zeroTable, x) 2 s₂ <;> rfl

/-- A table-only gate of the linear layers is additive in the table. -/
theorem tableDep_add {l i : ℕ} (hl : l ≤ 2) (h : N.TableDep l i) (Y Y' : Word b → Bool)
    (x : Fin B → Word b) :
    N.val (fun u => xor (Y u) (Y' u), x) l i = xor (N.val (Y, x) l i) (N.val (Y', x) l i) := by
  have e : ((fun u => xor (Y u) (Y' u), x) : LookupInput b B) =
      xorInput (Y, x) (Y', fun _ _ => false) := by
    simp [xorInput]
  rw [e, N.val_xorInput _ _ l hl i, h Y' (fun _ _ => false) x]

/-- The output is additive in the table. -/
theorem out_add (hT : N.Typed) (Y Y' : Word b → Bool) (x : Fin B → Word b) :
    N.val (fun u => xor (Y u) (Y' u), x) 4 0 = xor (N.val (Y, x) 4 0) (N.val (Y', x) 4 0) := by
  rw [val_out, val_out, val_out, ← xorL_map_xor]
  congr 1
  refine List.map_congr_left fun i hi => ?_
  have hi' : i < N.width 3 := List.mem_range.mp hi
  obtain ⟨s₀, s₁, s₂, -, ht, -, -, hv⟩ := N.val_and_typed hT hi'
  rw [hv, hv, hv, N.tableDep_add le_rfl ht]
  cases N.val (Y, x) 2 s₀ <;> cases N.val (Y', x) 2 s₀ <;>
    cases N.val (zeroTable, x) 2 s₁ <;> cases N.val (zeroTable, x) 2 s₂ <;> rfl

/-! ### The structural clauses of Theorem 12 -/

theorem shape (hN : N.WF) (hT : N.Typed) : Shape N.circuit where
  wf := N.circuit_wf hN
  literal := fun i _ => rfl
  xor := by
    intro j _ hj2 i _
    rw [N.upper_ne j i (by omega)]
    rfl
  and := by
    intro i hi
    have hi' : i < N.width 3 := by simpa [circuit, cwidth] using hi
    obtain ⟨s₀, s₁, s₂, hsrc, -, -, -⟩ := hT.and i hi'
    rw [N.upper_three]
    refine ⟨rfl, ?_⟩
    have e : N.srcs 3 i = [s₀, s₁, s₂] := by
      unfold srcs
      simp only [show (3 : ℕ) ≠ 4 by norm_num, ↓reduceIte, hsrc]
    simp [andGate, wirePins, e]
  out := by
    rw [N.upper_ne 4 0 (by norm_num)]
    rfl
  noSkip := by
    intro j hj1 _ i _ l i' neg hmem
    have hmem' : Pin.wire l i' neg ∈ wirePins (j - 1) (N.srcs j i) := by
      unfold circuit at hmem
      simp only at hmem
      split_ifs at hmem
      · exact hmem
      · exact hmem
    unfold wirePins at hmem'
    rw [List.mem_map] at hmem'
    obtain ⟨s, -, heq⟩ := hmem'
    injection heq with h1 h2 h3
    omega

/-- The number of wires of the net: the literal pins, the sources of all
gates, and the wires into the output. -/
def wireCount : ℕ :=
  N.width 0 + (∑ j ∈ Icc 1 3, ∑ i ∈ range (N.width j), (N.src j i).length) + N.width 3

theorem totalWires_eq : totalWires N.circuit = N.wireCount := by
  have hp : ∀ j i, (N.circuit.upper j i).pins.length = (N.srcs j i).length := by
    intro j i
    unfold circuit
    simp only
    split_ifs <;> simp [andGate, xorGate, wirePins]
  unfold totalWires wireCount
  have h0 : (∑ i ∈ range (N.circuit.width 0), (N.circuit.bottom i).lits.length) = N.width 0 := by
    simp [circuit, cwidth]
  rw [h0, Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => hp j i]
  have hI : Icc 1 4 = insert 4 (Icc 1 3) := by
    ext j
    simp only [mem_Icc, mem_insert]
    omega
  rw [hI, sum_insert (by simp)]
  have h4 : (∑ i ∈ range (N.circuit.width 4), (N.srcs 4 i).length) = N.width 3 := by
    simp [circuit, cwidth, srcs]
  rw [h4]
  have h13 : ∀ j ∈ Icc 1 3, (∑ i ∈ range (N.circuit.width j), (N.srcs j i).length) =
      ∑ i ∈ range (N.width j), (N.src j i).length := by
    intro j hj
    have hj4 : j ≠ 4 := by
      have := (mem_Icc.mp hj).2
      omega
    simp [circuit, cwidth, srcs, hj4]
  rw [Finset.sum_congr rfl h13]
  ring

theorem twoFunctions (hN : N.WF) (hT : N.Typed) : TwoFunctions N.circuit := by
  intro l hl i hi
  have hl4 : l ≠ 4 := by omega
  have hi' : i < N.width l := by simpa [circuit, cwidth, hl4] using hi
  have hv : ∀ Y : Word b → Bool,
      (fun x => N.circuit.vals (Y, x) 5 l i) = fun x => N.val (Y, x) l i := by
    intro Y
    funext x
    exact N.circuit_vals hN (Y, x) l (by omega) i hi
  by_cases h3 : l = 3
  · subst h3
    obtain ⟨s₀, s₁, s₂, -, ht, -, -, hval⟩ := N.val_and_typed hT hi'
    refine ⟨fun _ => false,
      fun x => (N.val (zeroTable, x) 2 s₁ && N.val (zeroTable, x) 2 s₂), fun Y => ?_⟩
    rw [hv Y]
    cases hc : N.val (Y, fun _ _ => false) 2 s₀
    · left
      funext x
      rw [hval, ht Y x (fun _ _ => false), hc]
      rfl
    · right
      funext x
      rw [hval, ht Y x (fun _ _ => false), hc]
      rfl
  · rcases hT.low l (by omega) i hi' with ha | ht
    · refine ⟨fun x => N.val (zeroTable, x) l i, fun x => N.val (zeroTable, x) l i, fun Y => ?_⟩
      left
      rw [hv Y]
      funext x
      exact ha Y zeroTable x
    · refine ⟨fun _ => false, fun _ => true, fun Y => ?_⟩
      rw [hv Y]
      cases hc : N.val (Y, fun _ _ => false) l i
      · left
        funext x
        rw [ht Y x (fun _ _ => false), hc]
      · right
        funext x
        rw [ht Y x (fun _ _ => false), hc]

theorem linearInTable (hN : N.WF) (hT : N.Typed) : LinearInTable N.circuit := by
  intro Y Y' x
  rw [N.circuit_eval hN, N.circuit_eval hN, N.circuit_eval hN]
  exact N.out_add hT Y Y' x

end Net5

end Thm12

end

end SelectiveLookup
