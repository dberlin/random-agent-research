module

public import Theorem6Statement
public import CubeCount

/-!
# Theorem 6: layered XOR/AND nets as circuits

A `Net` is the combinatorial description of a circuit of the shape of
Theorem 6: literals, three XOR layers, a layer of ANDs and an output XOR, every
gate reading only the previous layer. This file turns a net into a `Circuit`
(`Net.circuit`), evaluates it (`Net.circuit_vals`, `Net.circuit_eval`), and
proves the structural clauses of `Theorem6Main` for it: `Net.shape`,
`Net.totalWires_eq`, `Net.twoFunctions`.
-/

set_option autoImplicit false

@[expose] public section

namespace SelectiveLookup

open Finset
open scoped Classical

noncomputable section

namespace Thm6

/-! ### Lists of bits -/

/-- The XOR of a list of bits. -/
def xorL (l : List Bool) : Bool := l.foldr xor false

@[simp] theorem xorL_nil : xorL [] = false := rfl

@[simp] theorem xorL_cons (a : Bool) (l : List Bool) : xorL (a :: l) = xor a (xorL l) := rfl

theorem xorL_map_xor {α : Type} (L : List α) (f g : α → Bool) :
    xorL (L.map fun s => xor (f s) (g s)) = xor (xorL (L.map f)) (xorL (L.map g)) := by
  induction L with
  | nil => rfl
  | cons a L ih =>
    simp only [List.map_cons, xorL_cons, ih]
    cases f a <;> cases g a <;> cases xorL (L.map f) <;> cases xorL (L.map g) <;> rfl

theorem sum_get_eq_countP {α : Type} (L : List α) (g : α → Bool) :
    (∑ j : Fin L.length, if g (L.get j) = true then 1 else 0) = L.countP g := by
  induction L with
  | nil => simp
  | cons a L ih =>
    rw [List.countP_cons, ← ih]
    simp only [List.length_cons, Fin.sum_univ_succ, List.get_cons_zero]
    rw [add_comm]
    rfl

theorem card_filter_get {α : Type} (L : List α) (g : α → Bool) :
    (univ.filter fun j : Fin L.length => g (L.get j) = true).card = L.countP g := by
  rw [card_filter]
  exact sum_get_eq_countP L g

theorem countP_parity {α : Type} (L : List α) (g : α → Bool) :
    decide (L.countP g % 2 = 1) = xorL (L.map g) := by
  induction L with
  | nil => simp
  | cons a L ih =>
    rw [List.countP_cons, List.map_cons, xorL_cons, ← ih]
    cases h : g a
    · simp
    · simp only [↓reduceIte, Bool.true_xor]
      rcases Nat.mod_two_eq_zero_or_one (L.countP g) with h0 | h1
      · have : (L.countP g + 1) % 2 = 1 := by omega
        simp [h0, this]
      · have : (L.countP g + 1) % 2 = 0 := by omega
        simp [h1, this]

theorem countP_eq_length_iff_all {α : Type} (L : List α) (g : α → Bool) :
    decide (L.countP g = L.length) = L.all g := by
  rw [Bool.eq_iff_iff]
  simp only [decide_eq_true_eq, List.all_eq_true]
  exact List.countP_eq_length

/-! ### Gates -/

/-- An XOR gate with the given pins. -/
def xorGate (pins : List Pin) : UpperGate :=
  ⟨pins, Rule.symmetric fun n => decide (n % 2 = 1)⟩

/-- An AND gate with the given pins. -/
def andGate (pins : List Pin) : UpperGate :=
  ⟨pins, Rule.symmetric fun n => decide (n = pins.length)⟩

/-- Positive wires from gates `L` of layer `l`. -/
def wirePins (l : ℕ) (L : List ℕ) : List Pin := L.map fun s => Pin.wire l s false

theorem countP_wirePins (l : ℕ) (L : List ℕ) (prev : ℕ → ℕ → Bool) :
    (wirePins l L).countP (fun p => p.val prev) = L.countP (prev l) := by
  unfold wirePins
  rw [List.countP_map]
  congr 1
  funext s
  simp [Pin.val]

theorem sym_val (pins : List Pin) (f : ℕ → Bool) (prev : ℕ → ℕ → Bool) :
    (⟨pins, Rule.symmetric f⟩ : UpperGate).val prev = f (pins.countP fun p => p.val prev) := by
  unfold UpperGate.val Rule.val
  simp only
  rw [card_filter_get pins fun p => p.val prev]

theorem xorGate_val (l : ℕ) (L : List ℕ) (prev : ℕ → ℕ → Bool) :
    (xorGate (wirePins l L)).val prev = xorL (L.map (prev l)) := by
  unfold xorGate
  rw [sym_val, countP_wirePins, countP_parity]

theorem andGate_val (l : ℕ) (L : List ℕ) (prev : ℕ → ℕ → Bool) :
    (andGate (wirePins l L)).val prev = L.all (prev l) := by
  unfold andGate
  rw [sym_val, countP_wirePins]
  have : (wirePins l L).length = L.length := by simp [wirePins]
  rw [this, countP_eq_length_iff_all]

/-! ### Nets -/

variable {b B : ℕ}

/-- A layered net. Layer `0` consists of `width 0` literals `var i`. Gate `i`
of layer `j`, `1 ≤ j ≤ 4`, reads the gates `src j i` of layer `j - 1`: it is
their XOR for `j ≤ 3` and their AND for `j = 4`. The output is the XOR of all
gates of layer `4`. -/
structure Net (b B : ℕ) : Type where
  width : ℕ → ℕ
  var : ℕ → Var b B
  src : ℕ → ℕ → List ℕ

namespace Net

variable (N : Net b B)

/-- Layer widths of the circuit: one output gate in layer `5`. -/
def cwidth (j : ℕ) : ℕ := if j = 5 then 1 else N.width j

/-- Sources of gate `i` of layer `j`, the output included. -/
def srcs (j i : ℕ) : List ℕ := if j = 5 then List.range (N.width 4) else N.src j i

/-- Every source is a gate of the previous layer. -/
def WF : Prop := ∀ j, 1 ≤ j → j ≤ 4 → ∀ i < N.width j, ∀ s ∈ N.src j i, s < N.width (j - 1)

/-- The circuit of the net. -/
def circuit : Circuit b B 6 where
  width := N.cwidth
  bottom i := ⟨true, [(N.var i, false)]⟩
  upper j i :=
    if j = 4 then andGate (wirePins (j - 1) (N.srcs j i)) else xorGate (wirePins (j - 1) (N.srcs j i))

/-- The value of gate `i` of layer `j ≤ 5`. -/
def val (x : LookupInput b B) : ℕ → ℕ → Bool
  | 0, i => (N.var i).val x
  | j + 1, i =>
    if j = 3 then (N.srcs (j + 1) i).all (val x j) else xorL ((N.srcs (j + 1) i).map (val x j))

theorem upper_ne (j i : ℕ) (h : j ≠ 4) :
    N.circuit.upper j i = xorGate (wirePins (j - 1) (N.srcs j i)) := by
  unfold circuit
  simp only [h, ↓reduceIte]

theorem upper_four (i : ℕ) : N.circuit.upper 4 i = andGate (wirePins 3 (N.srcs 4 i)) := rfl

theorem val_zero (x : LookupInput b B) (i : ℕ) : N.val x 0 i = (N.var i).val x := rfl

theorem val_and (x : LookupInput b B) (i : ℕ) : N.val x 4 i = (N.src 4 i).all (N.val x 3) := by
  simp [val, srcs]

theorem val_xor (x : LookupInput b B) {j : ℕ} (hj : j ≠ 3) (i : ℕ) :
    N.val x (j + 1) i = xorL ((N.srcs (j + 1) i).map (N.val x j)) := by
  simp [val, hj]

theorem val_out (x : LookupInput b B) :
    N.val x 5 0 = xorL ((List.range (N.width 4)).map (N.val x 4)) := by
  rw [N.val_xor x (by norm_num : (4 : ℕ) ≠ 3)]
  simp [srcs]

theorem srcs_lt (hN : N.WF) {j : ℕ} (hj1 : 1 ≤ j) (hj : j ≤ 5) {i : ℕ} (hi : i < N.cwidth j)
    {s : ℕ} (hs : s ∈ N.srcs j i) : s < N.cwidth (j - 1) := by
  unfold srcs at hs
  unfold cwidth at hi ⊢
  by_cases h5 : j = 5
  · subst h5
    simpa using hs
  · simp only [h5, ↓reduceIte] at hs hi
    have : j - 1 ≠ 5 := by omega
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
    ∀ l, l ≤ 5 → ∀ i < N.cwidth l, N.circuit.vals x 6 l i = N.val x l i := by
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
        L.map (N.circuit.vals x 6 j) = L.map (N.val x j) := by
      intro L hL
      exact List.map_congr_left fun s hs => ih (by omega) s (hL s hs)
    have hsrc : ∀ s ∈ N.srcs (j + 1) i, s < N.cwidth j := fun s hs => by
      have := N.srcs_lt hN (Nat.succ_le_succ (Nat.zero_le j)) hl hi hs
      simpa using this
    change (N.circuit.upper (j + 1) i).val (N.circuit.vals x 6) = _
    by_cases h3 : j = 3
    · subst h3
      rw [N.upper_four, andGate_val]
      have e : N.val x 4 i = (N.srcs 4 i).all (N.val x 3) := by simp [val]
      rw [e, List.all_eq, List.all_eq]
      congr 1
      refine propext ⟨fun h s hs => ?_, fun h s hs => ?_⟩
      · rw [← ih (by omega) s (hsrc s hs)]; exact h s hs
      · rw [ih (by omega) s (hsrc s hs)]; exact h s hs
    · have : N.circuit.upper (j + 1) i = xorGate (wirePins j (N.srcs (j + 1) i)) :=
        N.upper_ne (j + 1) i (by omega)
      rw [this, xorGate_val, hcongr _ hsrc, N.val_xor x h3]

theorem circuit_eval (hN : N.WF) (x : LookupInput b B) : N.circuit.eval x = N.val x 5 0 :=
  N.circuit_vals hN x 5 le_rfl 0 (by simp [cwidth])

/-! ### Linearity of the XOR layers -/

/-- Bitwise sum of two inputs. -/
def xorInput (x x' : LookupInput b B) : LookupInput b B :=
  (fun u => xor (x.1 u) (x'.1 u), fun i j => xor (x.2 i j) (x'.2 i j))

theorem val_xorInput (x x' : LookupInput b B) :
    ∀ l, l ≤ 3 → ∀ i, N.val (xorInput x x') l i = xor (N.val x l i) (N.val x' l i) := by
  intro l
  induction l with
  | zero =>
    intro _ i
    rw [val_zero, val_zero, val_zero]
    cases N.var i <;> rfl
  | succ j ih =>
    intro hl i
    have h3 : j ≠ 3 := by omega
    rw [N.val_xor _ h3, N.val_xor _ h3, N.val_xor _ h3, ← xorL_map_xor]
    congr 1
    exact List.map_congr_left fun s _ => ih (by omega) s

/-! ### Typed nets -/

/-- Gate `(l, i)` does not depend on the table. -/
def AddrDep (l i : ℕ) : Prop :=
  ∀ (Y Y' : Word b → Bool) (x : Fin B → Word b), N.val (Y, x) l i = N.val (Y', x) l i

/-- Gate `(l, i)` does not depend on the addresses. -/
def TableDep (l i : ℕ) : Prop :=
  ∀ (Y : Word b → Bool) (x x' : Fin B → Word b), N.val (Y, x) l i = N.val (Y, x') l i

/-- Every gate of the linear layers depends on the addresses only or on the
table only, and every AND reads one table gate followed by at most `k` address
gates. -/
structure Typed (k : ℕ) : Prop where
  low : ∀ l ≤ 3, ∀ i < N.width l, N.AddrDep l i ∨ N.TableDep l i
  and : ∀ i < N.width 4, ∃ s₀ rest, N.src 4 i = s₀ :: rest ∧ rest.length ≤ k ∧
    N.TableDep 3 s₀ ∧ ∀ s ∈ rest, N.AddrDep 3 s

/-- The all-zero table. -/
def zeroTable : Word b → Bool := fun _ => false

theorem val_and_typed {k : ℕ} (hT : N.Typed k) {i : ℕ} (hi : i < N.width 4) :
    ∃ s₀ rest, N.src 4 i = s₀ :: rest ∧ rest.length ≤ k ∧ N.TableDep 3 s₀ ∧
      (∀ s ∈ rest, N.AddrDep 3 s) ∧
      ∀ (Y : Word b → Bool) (x : Fin B → Word b),
        N.val (Y, x) 4 i = (N.val (Y, x) 3 s₀ && rest.all (N.val (zeroTable, x) 3)) := by
  obtain ⟨s₀, rest, hsrc, hlen, ht, ha⟩ := hT.and i hi
  refine ⟨s₀, rest, hsrc, hlen, ht, ha, fun Y x => ?_⟩
  rw [val_and, hsrc, List.all_cons]
  congr 1
  rw [List.all_eq, List.all_eq]
  congr 1
  refine propext ⟨fun h s hs => ?_, fun h s hs => ?_⟩
  · rw [← ha s hs Y zeroTable x]; exact h s hs
  · rw [ha s hs Y zeroTable x]; exact h s hs

/-- A table-only gate of the linear layers is additive in the table. -/
theorem tableDep_add {l i : ℕ} (hl : l ≤ 3) (h : N.TableDep l i) (Y Y' : Word b → Bool)
    (x : Fin B → Word b) :
    N.val (fun u => xor (Y u) (Y' u), x) l i = xor (N.val (Y, x) l i) (N.val (Y', x) l i) := by
  have e : ((fun u => xor (Y u) (Y' u), x) : LookupInput b B) =
      xorInput (Y, x) (Y', fun _ _ => false) := by
    simp [xorInput]
  rw [e, N.val_xorInput _ _ l hl i, h Y' (fun _ _ => false) x]

/-- The output is additive in the table. -/
theorem out_add {k : ℕ} (hT : N.Typed k) (Y Y' : Word b → Bool) (x : Fin B → Word b) :
    N.val (fun u => xor (Y u) (Y' u), x) 5 0 = xor (N.val (Y, x) 5 0) (N.val (Y', x) 5 0) := by
  rw [val_out, val_out, val_out, ← xorL_map_xor]
  congr 1
  refine List.map_congr_left fun i hi => ?_
  have hi' : i < N.width 4 := List.mem_range.mp hi
  obtain ⟨s₀, rest, -, -, ht, -, hv⟩ := N.val_and_typed hT hi'
  rw [hv, hv, hv, N.tableDep_add le_rfl ht]
  cases N.val (Y, x) 3 s₀ <;> cases N.val (Y', x) 3 s₀ <;>
    cases rest.all (N.val (zeroTable, x) 3) <;> rfl

/-! ### The structural clauses of Theorem 6 -/

theorem shape {k : ℕ} (hN : N.WF) (hT : N.Typed k) : Shape k N.circuit where
  wf := N.circuit_wf hN
  literal := fun i _ => rfl
  xor := by
    intro j _ hj3 i _
    rw [N.upper_ne j i (by omega)]
    rfl
  and := by
    intro i hi
    have hi' : i < N.width 4 := by simpa [circuit, cwidth] using hi
    obtain ⟨s₀, rest, hsrc, hlen, -, -⟩ := hT.and i hi'
    rw [N.upper_four]
    refine ⟨rfl, ?_⟩
    have e : N.srcs 4 i = s₀ :: rest := by
      unfold srcs
      simp only [show (4 : ℕ) ≠ 5 by norm_num, ↓reduceIte, hsrc]
    simp only [andGate, wirePins, List.length_map, e, List.length_cons]
    omega
  out := by
    rw [N.upper_ne 5 0 (by norm_num)]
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
  N.width 0 + (∑ j ∈ Icc 1 4, ∑ i ∈ range (N.width j), (N.src j i).length) + N.width 4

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
  have hI : Icc 1 5 = insert 5 (Icc 1 4) := by
    ext j
    simp only [mem_Icc, mem_insert]
    omega
  rw [hI, sum_insert (by simp)]
  have h5 : (∑ i ∈ range (N.circuit.width 5), (N.srcs 5 i).length) = N.width 4 := by
    simp [circuit, cwidth, srcs]
  rw [h5]
  have h14 : ∀ j ∈ Icc 1 4, (∑ i ∈ range (N.circuit.width j), (N.srcs j i).length) =
      ∑ i ∈ range (N.width j), (N.src j i).length := by
    intro j hj
    have hj5 : j ≠ 5 := by
      have := (mem_Icc.mp hj).2
      omega
    simp [circuit, cwidth, srcs, hj5]
  rw [Finset.sum_congr rfl h14]
  ring

theorem twoFunctions {k : ℕ} (hN : N.WF) (hT : N.Typed k) : TwoFunctions N.circuit := by
  intro l hl i hi
  have hl5 : l ≠ 5 := by omega
  have hi' : i < N.width l := by simpa [circuit, cwidth, hl5] using hi
  have hv : ∀ Y : Word b → Bool,
      (fun x => N.circuit.vals (Y, x) 6 l i) = fun x => N.val (Y, x) l i := by
    intro Y
    funext x
    exact N.circuit_vals hN (Y, x) l (by omega) i hi
  by_cases h4 : l = 4
  · subst h4
    obtain ⟨s₀, rest, -, -, ht, -, hval⟩ := N.val_and_typed hT hi'
    refine ⟨fun _ => false, fun x => rest.all (N.val (zeroTable, x) 3), fun Y => ?_⟩
    rw [hv Y]
    cases hc : N.val (Y, fun _ _ => false) 3 s₀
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

end Net

end Thm6

end

end SelectiveLookup
