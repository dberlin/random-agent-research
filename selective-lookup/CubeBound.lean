module

public import Wires
public import CubeTilt

/-!
# The conditional correlation on a cube

This file combines the count of circuit descriptions with hubs (`cube_count`)
with the tilt bound (`tilt_bound_rowCorr`).

Fix a circuit, a partial assignment `π` of address bits, an assignment `X`
agreeing with it and a set `R` of rows. The free bits are the unexposed bits of
the rows in `R`, and the cube consists of the assignments agreeing with `X`
outside the free bits.

* Every layer-1 gate has at most two restrictions to any set of assignments as
  the table varies (`bottom_two`).
* A used layer-1 gate that is not live is constant on the cube for each table
  (`nonlive_const`).
* A layer-1 gate that feeds no wire need not be constant on the cube. Such
  gates are replaced by a constant gate (`prune`); this changes no value of a
  higher layer (`prune_vals`), hence neither the output nor the fibers.
* `cube_count_live`: the count of `cube_count` for the live gates of the cube.
* `outOpts_le`: the output options in terms of the output cost.
* `cube_corr_le`: the bound on the conditional correlation on the cube.
-/

@[expose] public section

namespace SelectiveLookup

open Finset
open scoped Classical BigOperators

noncomputable section

variable {b B d : ℕ}

namespace CubeBound

/-! ## Lists -/

theorem all_congr' {α : Type*} (l : List α) (p q : α → Bool) (h : ∀ a ∈ l, p a = q a) :
    l.all p = l.all q := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    rw [List.all_cons, List.all_cons, h a (by simp), ih fun c hc => h c (by simp [hc])]

theorem any_congr' {α : Type*} (l : List α) (p q : α → Bool) (h : ∀ a ∈ l, p a = q a) :
    l.any p = l.any q := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    rw [List.any_cons, List.any_cons, h a (by simp), ih fun c hc => h c (by simp [hc])]

/-! ## The cube -/

theorem cubeProj_mem (F : Finset (Fin B × Fin b)) (X : Addr b B)
    (x : {i // i ∈ freeRows F} → Word b) : cubeProj F X x ∈ cubeOf F X := by
  rw [mem_cubeOf]
  intro i j hij
  simp [cubeProj, hij]

/-- On the cube every exposed bit has its exposed value. -/
theorem cube_exposed {π : PA b B} {X X' : Addr b B} (hX : π.Agrees X) (R : Finset (Fin B))
    (hX' : X' ∈ cubeOf (freeBits π R) X) {i : Fin B} {j : Fin b} {v : Bool}
    (h : π i j = some v) : X' i j = v := by
  rw [mem_cubeOf] at hX'
  rw [hX' i j (by simp [freeBits, h]), hX i j v h]

theorem card_cubeOf (F : Finset (Fin B × Fin b)) (X : Addr b B) :
    (cubeOf F X).card = 2 ^ F.card := by
  have h : (cubeOf F X).card = (univ : Finset ({p // p ∈ F} → Bool)).card := by
    refine card_nbij' (fun X' p => X' p.1.1 p.1.2)
      (fun f i j => if h : (i, j) ∈ F then f ⟨(i, j), h⟩ else X i j) (fun _ _ => mem_univ _)
      ?_ ?_ ?_
    · intro f _
      refine mem_coe.2 (mem_cubeOf.2 fun i j hij => ?_)
      simp [hij]
    · intro X' hX''
      have hX' := mem_cubeOf.1 (mem_coe.1 hX'')
      funext i j
      by_cases hij : (i, j) ∈ F
      · simp [hij]
      · simp [hij, hX' i j hij]
    · intro f _
      funext p
      simp [p.2]
  rw [h, card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_coe]

/-! ## Layer-1 gates -/

theorem val_and (G : BottomGate b B) (h : G.isAnd = true) (x : LookupInput b B) :
    G.val x = G.lits.all fun l => l.1.val x != l.2 := by
  simp [BottomGate.val, h]

theorem val_or (G : BottomGate b B) (h : G.isAnd = false) (x : LookupInput b B) :
    G.val x = G.lits.any fun l => l.1.val x != l.2 := by
  simp [BottomGate.val, h]

/-- The table part of a literal, with a default for address literals. -/
def tLit (Y : Word b → Bool) (dflt : Bool) (l : Var b B × Bool) : Bool :=
  match l.1 with
  | .table u => Y u != l.2
  | .addr _ _ => dflt

/-- The address part of a literal, with a default for table literals. -/
def aLit (x : Addr b B) (dflt : Bool) (l : Var b B × Bool) : Bool :=
  match l.1 with
  | .table _ => dflt
  | .addr i j => x i j != l.2

theorem lit_and (Y : Word b → Bool) (x : Addr b B) (l : Var b B × Bool) :
    (l.1.val (Y, x) != l.2) = (tLit Y true l && aLit x true l) := by
  obtain ⟨v, n⟩ := l
  cases v <;> simp [tLit, aLit, Var.val]

theorem lit_or (Y : Word b → Bool) (x : Addr b B) (l : Var b B × Bool) :
    (l.1.val (Y, x) != l.2) = (tLit Y false l || aLit x false l) := by
  obtain ⟨v, n⟩ := l
  cases v <;> simp [tLit, aLit, Var.val]

/-- **Two restrictions.** As the table varies, a layer-1 gate is either a fixed
function of the addresses or a fixed constant. -/
theorem bottom_two (G : BottomGate b B) : ∃ φ : Addr b B → Bool, ∃ c : Bool,
    ∀ Y, (∀ x, G.val (Y, x) = φ x) ∨ (∀ x, G.val (Y, x) = c) := by
  rcases Bool.eq_false_or_eq_true G.isAnd with hA | hA
  · refine ⟨fun x => G.lits.all (aLit x true), false, fun Y => ?_⟩
    by_cases hT : G.lits.all (tLit Y true) = true
    · left
      intro x
      rw [val_and G hA]
      refine all_congr' _ _ _ fun l hl => ?_
      rw [lit_and, List.all_eq_true.1 hT l hl, Bool.true_and]
    · right
      intro x
      rw [val_and G hA]
      obtain ⟨l, hl, hf⟩ := List.all_eq_false.1 (Bool.eq_false_of_not_eq_true hT)
      refine List.all_eq_false.2 ⟨l, hl, ?_⟩
      rw [lit_and, Bool.eq_false_of_not_eq_true hf, Bool.false_and]
      exact Bool.false_ne_true
  · refine ⟨fun x => G.lits.any (aLit x false), true, fun Y => ?_⟩
    by_cases hT : G.lits.any (tLit Y false) = true
    · right
      intro x
      rw [val_or G hA]
      obtain ⟨l, hl, ht⟩ := List.any_eq_true.1 hT
      refine List.any_eq_true.2 ⟨l, hl, ?_⟩
      rw [lit_or, ht, Bool.true_or]
    · left
      intro x
      rw [val_or G hA]
      refine any_congr' _ _ _ fun l hl => ?_
      have hf : tLit Y false l = false := by
        have h := List.any_eq_false.1 (Bool.eq_false_of_not_eq_true hT) l hl
        exact Bool.eq_false_of_not_eq_true h
      rw [lit_or, hf, Bool.false_or]

/-- A decided gate: an AND with a false literal is `false`, an OR with a true
literal is `true`. -/
theorem val_of_kills {G : BottomGate b B} {i : Fin B} {j : Fin b} {v : Bool}
    (hk : gateKills G i j v) (Y : Word b → Bool) {x : Addr b B} (hx : x i j = v) :
    G.val (Y, x) = !G.isAnd := by
  obtain ⟨neg, hm, h⟩ := hk
  rcases Bool.eq_false_or_eq_true G.isAnd with hA | hA
  · have h' : v = neg := by simpa [hA] using h
    rw [val_and G hA, hA]
    refine List.all_eq_false.2 ⟨_, hm, ?_⟩
    simp [Var.val, hx, h']
  · have h' : v ≠ neg := by simpa [hA] using h
    rw [val_or G hA, hA]
    refine List.any_eq_true.2 ⟨_, hm, ?_⟩
    simpa [Var.val, hx] using h'

theorem val_congr_lits (G : BottomGate b B) (x x' : LookupInput b B)
    (h : ∀ l ∈ G.lits, l.1.val x = l.1.val x') : G.val x = G.val x' := by
  unfold BottomGate.val
  rw [all_congr' G.lits (fun l => l.1.val x != l.2) (fun l => l.1.val x' != l.2)
      (fun l hl => by rw [h l hl]),
    any_congr' G.lits (fun l => l.1.val x != l.2) (fun l => l.1.val x' != l.2)
      (fun l hl => by rw [h l hl])]

/-- A used layer-1 gate that is not live is constant on the cube for each
table: it is decided by an exposed bit, or it reads no free bit. -/
theorem nonlive_const (C : Circuit b B d) (π : PA b B) (X : Addr b B) (hX : π.Agrees X)
    (R : Finset (Fin B)) {s : ℕ} (hs : s < C.width 0) (hu : ∃ e : PinIx C, e.src = some s)
    (hnl : s ∉ liveGates C π R) (Y : Word b → Bool) {x x' : Addr b B}
    (hx : x ∈ cubeOf (freeBits π R) X) (hx' : x' ∈ cubeOf (freeBits π R) X) :
    (C.bottom s).val (Y, x) = (C.bottom s).val (Y, x') := by
  by_cases hk : ∃ i j v, π i j = some v ∧ gateKills (C.bottom s) i j v
  · obtain ⟨i, j, v, hπ, hk⟩ := hk
    rw [val_of_kills hk Y (cube_exposed hX R hx hπ), val_of_kills hk Y (cube_exposed hX R hx' hπ)]
  · have hfree : ∀ ij ∈ freeBits π R, ∀ v, ¬ gateKills (C.bottom s) ij.1 ij.2 v := by
      intro ij hij v hv
      refine hnl ?_
      unfold liveGates
      rw [mem_filter, mem_range]
      exact ⟨hs, hu, fun i j v hπ hkill => hk ⟨i, j, v, hπ, hkill⟩, ij, hij, v, hv⟩
    refine val_congr_lits _ _ _ fun l hl => ?_
    obtain ⟨vr, neg⟩ := l
    cases vr with
    | table u => rfl
    | addr i j =>
      have hij : (i, j) ∉ freeBits π R := fun hij =>
        hfree (i, j) hij (if (C.bottom s).isAnd then neg else !neg)
          ⟨neg, hl, by cases (C.bottom s).isAnd <;> simp⟩
      rw [mem_cubeOf] at hx hx'
      change x i j = x' i j
      rw [hx i j hij, hx' i j hij]

/-! ## Removing the unused layer-1 gates -/

/-- Replace every layer-1 gate that feeds no wire by the constant gate. -/
def prune (C : Circuit b B d) : Circuit b B d where
  width := C.width
  bottom := fun s => if ∃ e : PinIx C, e.src = some s then C.bottom s else ⟨true, []⟩
  upper := C.upper

theorem prune_bottom_used (C : Circuit b B d) {s : ℕ} (hu : ∃ e : PinIx C, e.src = some s) :
    (prune C).bottom s = C.bottom s :=
  ite_eq_left_of_eq_true _ _ (eq_true hu)

theorem prune_bottom_unused (C : Circuit b B d) {s : ℕ} (hu : ¬ ∃ e : PinIx C, e.src = some s) :
    (prune C).bottom s = ⟨true, []⟩ :=
  ite_eq_right_of_eq_false _ _ (eq_false hu)

/-- Pruning changes no value of a gate of a higher layer, and no value of a
used layer-1 gate. -/
theorem prune_vals (C : Circuit b B d) (hC : C.WF) (x : LookupInput b B) :
    ∀ j, j ≤ d → ∀ l, l < j → ∀ i, i < C.width l → (l = 0 → ∃ e : PinIx C, e.src = some i) →
      (prune C).vals x j l i = C.vals x j l i := by
  intro j
  induction j with
  | zero =>
    intro _ l hl
    omega
  | succ j ih =>
    intro hjd l hl i hi hu
    rcases Nat.lt_succ_iff_lt_or_eq.1 hl with h | h
    · rw [CubeCount.vals_succ_of_lt _ x h, CubeCount.vals_succ_of_lt _ x h]
      exact ih (by omega) l h i hi hu
    · subst h
      by_cases h0 : l = 0
      · subst h0
        have e1 : ∀ C' : Circuit b B d, C'.vals x (0 + 1) 0 i = (C'.bottom i).val x :=
          fun C' => by simp [Circuit.vals]
        rw [e1, e1, prune_bottom_used C (hu rfl)]
      · rw [CubeCount.vals_succ_self _ x h0, CubeCount.vals_succ_self _ x h0]
        change (C.upper l i).val _ = _
        refine CubeCount.upper_val_congr _ _ _ fun l' i' neg hm => ?_
        have hw := hC.wires l (by omega) (by omega) i hi l' i' neg hm
        refine ih (by omega) l' hw.1 i' hw.2 fun h0' => ?_
        subst h0'
        obtain ⟨n, hn⟩ := List.get_of_mem hm
        refine ⟨⟨⟨l, by omega⟩, ⟨i, hi⟩, n⟩, ?_⟩
        have h1 : (1 : ℕ) ≤ l := by omega
        change (if 1 ≤ l then pinSrc0 ((C.upper l i).pins.get n) else none) = some i'
        rw [hn]
        simp [h1, pinSrc0]

theorem prune_vals_ge (C : Circuit b B d) (hC : C.WF) (x : LookupInput b B) {l : ℕ}
    (hl1 : 1 ≤ l) (hld : l < d) {i : ℕ} (hi : i < C.width l) :
    (prune C).vals x d l i = C.vals x d l i :=
  prune_vals C hC x d le_rfl l hld i hi fun h => by omega

theorem prune_eval (C : Circuit b B d) (hC : C.WF) (x : LookupInput b B) :
    (prune C).eval x = C.eval x := by
  have hd := hC.two_le
  exact prune_vals_ge C hC x (by omega) (by omega) (by rw [hC.output]; exact Nat.one_pos)

theorem prune_fiber (C : Circuit b B d) (hC : C.WF) (Hub : ℕ → Finset ℕ)
    (𝔵 : Finset (Addr b B)) (Y : Word b → Bool) (x : Addr b B) :
    fiber (prune C) Hub 𝔵 Y x = fiber C Hub 𝔵 Y x := by
  ext z
  rw [CubeCount.fiber_eq, CubeCount.fiber_eq, CubeCount.mem_fib, CubeCount.mem_fib]
  refine and_congr_right fun _ => ?_
  constructor
  · intro h l hl i hi hw
    have hl' := Finset.mem_Ico.1 hl
    rw [← prune_vals_ge C hC _ hl'.1 (by omega) hw, ← prune_vals_ge C hC _ hl'.1 (by omega) hw]
    exact h l hl i hi hw
  · intro h l hl i hi hw
    have hl' := Finset.mem_Ico.1 hl
    rw [prune_vals_ge C hC _ hl'.1 (by omega) hw, prune_vals_ge C hC _ hl'.1 (by omega) hw]
    exact h l hl i hi hw

theorem prune_knownSrc (C : Circuit b B d) (Live : Finset ℕ) (Hub : ℕ → Finset ℕ) (j : ℕ) :
    knownSrc (prune C) Live Hub j = knownSrc C Live Hub j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    funext l i
    rw [knownSrc, knownSrc, ih]
    rfl

theorem prune_knownTotal (C : Circuit b B d) (Live : Finset ℕ) (Hub : ℕ → Finset ℕ) :
    knownTotal (prune C) Live Hub = knownTotal C Live Hub := by
  unfold knownTotal knownPins
  simp only [prune_knownSrc]
  rfl

theorem prune_hubTotal (C : Circuit b B d) (Hub : ℕ → Finset ℕ) :
    hubTotal (prune C) Hub = hubTotal C Hub := rfl

theorem prune_outOpts (C : Circuit b B d) (𝔵 : Finset (Addr b B)) :
    outOpts (prune C) 𝔵 = outOpts C 𝔵 := by
  rw [CubeCount.outOpts_eq, CubeCount.outOpts_eq]
  rfl

/-- **The count for the live gates of the cube.** -/
theorem cube_count_live (C : Circuit b B d) (hC : C.WF) (q : ℕ) (hq : C.GroupOrderLe q)
    (π : PA b B) (X : Addr b B) (hX : π.Agrees X) (R : Finset (Fin B)) (Hub : ℕ → Finset ℕ) :
    ∃ P : Finset (Finset (Addr b B) × (Addr b B → Bool)),
      P.card ≤ 2 ^ (liveGates C π R).card * (max 4 q) ^ knownTotal C (liveGates C π R) Hub *
        2 ^ hubTotal C Hub * outOpts C (cubeOf (freeBits π R) X) ∧
      ∀ (Y : Word b → Bool), ∀ x ∈ cubeOf (freeBits π R) X,
        (fiber C Hub (cubeOf (freeBits π R) X) Y x,
          fun x' => decide (x' ∈ fiber C Hub (cubeOf (freeBits π R) X) Y x) && C.eval (Y, x')) ∈
          P := by
  have hC' : (prune C).WF := ⟨hC.two_le, hC.output, hC.wires⟩
  have hq' : (prune C).GroupOrderLe q := hq
  obtain ⟨P, hcard, hmem⟩ := cube_count (prune C) hC' q hq' (cubeOf (freeBits π R) X)
    (liveGates C π R) Hub (fun i hi => mem_range.1 (mem_filter.1 hi).1)
    (fun i hi hnl Y x hx x' hx' => by
      by_cases hu : ∃ e : PinIx C, e.src = some i
      · rw [prune_bottom_used C hu]
        exact nonlive_const C π X hX R hi hu hnl Y hx hx'
      · rw [prune_bottom_unused C hu]
        rfl)
    (fun i _ => by
      obtain ⟨φ, c, h⟩ := bottom_two ((prune C).bottom i)
      exact ⟨φ, c, fun Y => (h Y).imp (fun h x _ => h x) (fun h x _ => h x)⟩)
  refine ⟨P, ?_, fun Y x hx => ?_⟩
  · rw [prune_knownTotal, prune_hubTotal, prune_outOpts] at hcard
    exact hcard
  · have h := hmem Y x hx
    simp only [prune_fiber C hC, prune_eval C hC] at h
    exact h

/-! ## The output options -/

theorem outOpts_le (C : Circuit b B d) (hC : C.WF) (q : ℕ) (hq : C.GroupOrderLe q)
    (F : Finset (Fin B × Fin b)) (X : Addr b B) :
    (outOpts C (cubeOf F X) : ℝ) ≤ Real.exp C.outputCost * (q + 2 ^ F.card + 1) := by
  have hd := hC.two_le
  have hqo : (C.upper (d - 1) 0).rule.OrderLe q :=
    hq (d - 1) (by omega) (by omega) 0 (by rw [hC.output]; exact Nat.one_pos)
  have h1 : (0 : ℝ) ≤ C.outputFanIn := Nat.cast_nonneg _
  have h2 : (0 : ℝ) ≤ q := Nat.cast_nonneg _
  have h3 : (0 : ℝ) < 2 ^ F.card := by positivity
  unfold outOpts Circuit.outputCost
  revert hqo
  generalize (C.upper (d - 1) 0).rule = Ru
  intro hqo
  cases Ru with
  | threshold w θ =>
    change (((cubeOf F X).card + 1 : ℕ) : ℝ) ≤ Real.exp 0 * (q + 2 ^ F.card + 1)
    rw [card_cubeOf, Real.exp_zero, one_mul]
    push_cast
    linarith
  | symmetric f =>
    change ((C.outputFanIn + 1 : ℕ) : ℝ) ≤
      Real.exp (Real.log (1 + C.outputFanIn)) * (q + 2 ^ F.card + 1)
    rw [Real.exp_log (by positivity)]
    push_cast
    nlinarith [mul_nonneg h1 (add_nonneg h2 h3.le)]
  | group G inst fin c a S =>
    change ((Fintype.card G : ℕ) : ℝ) ≤ Real.exp 0 * (q + 2 ^ F.card + 1)
    rw [Real.exp_zero, one_mul]
    have h4 : ((Fintype.card G : ℕ) : ℝ) ≤ q := by exact_mod_cast hqo
    linarith

/-! ## Fibers -/

theorem self_mem_fiber (C : Circuit b B d) (Hub : ℕ → Finset ℕ) (𝔵 : Finset (Addr b B))
    (Y : Word b → Bool) {x : Addr b B} (hx : x ∈ 𝔵) : x ∈ fiber C Hub 𝔵 Y x :=
  CubeCount.self_mem_fib C Hub 𝔵 (d - 1) Y hx

/-- The fiber is determined by the values of the hubs. -/
theorem fiber_eq_of_hub (C : Circuit b B d) (Hub : ℕ → Finset ℕ) (𝔵 : Finset (Addr b B))
    (Y : Word b → Bool) {x x' : Addr b B}
    (h : ∀ l ∈ Finset.Ico 1 (d - 1), ∀ i ∈ Hub l, i < C.width l →
      C.vals (Y, x) d l i = C.vals (Y, x') d l i) :
    fiber C Hub 𝔵 Y x = fiber C Hub 𝔵 Y x' := by
  ext w
  rw [CubeCount.fiber_eq, CubeCount.fiber_eq, CubeCount.mem_fib, CubeCount.mem_fib]
  refine and_congr_right fun _ => ?_
  constructor
  · intro g l hl i hi hw
    rw [g l hl i hi hw, h l hl i hi hw]
  · intro g l hl i hi hw
    rw [g l hl i hi hw, h l hl i hi hw]

/-- The fibers for a fixed table are the classes of an equivalence relation. -/
theorem fiber_class (C : Circuit b B d) (Hub : ℕ → Finset ℕ) (𝔵 : Finset (Addr b B))
    (Y : Word b → Bool) {x z : Addr b B} (hz : z ∈ fiber C Hub 𝔵 Y x) :
    fiber C Hub 𝔵 Y z = fiber C Hub 𝔵 Y x := by
  rw [CubeCount.fiber_eq, CubeCount.mem_fib] at hz
  exact fiber_eq_of_hub C Hub 𝔵 Y hz.2

/-- The positions of the hubs. -/
def hubIx (C : Circuit b B d) (Hub : ℕ → Finset ℕ) : Finset (Σ _ : ℕ, ℕ) :=
  (Finset.Ico 1 (d - 1)).sigma fun j => (Hub j).filter (· < C.width j)

theorem card_hubIx (C : Circuit b B d) (Hub : ℕ → Finset ℕ) :
    (hubIx C Hub).card = hubTotal C Hub := by
  unfold hubIx hubTotal
  rw [card_sigma]

/-- For a fixed table, anything determined by the fiber takes at most
`2 ^ hubTotal` values. -/
theorem card_image_fiber_le (C : Circuit b B d) (Hub : ℕ → Finset ℕ) (𝔵 : Finset (Addr b B))
    (Y : Word b → Bool) {α β : Type*} [Fintype α] [DecidableEq β] (pt : α → Addr b B)
    (F : α → β)
    (hF : ∀ a a', fiber C Hub 𝔵 Y (pt a) = fiber C Hub 𝔵 Y (pt a') → F a = F a') :
    (univ.image F).card ≤ 2 ^ hubTotal C Hub := by
  have hS : Nat.card ({p // p ∈ hubIx C Hub} → Bool) = 2 ^ hubTotal C Hub := by
    rw [Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_bool, Fintype.card_coe,
      card_hubIx]
  have h1 : (univ.image F).card = (Set.range F).ncard := by
    rw [← Set.ncard_coe_finset, coe_image, coe_univ, Set.image_univ]
  rw [h1, ← hS]
  refine ncard_range_le_of_factor F
    (fun a (p : {p // p ∈ hubIx C Hub}) => C.vals (Y, pt a) d p.1.1 p.1.2)
    fun a a' h => hF a a' (fiber_eq_of_hub C Hub 𝔵 Y fun l hl i hi hw => ?_)
  have hp : (⟨l, i⟩ : Σ _ : ℕ, ℕ) ∈ hubIx C Hub :=
    mem_sigma.2 ⟨hl, mem_filter.2 ⟨hi, hw⟩⟩
  exact congrFun h ⟨⟨l, i⟩, hp⟩

/-! ## The tilt bound for a family of descriptions -/

/-- The tilt bound on a cube, given a finite family containing every pair
(fiber, output masked to the fiber). -/
theorem corr_le_of_family (C : Circuit b B d) (F : Finset (Fin B × Fin b)) (X : Addr b B)
    (Hub : ℕ → Finset ℕ) (hne : (freeRows F).Nonempty)
    (P : Finset (Finset (Addr b B) × (Addr b B → Bool)))
    (hPmem : ∀ (Y : Word b → Bool), ∀ x ∈ cubeOf F X,
      (fiber C Hub (cubeOf F X) Y x,
        fun x' => decide (x' ∈ fiber C Hub (cubeOf F X) Y x) && C.eval (Y, x')) ∈ P)
    {lam m δ D : ℝ} (hlam : 0 < lam) (hm0 : 0 < m) (hm1 : m ≤ 1) (hδ : 0 ≤ δ) (hD0 : 0 ≤ D)
    (hpool : ∀ a : Word b, ∑ i ∈ freeRows F, rowLaw F X i a ≤
      (1 + δ) * (freeRows F).card / 2 ^ b)
    (hD : D ≤ 2 ^ b * (Real.log 2 - Real.exp (-2 * lam) - lam * (1 + δ - m)))
    (hθ : 4 ≤ lam * m * 2 ^ b / (freeRows F).card)
    (hP : (P.card : ℝ) ≤ Real.exp D) :
    cubeCorr C F X ≤
      2 ^ hubTotal C Hub * m ^ (freeRows F).card *
        Real.exp (2 * ((freeRows F).card : ℝ) ^ 2 * Real.log 2 / (lam * m * 2 ^ b) *
          (1 + 2 / (lam * m))) := by
  have : Nonempty {i // i ∈ freeRows F} := hne.to_subtype
  have hproj := cubeProj_mem F X
  obtain ⟨owner, howner⟩ : ∃ owner : (Word b → Bool) → ({i // i ∈ freeRows F} → Word b) →
      {p // p ∈ P}, ∀ g x, (owner g x).1 = (fiber C Hub (cubeOf F X) g (cubeProj F X x),
        fun x' => decide (x' ∈ fiber C Hub (cubeOf F X) g (cubeProj F X x)) && C.eval (g, x')) :=
    ⟨fun g x => ⟨_, hPmem g _ (hproj x)⟩, fun g x => rfl⟩
  have hself (g : Word b → Bool) (x : {i // i ∈ freeRows F} → Word b) :
      cubeProj F X x ∈ fiber C Hub (cubeOf F X) g (cubeProj F X x) :=
    self_mem_fiber C Hub _ g (hproj x)
  have hfst (g : Word b → Bool) (x : {i // i ∈ freeRows F} → Word b) :
      (owner g x).1.1 = fiber C Hub (cubeOf F X) g (cubeProj F X x) := by rw [howner]
  have hdet (g : Word b → Bool) (x x' : {i // i ∈ freeRows F} → Word b)
      (h : fiber C Hub (cubeOf F X) g (cubeProj F X x) =
        fiber C Hub (cubeOf F X) g (cubeProj F X x')) : owner g x = owner g x' :=
    Subtype.ext (by rw [howner, howner, h])
  have hev : ∀ g x, C.eval (g, cubeProj F X x) = (owner g x).1.2 (cubeProj F X x) := by
    intro g x
    rw [howner]
    simp only [hself g x, decide_true, Bool.true_and]
  have hmem : ∀ g x, owner g x ∈ univ.image (owner g) := fun g x =>
    mem_image_of_mem _ (mem_univ x)
  have hpart : ∀ g (j : {p // p ∈ P}), j ∈ univ.image (owner g) →
      ∀ x, x ∈ {x | cubeProj F X x ∈ j.1.1} ↔ owner g x = j := by
    intro g j hj x
    obtain ⟨x0, -, rfl⟩ := mem_image.1 hj
    change cubeProj F X x ∈ (owner g x0).1.1 ↔ _
    rw [hfst g x0]
    constructor
    · intro h
      exact hdet g x x0 (fiber_class C Hub _ g h)
    · intro h
      rw [← hfst g x0, ← h, hfst g x]
      exact hself g x
  have hK : ∀ g, (univ.image (owner g)).card ≤ 2 ^ hubTotal C Hub := fun g =>
    card_image_fiber_le C Hub (cubeOf F X) g (fun x => cubeProj F X x) (owner g) (hdet g)
  have hcI : Fintype.card {i // i ∈ freeRows F} = (freeRows F).card := Fintype.card_coe _
  have hcA : (Fintype.card (Word b) : ℝ) = 2 ^ b := by
    rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    norm_num
  have hpool' : ∀ a : Word b, ∑ i : {i // i ∈ freeRows F}, rowLaw F X i.1 a ≤
      (1 + δ) * Fintype.card {i // i ∈ freeRows F} / Fintype.card (Word b) := by
    intro a
    rw [hcI, hcA]
    exact (sum_coe_sort (freeRows F) (fun i => rowLaw F X i a)).trans_le (hpool a)
  have hD' : D ≤ Fintype.card (Word b) *
      (Real.log 2 - Real.exp (-2 * lam) - lam * (1 + δ - m)) := by
    rw [hcA]
    exact hD
  have hθ' : 4 ≤ lam * m * Fintype.card (Word b) / Fintype.card {i // i ∈ freeRows F} := by
    rw [hcI, hcA]
    exact hθ
  have hP' : (Fintype.card {p // p ∈ P} : ℝ) ≤ Real.exp D := by
    rw [Fintype.card_coe]
    exact hP
  have key := tilt_bound_rowCorr (fun i : {i // i ∈ freeRows F} => rowLaw F X i.1)
    (fun i a => rowLaw_nonneg F X i.1 a)
    (fun j : {p // p ∈ P} => {x : {i // i ∈ freeRows F} → Word b | cubeProj F X x ∈ j.1.1})
    (fun (j : {p // p ∈ P}) (x : {i // i ∈ freeRows F} → Word b) => j.1.2 (cubeProj F X x))
    (fun g => univ.image (owner g)) owner hmem hpart hK hlam hm0 hm1 hδ hD0 hpool' hD' hθ' hP'
  rw [hcI, hcA] at key
  push_cast at key
  rw [cubeCorr_eq_rowCorr]
  simp only [hev]
  exact key

end CubeBound

/-- **The conditional correlation on a cube.** Let `π` be a partial assignment
of address bits, `X` an assignment agreeing with it, `R` a set of rows and `F`
the unexposed bits of the rows in `R`. If the pooled row law on the cube is
within a factor `1 + δ` of uniform and the number of circuit descriptions with
hubs is at most `exp D`, the conditional correlation on the cube is at most
`2 ^ (number of hubs) * m ^ k * exp (small)`, where `k` is the number of free
rows. -/
theorem cube_corr_le {b B d : ℕ} (C : Circuit b B d) (hC : C.WF) (q : ℕ) (hq : C.GroupOrderLe q)
    (π : PA b B) (X : Addr b B) (hX : π.Agrees X) (R : Finset (Fin B)) (Hub : ℕ → Finset ℕ)
    (hne : (freeRows (freeBits π R)).Nonempty)
    {lam m δ D : ℝ} (hlam : 0 < lam) (hm0 : 0 < m) (hm1 : m ≤ 1) (hδ : 0 ≤ δ) (hD0 : 0 ≤ D)
    (hpool : ∀ a : Word b, ∑ i ∈ freeRows (freeBits π R), rowLaw (freeBits π R) X i a ≤
      (1 + δ) * (freeRows (freeBits π R)).card / 2 ^ b)
    (hD : D ≤ 2 ^ b * (Real.log 2 - Real.exp (-2 * lam) - lam * (1 + δ - m)))
    (hθ : 4 ≤ lam * m * 2 ^ b / (freeRows (freeBits π R)).card)
    (hP : (2 : ℝ) ^ (liveGates C π R).card * (max 4 q : ℕ) ^ knownTotal C (liveGates C π R) Hub *
        2 ^ hubTotal C Hub * (Real.exp C.outputCost * (q + 2 ^ (freeBits π R).card + 1)) ≤
          Real.exp D) :
    cubeCorr C (freeBits π R) X ≤
      2 ^ hubTotal C Hub * m ^ (freeRows (freeBits π R)).card *
        Real.exp (2 * ((freeRows (freeBits π R)).card : ℝ) ^ 2 * Real.log 2 / (lam * m * 2 ^ b) *
          (1 + 2 / (lam * m))) := by
  obtain ⟨P, hPcard, hPmem⟩ := CubeBound.cube_count_live C hC q hq π X hX R Hub
  refine CubeBound.corr_le_of_family C (freeBits π R) X Hub hne P hPmem hlam hm0 hm1 hδ hD0
    hpool hD hθ (le_trans ?_ hP)
  have h1 : (P.card : ℝ) ≤ ((2 ^ (liveGates C π R).card *
      (max 4 q) ^ knownTotal C (liveGates C π R) Hub * 2 ^ hubTotal C Hub *
        outOpts C (cubeOf (freeBits π R) X) : ℕ) : ℝ) := by exact_mod_cast hPcard
  refine h1.trans ?_
  simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  exact mul_le_mul_of_nonneg_left (CubeBound.outOpts_le C hC q hq _ X) (by positivity)

end

end SelectiveLookup

end

#print axioms SelectiveLookup.cube_corr_le
