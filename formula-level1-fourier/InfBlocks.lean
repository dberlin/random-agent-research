module

public import InfTal
public import InfSwitch

/-! Applying the scalar estimates to a partition. Only the variables retained
by the restriction need to have disjoint supports across the blocks. -/

@[expose] public section
namespace LevelOne.Inf.Frag
noncomputable section
open Finset Real
variable {n : ℕ} {u v : Frag n} {s C : ℝ} {L K : List (Frag n)} {V : Finset (Fin n)}

def live (V : Finset (Fin n)) (u : Frag n) := V.filter fun i => 0 < occ i u

theorem dependent (u : Frag n) (x y : Cube n) (b : Bool)
    (h : ∀ i, 0 < occ i u → x i = y i) : u.run x b = u.run y b := by
  induction u with
  | port => rfl
  | lit i p => rw [run, run, h i (by simp [occ])]
  | gate g u v hu hv =>
    simp only [occ] at h
    rw [run, run, hu (fun i hi => h i (by omega)), hv (fun i hi => h i (by omega))]

theorem on_live (u : Frag n) (V : Finset (Fin n)) (a : Cube n) (b : Bool) :
    On (live V u) (restrictedRun u V a b) := by
  intro x y e
  apply dependent
  intro i hi; by_cases h : i ∈ V
  · simp [mix, h, e i (mem_filter.mpr ⟨h, hi⟩)]
  · simp [mix, h]

theorem positive_port (u : Frag n) (x : Cube n) : u.run x false = true → u.run x true = true := by
  induction u with
  | port => simp [run]
  | lit => exact id
  | gate g u v hu hv => cases g <;> simp [run, op] <;> grind

theorem restricted_plug (u v : Frag n) (V : Finset (Fin n)) (a : Cube n) (b : Bool) :
    restrictedRun (u.plug v) V a b = select (restrictedRun v V a b)
      (restrictedRun u V a false) (restrictedRun u V a true) := by
  funext x
  simp only [restrictedRun, fix, run_plug, select]
  by_cases e : v.run (mix V x a) b = true
  · simp [e]
  · simp [Bool.eq_false_iff.mpr e]

theorem Partition.live_iff (h : Partition s u L) (i : Fin n) :
    i ∈ live V u ↔ i ∈ V ∧ 0 < mass (used i) L := by
  have e := count_range i L
  rw [h.occ_eq] at e
  rw [live, mem_filter]
  exact and_congr_right fun _ => by
    rw [Nat.pos_iff_ne_zero, Nat.pos_iff_ne_zero]
    exact not_congr e.2.symm

def Separate (V : Finset (Fin n)) (L : List (Frag n)) := ∀ i ∈ V, mass (used i) L ≤ 1

theorem Partition.block_bound (h : Partition s u L) (hs : 1 ≤ s) (hc : 0 < C)
    (H : VarianceBound C) (d : Separate V L) (a : Cube n) (b : Bool) :
    Budget (C * sqrt s) (4 * L.length) (restrictedRun u V a b) := by
  have hd : 0 ≤ C * sqrt s := by positivity
  induction h with
  | wire =>
    intro z hz
    change z^2 * total (fun _ : Cube n => b) ≤ _
    have hv := varB_nonneg (bias_mem (restrictedRun (port : Frag n) V a b))
    rw [total_const, mul_zero]; positivity
  | @cut u v L K g h₁ h₂ ih₁ ih₂ =>
    have e (i) (hi : i ∈ V) := d i hi
    simp only [mass_append] at e
    have dis : Disjoint (live V u) (live V v) := by
      refine disjoint_left.mpr fun i h₁' h₂' => ?_
      obtain ⟨hi, hp⟩ := h₁.live_iff i |>.mp h₁'
      have hq := (h₂.live_iff i |>.mp h₂').2
      have := e i hi; omega
    rw [List.length_append, Nat.cast_add, mul_add]
    exact gate_step (on_live u V a b) (on_live v V a b) dis
      (ih₁ fun i hi => by have := e i hi; omega)
      (ih₂ fun i hi => by have := e i hi; omega) hd (by positivity) (by positivity) g
  | @block u v L _ hu _ _ h ih =>
    have e (i) (hi : i ∈ V) := d i hi
    simp only [mass_cons] at e
    have dis : Disjoint (live V v) (live V u) := by
      refine disjoint_left.mpr fun i h₁ h₂ => ?_
      obtain ⟨hi, hp⟩ := h.live_iff i |>.mp h₁
      have hq := (mem_filter.mp h₂).2
      have := e i hi
      rw [used, ite_eq_right hq.ne'] at this; omega
    rw [List.length_cons, Nat.cast_add, Nat.cast_one, mul_add, mul_one, restricted_plug]
    have sp : Splice (restrictedRun v V a b) (restrictedRun u V a false)
        (restrictedRun u V a true) (live V v) (live V u) :=
      ⟨on_live v V a b, on_live u V a false, on_live u V a true, dis,
        fun x => positive_port u (mix V x a)⟩
    exact port_step sp (ih fun i hi => by have := e i hi; omega)
      (small_bound hc H hu (simple_run ..)) (small_bound hc H hu (simple_run ..)) hd (by positivity)

/-- Lemma 2.2. Empty wires are allowed internally; the optimized statement
is for partitions with at least one leaf-bearing component. -/
theorem Partition.holder (h : Partition s u L) (hs : 1 ≤ s) (hc : 0 < C)
    (H : VarianceBound C) (d : Separate V L) (a : Cube n) (b : Bool) (hl : 0 < L.length) :
    total (restrictedRun u V a b) ≤ 2*C * varB (bias (restrictedRun u V a b)) ^ (2/3 : ℝ) *
      (4 * (L.length : ℝ)) ^ (1/3 : ℝ) * sqrt s := by
  refine (optimize (D := C * sqrt s) (m := 4 * L.length) (by positivity)
    (varB_nonneg (bias_mem _)) (by positivity) (h.block_bound hs hc H d a b)).trans_eq ?_
  ring

theorem Partition.local_bound (h : Partition s u L) (hs : 1 ≤ s) (hc : 0 < C)
    (H : VarianceBound C) (d : Separate V L) (b : Bool) {z : ℝ} (hz : 0 < z) :
    z^2 * (∑ i ∈ V, influence (fun x => u.run x b) i) ≤
      C * sqrt s * (z^3 + 4 * L.length) := by
  rw [restricted, mul_expect]
  refine expect_le univ_nonempty fun a _ => (h.block_bound hs hc H d a b z hz).trans ?_
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact add_le_add_left (mul_le_of_le_one_right (by positivity) (varB_le _)) _

end
end LevelOne.Inf.Frag
