module

public import Generated
public import Mathlib.Algebra.BigOperators.Fin

@[expose] public section
noncomputable section
namespace SliceCore.Block
open Classical
variable {I V F : Type} [Field F] {A : Finset I} {t : ℕ}

def rows (s : I) : Table I V F →ₗ[F] (V → Table I V F) where
  toFun f v x := f (Function.update x s v)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem rows_injective (s : I) : Function.Injective (rows (V := V) (F := F) s) := by
  intro f g e
  funext x
  have h : f (Function.update x s (x s)) = g (Function.update x s (x s)) :=
    congrFun (congrFun e (x s)) x
  simpa using h

theorem On.row {D : Finset I} {f : Table I V F} (h : On D f) (s : I) (v : V) :
    On (D.erase s) (rows s f v) := by
  intro x y e
  apply h (Function.update x s v) (Function.update y s v)
  intro i hi
  by_cases ne : i = s
  · subst i; simp
  · simpa only [Function.update_of_ne ne] using e i (Finset.mem_erase.mpr ⟨ne, hi⟩)

theorem On.fixed {D : Finset I} {f : Table I V F} (h : On D f) {s : I} (hs : s ∉ D) (v : V) :
    rows s f v = f := by
  funext x
  exact h _ _ fun i hi => Function.update_of_ne (show i ≠ s by rintro rfl; exact hs hi) _ _

namespace System
variable (G : System A V F t) (s : I)

/-- Only generators missing s have a multiplier free to vary from row to row. -/
def localPart : System (A.erase s) V F t where
  D j := (G.D j).erase s
  sub j := Finset.erase_subset_erase s (G.sub j)
  g j := if s ∈ G.D j then G.g j else 0
  depends j := by
    split
    · rename_i hs
      intro x y e
      apply G.depends j
      intro i hi
      obtain ⟨ha, hd⟩ := Finset.mem_sdiff.mp hi
      exact e i (Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨by rintro rfl; exact hd hs, ha⟩,
        fun h => hd (Finset.mem_erase.mp h).2⟩)
    · exact fun _ _ _ => rfl

/-- Glue independently chosen local multipliers, retaining their original domains. -/
theorem glue (f : V → Table I V F) (h : ∀ v, f v ∈ (G.localPart s).space) :
    ∃ H ∈ G.space, rows s H = f := by
  choose u hu eq using fun v => ((G.localPart s).mem _).mp (h v)
  let U (j : Fin t) (x : I → V) := if s ∈ G.D j then u (x s) j x else 0
  have dep (j : Fin t) : On (G.D j) (U j) := by
    intro x y e
    by_cases hs : s ∈ G.D j
    · simp only [U, ite_eq_left hs, e s hs]
      exact hu _ j x y fun i hi => e i (Finset.mem_erase.mp hi).2
    · simp [U, hs]
  refine ⟨_, (G.mem _).mpr ⟨U, dep, rfl⟩, ?_⟩
  funext v x
  rw [eq v]
  change (∑ j, G.g j * U j) (Function.update x s v) = _
  rw [Finset.sum_apply, Finset.sum_apply]
  apply Finset.sum_congr rfl
  intro j _
  by_cases hs : s ∈ G.D j
  · have ge := congrFun ((G.depends j).fixed (s := s) (by simp [hs]) v) x
    have ue := congrFun ((hu v j).fixed (s := s) (by simp [localPart]) v) x
    change G.g j (Function.update x s v) = _ at ge
    change u v j (Function.update x s v) = _ at ue
    simp only [Pi.mul_apply, U, ite_eq_left hs, Function.update_self, ge, ue, localPart]
  · simp [U, localPart, hs]

def shared (j : Fin t) (v : V) : Table I V F :=
  if s ∈ G.D j then 0 else rows s (G.g j) v

theorem shared_on (j : Fin t) (v : V) :
    On (A.erase s \ (G.D j).erase s) (G.shared s j v) := by
  unfold shared
  split
  · exact fun _ _ _ => rfl
  · intro x y e
    apply (G.depends j).row s v
    intro i hi
    obtain ⟨ne, hi⟩ := Finset.mem_erase.mp hi
    obtain ⟨ha, hd⟩ := Finset.mem_sdiff.mp hi
    exact e i (Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨ne, ha⟩,
      fun h => hd (Finset.mem_erase.mp h).2⟩)

/-- All rows have the same shared multipliers modulo the local space. -/
theorem split_rows {H : Table I V F} (h : H ∈ G.space) :
    ∃ U : Fin t → Table I V F, (∀ j, On ((G.D j).erase s) (U j)) ∧
      ∀ v, rows s H v - ∑ j, G.shared s j v * U j ∈ (G.localPart s).space := by
  obtain ⟨u, dep, rfl⟩ := (G.mem _).mp h
  let U (j : Fin t) := if s ∈ G.D j then (0 : Table I V F) else u j
  refine ⟨U, fun j => ?_, fun v => ?_⟩
  · unfold U
    split
    · exact fun _ _ _ => rfl
    · rename_i hs
      rw [Finset.erase_eq_of_notMem hs]
      exact dep j
  · refine ((G.localPart s).mem _).mpr ⟨fun j => rows s (u j) v, fun j => (dep j).row s v, ?_⟩
    rw [map_sum, Finset.sum_apply, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro j _
    have prod : rows s (G.g j * u j) v = rows s (G.g j) v * rows s (u j) v := rfl
    by_cases hs : s ∈ G.D j
    · rw [prod, (G.depends j).fixed (s := s) (by simp [hs])]
      simp [localPart, shared, hs]
    · rw [prod, (dep j).fixed hs]
      simp [localPart, shared, U, hs]

/-- Adjoin the target with a scalar multiplier to homogenize the system. -/
def pencil (T : Table I V F) (h : On A T) : System A V F (t+1) where
  D := Fin.cons ∅ G.D
  sub := Fin.cases (Finset.empty_subset _) G.sub
  g := Fin.cons T G.g
  depends := by
    intro j
    cases j using Fin.cases with
    | zero => simpa using h
    | succ i => simpa using G.depends i

theorem pencil_mem (T : Table I V F) (h : On A T) (H : Table I V F) (hh : H ∈ G.space) :
    T - H ∈ (G.pencil T h).space := by
  obtain ⟨u, dep, rfl⟩ := (G.mem _).mp hh
  refine ((G.pencil T h).mem _).mpr ⟨Fin.cons 1 (fun j => -u j), ?_, ?_⟩
  · intro j
    cases j using Fin.cases with
    | zero => simp [pencil, On]
    | succ i =>
      simp only [pencil, Fin.cons_succ]
      exact fun x y e => congrArg Neg.neg (dep i x y e)
  · simp [Fin.sum_univ_succ, pencil, Finset.sum_neg_distrib, sub_eq_add_neg]

theorem pencil_local (T : Table I V F) (h : On A T) :
    ((G.pencil T h).localPart s).space = (G.localPart s).space := by
  ext H
  rw [mem, mem]
  constructor
  · rintro ⟨u, dep, rfl⟩
    refine ⟨fun j => u j.succ, fun j => by simpa [pencil, localPart] using dep j.succ, ?_⟩
    simp [Fin.sum_univ_succ, pencil, localPart]
  · rintro ⟨u, dep, rfl⟩
    refine ⟨Fin.cons 0 u, ?_, ?_⟩
    · intro j
      cases j using Fin.cases with
      | zero => simp [On]
      | succ i => simpa [pencil, localPart] using dep i
    · simp [Fin.sum_univ_succ, pencil, localPart]

#print axioms glue
#print axioms split_rows
#print axioms pencil_local
end System
end SliceCore.Block
