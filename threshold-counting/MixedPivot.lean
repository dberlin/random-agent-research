module

public import SketchCoordinates
public import MixedCertifiedScore

@[expose] public section
namespace ThresholdCounting.Mixed.Pivot
open Sketch Sketch.Coordinates ProductPanel MixedInput ParityScope
variable {n d : ℕ} {K : Type} {J : K → Type}
    (P : MixedInput (Fin n) K J d) (B : List (Row n)) (red : Reduced B)

/-- A row of the shorter table is extended by the pinned zero values.
There is no table indexed by all possible query answers. -/
def expand (s : Finset (Fin n)) (a : ↥(restrictScope B s) → Bool) (i : s) : Bool :=
  insertBits B (fun j => if h : j ∈ restrictScope B s then a ⟨j,h⟩ else false) i.val

def table (t : RationalTable (fun _ : Fin n => Bool) d) :
    RationalTable (fun _ : Fin B.length => Bool) d :=
  ⟨restrictScope B t.scope,(scope_bound B red _).trans t.size,fun r => t.entry (expand B t.scope r)⟩

theorem table_value (t : RationalTable (fun _ : Fin n => Bool) d) (a : Bits (Fin B.length)) :
    (table B red t).value a = t.value (insertBits B a) := by
  change t.entry (expand B t.scope (fun j => a j.val)) = t.entry (fun i => insertBits B a i.val)
  apply congrArg t.entry
  funext i
  unfold expand insertBits
  cases h : selector B i.val with
  | none => rfl
  | some j =>
    have hj := (mem_scope B t.scope j).mpr ((selected B h).symm ▸ i.property)
    simp only [Option.elim_some,dite_eq_left hj]

/-- Keep each parity occurrence and each literal summand, even when
several masks collapse to one, or an entire mask becomes constant. -/
def project : MixedInput (Fin B.length) K J d where
  tab i j := table B red (P.tab i j)
  par i := (P.par i).map fun t => (restrictScope B t.1,t.2)
  thr := P.thr
  strict := P.strict

theorem clears (D : K → ℕ) (hd : P.ClearsAt D) : (project P B red).ClearsAt D := by
  refine ⟨hd.pos,fun i j r => hd.table i j (expand B _ r),hd.threshold,?_⟩
  intro i t ht
  obtain ⟨s,hs,rfl⟩ := List.mem_map.mp ht
  exact hd.parity i s hs

theorem par_value (a : Bits (Fin B.length)) (i : K) :
    parSum ((project P B red).par i) a = parSum (P.par i) (insertBits B a) := by
  rw [parSum,parSum,project,List.map_map]
  apply congrArg List.sum
  refine List.map_congr_left fun t _ => ?_
  simp only [Function.comp_apply,ParityScope.chi,mask_value B red]

variable [∀ i, Fintype (J i)]

theorem total_value (a : Bits (Fin B.length)) (i : K) :
    (project P B red).total a i = P.total (insertBits B a) i := by
  rw [total,total,par_value]
  simp only [project,table_value]

theorem answer (a : Bits (Fin B.length)) :
    (project P B red).answer a = P.answer (insertBits B a) := by
  funext i
  simp only [MixedInput.answer,total_value]
  rfl

/-- The equality is on the integer scores, including the strict-test unit,
not just their signs or a congruence modulo a phase period. -/
theorem totalAt_value (ko : Order K) (D : K → ℕ) (hd : P.ClearsAt D)
    (a : Bits (Fin B.length)) (i : K) :
    (project P B red).totalAt ko D a i = P.totalAt ko D (insertBits B a) i := by
  apply Int.cast_injective (α := ℚ)
  rw [totalAt_cast _ ko D (clears P B red D hd),totalAt_cast _ ko D hd,total_value]
  rfl

theorem range (ko : Order K) (D U : K → ℕ) (hd : P.ClearsAt D) (hu : P.RangeAt ko D U) :
    (project P B red).RangeAt ko D U := by
  intro a i
  rw [totalAt_value P B red ko D hd]
  exact hu _ _

end ThresholdCounting.Mixed.Pivot
