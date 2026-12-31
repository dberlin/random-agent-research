module

public import AtomSchedule
public import CoverWriter

@[expose] public section
noncomputable section
namespace Multi.UnorderedGap.Atoms.Schedule
open Exec CoverScan Classical TM

abbrev Large := {s : ℕ // 32 ≤ window s}
def source (s : Large) := wordEnv (unary s.val)

lemma size_code : N source (fun s => s.val) :=
  (N.read 0 (Γ:=source) (N.const 0)).congr fun s => unary_length s.val

lemma emit {n : Large → ℕ} {f : ∀ s, Fin (n s) → Prop} (length : N source n)
    (test : P (ext source n) (fun y => f y.1 y.2)) :
    ∃ w : Writer, Prints (emitted w) ∧ Charged w ∧ ∀ s : Large,
      emitted w (unary s.val) = List.ofFn (fun i => decide (f s i)) := by
  obtain ⟨e,he⟩ := length
  obtain ⟨a,ha⟩ := test
  let w : Writer := ⟨e,a⟩
  refine ⟨w,writer_simulation w,charged w,fun s => ?_⟩
  rw [emitted,Writer.correct]
  change (List.range (e.eval (source s))).map _ = _
  rw [he]
  apply List.ext_getElem
  · simp
  intro i hi _
  rw [List.getElem_map,List.getElem_range,List.getElem_ofFn]
  have h : i < n s := by simpa using hi
  have e : a.eval (push (fun _ => i) (wordEnv (unary s.val))) = if f s ⟨i,h⟩ then 1 else 0 :=
    ha ⟨s,⟨i,h⟩⟩
  rw [e]
  apply decide_eq_decide.mpr
  split <;> simp_all

/-- Use p(s) and p(p(s)) as in the manuscript. The unused integers after
    atom n₀−1 are simply absent as columns of the printed matrix. -/
def tests (s : ℕ) (r : Fin (rows s (arity s))) (i : Fin (atoms s)) :=
  accepts s (arity s) (i.castLE (fits s)) r

lemma restrict_rows {s : ℕ} (S : Finset (Fin (atoms s))) (h : S.card ≤ arity s)
    (f : Fin (atoms s) → Bool) : ∃ r, ∀ i ∈ S, tests s r i ↔ f i = true := by
  let g := fun i : Fin (atoms s) => i.castLE (fits s)
  have inj : Function.Injective g := fun _ _ e =>
    Fin.ext (congrArg (fun i : Fin s => i.val) e)
  let F := Function.extend g f (fun _ => false)
  obtain ⟨r,eq⟩ := universal (S.image g) (Finset.card_image_le.trans h) F
  exact ⟨r,fun i hi => (eq _ (Finset.mem_image_of_mem g hi)).trans
    (by rw [show F (g i) = f i from inj.extend_apply _ _ _])⟩

lemma row_count : N source (fun s => rows s.val (arity s.val)) :=
  rows_code size_code (arity_code size_code (fun s => s.property))
    (masks_code size_code size_code (fun s => s.property) (fun _ => le_rfl))

theorem tests_writer : ∃ w : Writer, Prints (emitted w) ∧ Charged w ∧ ∀ s : Large,
    emitted w (unary s.val) = block (tests s.val) := by
  let l := fun s : Large => rows s.val (arity s.val) * atoms s.val
  let z := fun y : Σ s, Fin (l s) => y.1.val
  let Γ := ext source l
  have size : N Γ z := size_code.up l
  have big : ∀ y, 32 ≤ window (z y) := fun y => y.1.property
  have m := arity_code size big
  have c := masks_code size size big (fun _ => le_rfl)
  have i := N.idx source l
  have a := atoms_code size
  let u := fun y : Σ s, Fin (l s) =>
    (finProdFinEquiv.symm y.2 : Fin (rows (z y) (arity (z y))) × Fin (atoms (z y)))
  have test := accepts_code (x:=fun y => (u y).2.castLE (fits (z y))) (r:=fun y => (u y).1)
    size m c (i.mod a) (i.div a)
  exact emit (n:=l) (f:=fun s j => tests s.val (finProdFinEquiv.symm j).1 (finProdFinEquiv.symm j).2)
    (row_count.mul (atoms_code size_code)) test

end Multi.UnorderedGap.Atoms.Schedule
