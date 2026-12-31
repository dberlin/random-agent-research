module

public import AtomRetain

@[expose] public section
noncomputable section
namespace Multi.UnorderedGap.Atoms
open Exec Schedule TM CoverScan Classical Finset

/-- Unordered set format: one retained-slot bitmap and a dense matrix.
    Inactive and superseded columns are ignored, not charged as gates. -/
def flags (s : ℕ) := List.ofFn (fun j : Fin (slots s) => decide (first s ((numbering s).symm j)))

def tables (s : ℕ) := block (fun (j : Fin (slots s)) (a : Fin (cube s)) =>
  value s ((numbering s).symm j) ((coordinates s).symm a))

lemma cardinal (s : ℕ) :
    (univ.filter (fun j : Fin (slots s) => first s ((numbering s).symm j))).card = (dictionary s).card := by
  rw [← (dictionary_size s).1]
  refine card_bij (fun j _ => (numbering s).symm j) ?_ (fun _ _ _ _ e => (numbering s).symm.injective e) ?_
  · exact fun j hj => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hj).2⟩
  · intro v hv
    exact ⟨numbering s v,mem_filter.mpr ⟨mem_univ _,by rw [Equiv.symm_apply_apply]; exact (mem_filter.mp hv).2⟩,
      Equiv.symm_apply_apply _ _⟩

lemma dictionary_code {X : Type} {Γ : X → Env} {s : X → ℕ} (h : Size Γ s) :
    N Γ (fun x => (dictionary (s x)).card) := by
  let u := fun x => slots (s x)
  have test := first_code_at (X:=Σ x, Fin (u x)) (j:=fun y => y.2) (h.up u) (N.idx Γ u)
  refine (h.total.count (fun x j => first (s x) ((numbering (s x)).symm j)) test).congr fun x => ?_
  exact cardinal (s x)

lemma size : Size source (fun x => x.val) := ⟨size_code,fun x => x.property⟩

def Uniform (F : ℕ → List Bool) := ∃ w : Writer, Prints (emitted w) ∧ Charged w ∧
  ∀ x : Large, emitted w (unary x.val) = F x.val

lemma write_flags : Uniform flags := by
  let u := fun x : Large => slots x.val
  exact Schedule.emit (n:=u) (f:=fun x j => first x.val ((numbering x.val).symm j)) size.total
    (first_code_at (X:=Σ x, Fin (u x)) (j:=fun y => y.2) (size.up u) (N.idx source u))

lemma write_tables : Uniform tables := by
  let u := fun x : Large => slots x.val * cube x.val
  have h := size.up u
  have i := N.idx source u
  have j := location (X:=Σ x, Fin (u x)) (s:=fun y => y.1.val)
    (j:=fun y => (finProdFinEquiv.symm y.2).1) h (i.div h.volume)
  have a := point (X:=Σ x, Fin (u x)) (s:=fun y => y.1.val)
    (j:=fun y => (finProdFinEquiv.symm y.2).2) h (i.mod h.volume)
  exact Schedule.emit (n:=u) (f:=fun x p => value x.val ((numbering x.val).symm (finProdFinEquiv.symm p).1)
    ((coordinates x.val).symm (finProdFinEquiv.symm p).2)) (size.total.mul size.volume) (value_code h j a)

/-- Rows are layers zero through h. Each row is a unary count padded to
    s+1 bits. The tail division uses the *actual* number of kept columns. -/
def schedule (s : ℕ) := block (fun (i : Fin (height s+1)) (j : Fin (s+1)) =>
  j.val < layer s (dictionary s).card i.val)

lemma write_schedule : Uniform schedule := by
  let u := fun x : Large => (height x.val+1) * (x.val+1)
  have length : N source u := ((height_code size_code).add (N.const 1)).mul (size_code.add (N.const 1))
  have i := N.idx source u
  have n := (size_code.up u).add (N.const 1)
  have le := (i.mod n).lt (layer_code (size_code.up u) (dictionary_code (size.up u))
    (i.div n) (size.up u).large)
  exact Schedule.emit (n:=u) (f:=fun x p => (finProdFinEquiv.symm p).2.val <
    layer x.val (dictionary x.val).card (finProdFinEquiv.symm p).1.val) length le

lemma write_cap : Uniform (fun s => unary (cap s)) := by
  have len := cap_code size_code
  obtain ⟨w,p,c,out⟩ := Schedule.emit (f:=fun _ _ => True) len
    (((N.const 1).eq (N.const 1)).congr fun _ => by simp)
  exact ⟨w,p,c,fun x => by rw [out]; simp [unary,List.ofFn_const]⟩

theorem generate : Uniform flags ∧ Uniform tables ∧ Uniform schedule ∧ Uniform (fun s => unary (cap s)) :=
  ⟨write_flags,write_tables,write_schedule,write_cap⟩

end Multi.UnorderedGap.Atoms
