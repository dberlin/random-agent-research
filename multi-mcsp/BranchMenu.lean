module

public import BranchAncestors

@[expose] public section
noncomputable section
namespace Multi.UnorderedGap.Branch
open Exec CoverScan Classical
variable {X : Type} {ρ : X → Env} {f : X → Prefix} {k : ℕ}
  {i j : ∀ x, Fin (f x).size}

lemma meets (h : View ρ f k) (hi : N ρ (fun x => (i x).val)) (hj : N ρ (fun x => (j x).val)) :
    P ρ (fun x => (f x).meets (i x) (j x)) := by
  let u := fun x => (f x).atoms
  have g := liftView h u
  refine (atoms h).ex (fun x a => (f x).contains (i x) a ∧ (f x).contains (j x) a) ?_
  exact (contains (X:=Σ x, Fin (u x)) (f:=fun y => f y.1)
    (i:=fun y => i y.1) (a:=fun y => y.2) g (hi.up u) (N.idx ρ u)).and
    (contains (X:=Σ x, Fin (u x)) (f:=fun y => f y.1)
      (i:=fun y => j y.1) (a:=fun y => y.2) g (hj.up u) (N.idx ρ u))

lemma allowed (h : View ρ f k) (hi : N ρ (fun x => (i x).val)) (hj : N ρ (fun x => (j x).val)) :
    P ρ (fun x => (f x).allowed (i x) (j x)) := by
  let u := fun x => (f x).size
  have g := liftView h u
  have no := (size h).all (fun x w => ¬ ((f x).meets w (i x) ∧ (f x).meets w (j x)))
    (((meets (X:=Σ x, Fin (u x)) (f:=fun y => f y.1)
      (i:=fun y => y.2) (j:=fun y => i y.1) g (N.idx ρ u) (hi.up u)).and
      (meets (X:=Σ x, Fin (u x)) (f:=fun y => f y.1)
        (i:=fun y => y.2) (j:=fun y => j y.1) g (N.idx ρ u) (hj.up u))).not)
  exact ((level (i:=i) h hi).eq ((lay h).sub (N.const 1))).and
    (((level (i:=j) h hj).le ((lay h).sub (N.const 2))).and
      (((children (i:=i) h hi).lt (cap h)).and (((children (i:=j) h hj).lt (cap h)).and no)))

def cells (z : Prefix) := z.size*z.size

def predicate (z : Prefix) (i : Fin (cells z)) :=
  z.allowed (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2

lemma serial : N Prefix.env cells ∧ P (ext Prefix.env cells) (fun y => predicate y.1 y.2) := by
  have hv : View Prefix.env id 0 := by intro z j; rw [Nat.zero_add]; rfl
  have n : N Prefix.env Prefix.size := size hv
  have g : View (ext Prefix.env cells) (fun y => y.1) 1 := liftView hv cells
  have t := N.idx Prefix.env cells
  exact ⟨n.mul n,allowed (X:=Σ z, Fin (cells z)) (f:=fun y => y.1)
    (i:=fun y => (finProdFinEquiv.symm y.2).1) (j:=fun y => (finProdFinEquiv.symm y.2).2)
    g (t.div (n.up cells)) (t.mod (n.up cells))⟩

/-- Uniform on all accepted prefixes and all candidate layers. All
    comparisons, including failures, run inside the same bit clock. -/
theorem scanner : ∃ w : Writer, TM.Prints (TM.emitted w) ∧ Charged w ∧
    ∀ z : Prefix, TM.emitted w z.tape = z.menu := by
  obtain ⟨⟨n,hn⟩,⟨bit,hb⟩⟩ := serial
  let w : Writer := ⟨n,bit⟩
  refine ⟨w,TM.writer_simulation w,charged w,fun z => ?_⟩
  rw [TM.emitted,Writer.correct]
  change (List.range (n.eval (Prefix.env z))).map _ = List.ofFn fun i => decide (predicate z i)
  rw [hn]
  apply List.ext_getElem
  · simp
  intro j hj _
  rw [List.getElem_map,List.getElem_range,List.getElem_ofFn]
  have lt : j < cells z := by simpa using hj
  have eq : bit.eval (push (fun _ => j) (TM.wordEnv z.tape)) =
      if predicate z ⟨j,lt⟩ then 1 else 0 := hb ⟨z,⟨j,lt⟩⟩
  rw [eq]
  apply decide_eq_decide.mpr
  split <;> simp_all

end Multi.UnorderedGap.Branch
