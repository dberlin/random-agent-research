module

public import BranchData

@[expose] public section
noncomputable section
namespace Multi.UnorderedGap.Branch
open Exec CoverScan CoverScan.MatrixInput Classical

abbrev View {X : Type} (ρ : X → Env) (f : X → Prefix) (k : ℕ) :=
  Under ρ MatrixInput.input (fun x => (f x).data) k

variable {X : Type} {ρ : X → Env} {f : X → Prefix} {k : ℕ}
  {i j : ∀ x, Fin (f x).size}

lemma size (h : View ρ f k) : N ρ (fun x => (f x).size) := h.lift dimensions.1
lemma cap (h : View ρ f k) : N ρ (fun x => (f x).cap) := h.lift dimensions.2.1
lemma atoms (h : View ρ f k) : N ρ (fun x => (f x).atoms) := h.lift dimensions.2.2.2.1
lemma lay (h : View ρ f k) : N ρ (fun x => (f x).lay) := h.lift dimensions.2.2.2.2

lemma liftView (h : View ρ f k) (u : X → ℕ) : View (ext ρ u) (fun y => f y.1) (k+1) := below h u

lemma parent (h : View ρ f k) (hi : N ρ (fun x => (i x).val))
    (hj : N ρ (fun x => (j x).val)) : P ρ (fun x => (f x).parent (i x) (j x)) :=
  read_incidence (X:=X) (f:=fun x => (f x).data) (t:=i) (v:=j) h hi hj

lemma level (h : View ρ f k) (hi : N ρ (fun x => (i x).val)) :
    N ρ (fun x => (f x).level (i x)) := by
  let L := fun x => (f x).lay
  have test := read_edge (X:=Σ x, Fin (L x)) (f:=fun y => (f y.1).data)
    (t:=fun y => i y.1) (r:=fun y => y.2) (below h L) (hi.up L) (N.idx ρ L)
  refine ((lay h).count (fun x r => r.val < (f x).level (i x)) test).congr fun x => ?_
  trans (Finset.univ.filter fun r : Fin (f x).lay => r.val < (f x).level (i x)).card
  · apply congrArg Finset.card
    ext r
    simp
  rw [Fin.card_filter_val_lt]
  have := (f x).bounded (i x)
  omega

lemma children (h : View ρ f k) (hi : N ρ (fun x => (i x).val)) :
    N ρ (fun x => (f x).children (i x)) := by
  let L := fun x => (f x).size
  exact (size h).count (fun x j => (f x).parent j (i x))
    (parent (X:=Σ x, Fin (L x)) (f:=fun y => f y.1)
      (i:=fun y => y.2) (j:=fun y => i y.1) (liftView h L) (N.idx ρ L) (hi.up L))

end Multi.UnorderedGap.Branch
