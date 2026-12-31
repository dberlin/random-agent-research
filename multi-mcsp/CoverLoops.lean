module

public import CoverReads

@[expose] public section
noncomputable section
namespace Multi.CoverScan.MatrixInput
open Exec Classical
variable {X : Type} {f : X → MatrixInput} {ρ : X → Env} {k : ℕ}
  {i : ∀ x, Fin (f x).g} {t : ∀ x, Fin (f x).e} {v : ∀ x, Fin (f x).n}

private lemma compare_edge (h : Under ρ input f k) (hi : N ρ (fun x => (i x).val))
    (ht : N ρ (fun x => (t x).val)) (R : Prop → Prop → Prop)
    (combine : ∀ {Y : Type} {Γ : Y → Env} {a b : Y → Prop},
      P Γ a → P Γ b → P Γ (fun y => R (a y) (b y))) :
    P ρ (fun x => ∀ r, R ((f x).gateAt (i x) r) ((f x).edgeAt (t x) r)) := by
  let L := fun x => (f x).h
  refine (h.lift dimensions.2.2.2.2).all (fun x r => R ((f x).gateAt (i x) r)
    ((f x).edgeAt (t x) r)) ?_
  exact combine (read_gate (below h L) (i:=fun y => i y.1) (r:=fun y => y.2) (hi.up L) (N.idx ρ L))
    (read_edge (below h L) (t:=fun y => t y.1) (r:=fun y => y.2) (ht.up L) (N.idx ρ L))

lemma scan_link (h : Under ρ input f k) (hi : N ρ (fun x => (i x).val))
    (ht : N ρ (fun x => (t x).val)) : P ρ (fun x => (f x).link (i x) (t x)) := by
  have test := compare_edge (i:=i) (t:=t) h hi ht
  exact (test (fun a b => b → a) (fun a b => b.imp a)).or
    ((test (fun a b => a → b) (fun a b => a.imp b)).or
      (test (fun a b => a ↔ ¬b) (fun a b => a.iff b.not)))

lemma scan_extra (h : Under ρ input f k) (hi : N ρ (fun x => (i x).val)) :
    P ρ (fun x => (f x).extra (i x)) := by
  let E := fun x => (f x).e
  let A := fun x => (f x).a
  refine P.and ((h.lift dimensions.2.2.1).all (fun x j => ¬∀ r,
    (f x).gateAt (i x) r ↔ (f x).edgeAt j r) ?_) ((h.lift dimensions.2.1).all (fun x j => ¬∀ r,
    (f x).gateAt (i x) r ↔ (f x).auxAt j r) ?_)
  · exact (compare_edge (X:=Σ x, Fin (E x)) (f:=fun y => f y.1)
      (i:=fun y => i y.1) (t:=fun y => y.2) (below h E) (hi.up E) (N.idx ρ E)
      Iff (fun a b => a.iff b)).not
  · let L := fun y : Σ x, Fin (A x) => (f y.1).h
    refine P.not (((h.lift dimensions.2.2.2.2).up A).all (fun y r =>
      (f y.1).gateAt (i y.1) r ↔ (f y.1).auxAt y.2 r) ?_)
    have h' := below (below h A) L
    have row := N.idx (ext ρ A) L
    exact (read_gate h' (i:=fun y => i y.1.1) (r:=fun y => y.2) ((hi.up A).up L) row).iff
      (read_aux h' (t:=fun y => y.1.2) (r:=fun y => y.2) ((N.idx ρ A).up L) row)

lemma scan_vertex (h : Under ρ input f k) (hi : N ρ (fun x => (i x).val))
    (hv : N ρ (fun x => (v x).val)) : P ρ (fun x => (f x).eligible (i x) (v x)) := by
  let E := fun x => (f x).e
  refine (h.lift dimensions.2.2.1).all (fun x j => (f x).link (i x) j → (f x).incidence j (v x)) ?_
  exact (scan_link (i:=fun y => i y.1) (t:=fun y => y.2) (below h E) (hi.up E) (N.idx ρ E)).imp
    (read_incidence (below h E) (t:=fun y => y.2) (v:=fun y => v y.1) (N.idx ρ E) (hv.up E))

lemma scan_selection (h : Under ρ input f k) (hv : N ρ (fun x => (v x).val)) :
    P ρ (fun x => (f x).selected (v x)) := by
  let G := fun x => (f x).g
  let N' := fun y : Σ x, Fin (G x) => (f y.1).n
  refine (h.lift dimensions.2.2.2.1).ex (fun x j => (f x).extra j ∧ (f x).eligible j (v x) ∧
    ∀ w, w < v x → ¬(f x).eligible j w) ?_
  have h' := below h G
  have g := N.idx ρ G
  refine (scan_extra (i:=fun y => y.2) h' g).and
    ((scan_vertex (i:=fun y => y.2) (v:=fun y => v y.1) h' g (hv.up G)).and ?_)
  refine ((h.lift dimensions.1).up G).all (fun y w => w < v y.1 → ¬(f y.1).eligible y.2 w) ?_
  have w := N.idx (ext ρ G) N'
  exact (w.lt ((hv.up G).up N')).imp
    (scan_vertex (i:=fun y => y.1.2) (v:=fun y => y.2) (below h' N') (g.up N') w).not

end Multi.CoverScan.MatrixInput
