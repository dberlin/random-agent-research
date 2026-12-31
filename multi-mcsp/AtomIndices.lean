module

public import AtomMasks

@[expose] public section
noncomputable section
namespace Multi.UnorderedGap.Atoms
open Exec Finset Lookup Classical
variable {X : Type} {Γ : X → Env} {w lo hi b x : X → ℕ}

lemma weight_code (hw : N Γ w) (hx : N Γ x) :
    N Γ (fun y => (binaryCode (w y) (x y)).card) := by
  refine (hw.count (fun y i => (x y).testBit i.val = true) ?_).congr ?_
  · exact ((digit_code (hx.up w) (N.idx Γ w)).eq (N.const 1)).congr fun y => Bool.toNat_eq_one
  · intro y
    apply congrArg Finset.card
    ext i
    simp [binaryCode]

lemma mask_code (hw : N Γ w) (hl : N Γ lo) (hh : N Γ hi) {a : ∀ y, Fin (2^w y)}
    (ha : N Γ (fun y => (a y).val)) : P Γ (fun y => a y ∈ masks (w y) (lo y) (hi y)) := by
  have c := weight_code hw ha
  exact ((hl.le c).and (c.le hh)).congr fun y => by simp [masks]

lemma lengths (hw : N Γ w) (hl : N Γ lo) (hh : N Γ hi) (hb : N Γ (fun y => 2^w y)) :
    N Γ (fun y => (masks (w y) (lo y) (hi y)).card) := by
  let u := fun y => 2^w y
  have scan := mask_code (a:=fun y => y.2) (hw.up u) (hl.up u) (hh.up u) (N.idx Γ u)
  refine (hb.count (fun y i => i ∈ masks (w y) (lo y) (hi y)) scan).congr ?_
  intro y
  simp

lemma rank_code (hw : N Γ w) (hl : N Γ lo) (hh : N Γ hi) (hb : N Γ (fun y => 2^w y))
    {a : ∀ y, Fin (2^w y)} (ha : N Γ (fun y => (a y).val)) :
    N Γ (fun y => rank (masks (w y) (lo y) (hi y)) (a y)) := by
  let u := fun y => 2^w y
  have scan := mask_code (a:=fun y => y.2) (hw.up u) (hl.up u) (hh.up u) (N.idx Γ u)
  refine (hb.count (fun y i => i ∈ masks (w y) (lo y) (hi y) ∧ i.val < (a y).val)
    (scan.and ((N.idx Γ u).lt (ha.up u)))).congr ?_
  intro y
  apply congrArg Finset.card
  ext i
  simp

lemma unique_code (hb : N Γ b) {z : ∀ y, Fin (b y)} (p : ∀ y, Fin (b y) → Prop)
    (hp : P (ext Γ b) (fun y => p y.1 y.2)) (hit : ∀ y, p y (z y))
    (only : ∀ y j, p y j → j = z y) : N Γ (fun y => (z y).val) := by
  refine first_code hb (fun y j => ∃ h : j < b y, p y ⟨j,h⟩) ?_ (fun y => (z y).isLt.le)
    (fun y => ⟨(z y).isLt,hit y⟩) ?_
  · exact hp.congr fun y => ⟨fun h => ⟨y.2.isLt,h⟩,fun ⟨_,h⟩ => h⟩
  · rintro y j ⟨h,a⟩
    exact (congrArg Fin.val (only y ⟨j,h⟩ a)).ge

lemma select_code (hw : N Γ w) (hl : N Γ lo) (hh : N Γ hi) (hb : N Γ (fun y => 2^w y))
    {i : ∀ y, Fin (masks (w y) (lo y) (hi y)).card} (hc : N Γ (fun y => (i y).val)) :
    N Γ (fun y => (select (masks (w y) (lo y) (hi y)) (i y)).val) := by
  let u := fun y => 2^w y
  let S := fun y => masks (w y) (lo y) (hi y)
  have test := mask_code (a:=fun y => y.2) (hw.up u) (hl.up u) (hh.up u) (N.idx Γ u)
  have index := rank_code (a:=fun y => y.2) (hw.up u) (hl.up u) (hh.up u) (hb.up u) (N.idx Γ u)
  refine unique_code hb (fun y j => j ∈ S y ∧ rank (S y) j = (i y).val)
    (test.and (index.eq (hc.up u))) (fun y => selected _ _) ?_
  rintro y j ⟨mem,eq⟩
  have keyed : number (S y) ⟨j,mem⟩ = i y := Fin.ext eq
  exact congrArg Subtype.val ((number (S y)).eq_symm_apply.mpr keyed)

end Multi.UnorderedGap.Atoms
