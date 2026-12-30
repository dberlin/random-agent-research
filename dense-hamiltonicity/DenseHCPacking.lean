module

public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fin.Basic

@[expose] public section

namespace DenseHC

/-- Each record occupies an induced matching of bit positions. -/
structure Packing (I B U : Type) where
  left : I → B → U
  right : I → B → U
  recover : ∀ {i j h k}, left i h = left j k → right i h = right j k → (i,h) = (j,k)
  induced : ∀ {i j h k l}, left i h = left j l → right i k = right j l → h = k

abbrev Pair (a : ℕ) := {p : Fin a × Fin a // p.1 < p.2}

def endpoint {a : ℕ} (p : Pair a) (d : Bool) := if d then p.val.2 else p.val.1

theorem opposite {a : ℕ} (p : Pair a) (d : Bool) : endpoint p d ≠ endpoint p (!d) := by
  cases d
  · exact ne_of_lt p.property
  · exact ne_of_gt p.property

theorem recoverPair {a : ℕ} {p r : Pair a} {d e : Bool}
    (hl : endpoint p d = endpoint r e) (hr : endpoint p (!d) = endpoint r (!e)) :
    p = r ∧ d = e := by
  have hp := p.property
  have ht := r.property
  cases d <;> cases e <;> simp [endpoint] at hl hr ⊢
  · exact Subtype.ext (Prod.ext hl hr)
  · rw [hl, hr] at hp
    exact lt_asymm hp ht
  · rw [hr, hl] at hp
    exact lt_asymm hp ht
  · exact Subtype.ext (Prod.ext hr hl)

variable {I B M K : Type} {a : ℕ}

abbrev Address (M K : Type) (a : ℕ) := M × M × (K → Pair a)

/-- The injections specify any truncation of the colors and orientations. -/
def productPacking (addr : I ↪ Address M K a) (bits : B ↪ (K → Bool)) :
    Packing I B (M × (K → Fin a)) where
  left i h := ((addr i).1, fun c => endpoint ((addr i).2.2 c) (bits h c))
  right i h := ((addr i).2.1, fun c => endpoint ((addr i).2.2 c) (!(bits h c)))
  recover := by
    intro i j h k hl hr
    have hcoord := fun c => recoverPair
      (congrFun (congrArg Prod.snd hl) c) (congrFun (congrArg Prod.snd hr) c)
    have ml := congrArg Prod.fst hl
    have mr := congrArg Prod.fst hr
    exact Prod.ext (addr.injective (Prod.ext ml
      (Prod.ext mr (funext fun c => (hcoord c).1))))
      (bits.injective (funext fun c => (hcoord c).2))
  induced := by
    intro i j h k l hl hr
    apply bits.injective
    funext c
    have hneq := opposite ((addr j).2.2 c) (bits l c)
    have eqL : endpoint ((addr i).2.2 c) (bits h c) = endpoint ((addr j).2.2 c) (bits l c) :=
      congrFun (congrArg Prod.snd hl) c
    have eqR : endpoint ((addr i).2.2 c) (!(bits k c)) = endpoint ((addr j).2.2 c) (!(bits l c)) :=
      congrFun (congrArg Prod.snd hr) c
    rw [← eqL, ← eqR] at hneq
    cases eh : bits h c <;> cases ek : bits k c <;> simp [eh, ek] at hneq ⊢

namespace Packing

variable {U : Type} (p : Packing I B U)

theorem left_inj (i : I) : Function.Injective (p.left i) := by
  intro h k e
  exact p.induced e rfl

theorem right_inj (i : I) : Function.Injective (p.right i) := by
  intro h k e
  exact p.induced rfl e.symm

def support (u v : U) : Prop := ∃ i h, p.left i h = u ∧ p.right i h = v

theorem cross (i : I) (h k : B) : p.support (p.left i h) (p.right i k) ↔ h = k := by
  constructor
  · rintro ⟨j, l, hl, hr⟩
    exact p.induced hl.symm hr.symm
  · rintro rfl
    exact ⟨i, h, rfl, rfl⟩

end Packing
end DenseHC
