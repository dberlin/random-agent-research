module

public import JointInitial
public import NormalProbe

@[expose] public section
noncomputable section
namespace SliceCore.Block.Joint
open Classical Finset Module

variable {m t H : ℕ} {V K J : Type} [Fintype V] [Field K] [Fintype J] [LinearOrder J]
  {I : Finset (Fin m)} {idx : Fin m → V → ℕ} {f : Table (Fin m) V K}
  {G : System (univ : Finset (Fin m)) V K t} {e : (Fin m → V) ≃ J}
  {z : Fin m → V}

def reading (e : (Fin m → V) ≃ J) (j : J) : Dual K (Table (Fin m) V K) :=
  LinearMap.proj (e.symm j)

def pivots (G : System (univ : Finset (Fin m)) V K t) (e : (Fin m → V) ≃ J) :
    Set (Fin m → V) := {x | e x ∈ probePivots (reading e) G.space}

def Down (idx : Fin m → V → ℕ) (P : Set (Fin m → V)) : Prop :=
  ∀ x ∈ P, ∀ y, (∀ a, idx a (y a) ≤ idx a (x a)) → y ∈ P

/-- The one omitted column is the outside projection of the designated point.
It may not lie in the upper box at all. -/
def omitted (idx : Fin m → V → ℕ) (I : Finset (Fin m)) (H : ℕ) (z : Fin m → V) :
    Set (High idx I H) := {w | w.val = fun a : {a // a ∉ I} => z a.val}

omit [Fintype V] in
theorem omitted_single : (omitted idx I H z).Subsingleton :=
  fun _ h _ k => Subtype.ext (Eq.trans h (Eq.symm k))

omit [Fintype V] in
private theorem cube_inj (p : Initial idx I H) :
    Function.Injective (fun r : (Fin (p.h+1) → Fin H) × Row I V => combine I r.2 (p.place r.1)) := by
  rintro ⟨y,x⟩ ⟨y',x'⟩ h
  have eq := (Equiv.piEquivPiSubtypeProd (fun a => a ∈ I) (fun _ => V)).symm.injective
    (show (Equiv.piEquivPiSubtypeProd (fun a => a ∈ I) (fun _ => V)).symm (x,p.place y) =
      (Equiv.piEquivPiSubtypeProd (fun a => a ∈ I) (fun _ => V)).symm (x',p.place y') from h)
  exact Prod.ext (p.injective (congrArg Prod.snd eq)) (congrArg Prod.fst eq)

omit [Fintype V] in
/-- Interpolate simultaneously at every low position reached by a surviving
upper column, using only a single member of the original generator space. -/
theorem cube_interpolate (p : Initial idx I (H+1)) (down : Down idx (pivots G e))
    (supp : ∀ x, f x ≠ 0 → x = z ∨ x ∈ pivots G e)
    (v : (Fin (p.h+1) → Fin (H+1)) → Row I V → K) :
    ∃ g ∈ G.space, ∀ y x, (∃ w ∉ omitted idx I H z, upperMatrix idx f I H x w ≠ 0) →
      g (combine I x (p.place y)) = v y x := by
  let emb := fun r : (Fin (p.h+1) → Fin (H+1)) × Row I V => combine I r.2 (p.place r.1)
  let a := Function.extend emb (Function.uncurry v) (fun _ => 0)
  obtain ⟨g,hg⟩ := pivotRestriction_surjective (reading e) G.space (fun j => a (e.symm j.val))
  refine ⟨g.val,g.property,?_⟩
  rintro y x ⟨w,hw,ne⟩
  have old : combine I x w.val ∈ pivots G e := by
    refine (supp _ ne).resolve_left fun eq => hw ?_
    change w.val = fun i : {a // a ∉ I} => z i.val
    rw [← eq]
    funext i
    simp [stitch, i.property]
  have mem := down _ old _ (initial_decreases p y x w)
  have hit := congrFun hg ⟨e (emb (y,x)),mem⟩
  change g.val (e.symm (e (emb (y,x)))) = a (e.symm (e (emb (y,x)))) at hit
  rw [Equiv.symm_apply_apply] at hit
  exact hit.trans ((cube_inj p).extend_apply (Function.uncurry v) (fun _ => 0) (y,x))

#check omitted_single
#print axioms omitted_single
#check cube_interpolate
#print axioms cube_interpolate
end SliceCore.Block.Joint
