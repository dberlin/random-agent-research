import SquareDP
import SquareSearch

/-!
Finite projection counters. A narrow instance stores projected coordinates
and congruence masks; a wide instance uses a list of products of bin masks.
The adapter separates the arithmetic representation of the true event and
its boundary estimates from the correctness of the algorithms counting it.
-/
namespace SquareSearch
open Moment

namespace Window

structure Query where
  mask : Nat
  lo : Nat
  len : Nat

structure Plan where
  ys : List Int
  masks : List (Int → Bool)
  queries : List Query

def scan (ys : List Int) (p : Int → Bool) : Array Nat :=
  (ys.scanl (fun n y => if p y then n+1 else n) 0).toArray

def rangeCount (a : Array Nat) (i j : Nat) := (a[j]?.getD 0) - (a[i]?.getD 0)

private theorem rank (ys : List Int) (p : Int → Bool) (i : Nat) (hi : i ≤ ys.length) :
    (scan ys p)[i]? = some ((ys.take i).countP p) := by
  have fold (l : List Int) (n : Nat) : l.foldl (fun a y => if p y then a+1 else a) n =
      n + l.countP p := by
    induction l generalizing n with
    | nil => simp
    | cons y l ih => rw [List.foldl_cons, ih, List.countP_cons]; split <;> omega
  rw [scan, List.getElem?_toArray, List.getElem?_scanl, ite_eq_left hi, fold, Nat.zero_add]

theorem range_spec (ys : List Int) (p : Int → Bool) (lo len : Nat) (h : lo + len ≤ ys.length) :
    rangeCount (scan ys p) lo (lo+len) = (((ys.drop lo).take len).filter p).length := by
  rw [rangeCount, rank _ _ _ h, rank _ _ _ (by omega), List.take_add, List.countP_append]
  simp only [Option.getD_some, List.countP_eq_length_filter]; omega

def Plan.count (w : Plan) :=
  let tables := (w.masks.map (scan w.ys)).toArray
  (w.queries.map fun q => rangeCount (tables[q.mask]?.getD #[]) q.lo (q.lo+q.len)).sum

def Plan.exactCount (w : Plan) :=
  (w.queries.map fun q => (((w.ys.drop q.lo).take q.len).filter
    (w.masks[q.mask]?.getD (fun _ => false))).length).sum

def Plan.Valid (w : Plan) := ∀ q ∈ w.queries, q.mask < w.masks.length ∧ q.lo + q.len ≤ w.ys.length

theorem count_spec {w : Plan} (h : w.Valid) : w.count = w.exactCount := by
  unfold Plan.count Plan.exactCount
  apply congrArg List.sum
  apply List.map_congr_left
  intro q hq
  obtain ⟨hm, hi⟩ := h q hq
  simp only [List.getElem?_toArray, List.getElem?_map, List.getElem?_eq_getElem hm,
    Option.map_some, Option.getD_some]
  exact range_spec _ _ _ _ hi

def Plan.visits (w : Plan) := w.masks.length * (w.ys.length + 1) + w.queries.length

theorem visits_bound {w : Plan} {P A W : Nat} (hp : w.masks.length ≤ P)
    (hy : w.ys.length ≤ A * W) (hq : w.queries.length ≤ A * W) :
    w.visits ≤ (P*(A+1) + A) * (1+W) := by
  have h := Nat.add_le_add (Nat.mul_le_mul hp (Nat.add_le_add_right hy 1)) hq
  apply Nat.le_trans h
  rw [Nat.add_mul, Nat.mul_assoc P]
  apply Nat.add_le_add
  · apply Nat.mul_le_mul_left; rw [Nat.succ_mul, Nat.mul_add, Nat.mul_one]; omega
  · rw [Nat.mul_add, Nat.mul_one]; omega

#guard rangeCount #[0,1,1,2,3] 1 3 == 1
end Window

namespace Tiles
open DP

structure Axis where
  M : Nat
  P : Nat
  cap : Nat
  items : List Item

abbrev Mask := Item → Bool
abbrev Tile := Mask × Mask

structure Plan where
  left : Axis
  right : Axis
  blocks : List Tile

def Axis.m (a : Axis) := a.M * a.P

def Axis.round (a : Axis) (t : Item) : Item := (t.1 % a.m, min a.cap t.2)

def bit (b : Bool) : Nat := if b then 1 else 0

def Axis.readout (a : Axis) : Mask → Nat :=
  let d := table a.m a.cap a.items
  fun test => weight d fun i => bit (test (decode a.cap i))

def Axis.Valid (a : Axis) := 0 < a.m

theorem readout_spec {a : Axis} (h : a.Valid) (test : Mask) :
    a.readout test = ((products a.items).map fun t => bit (test (a.round t))).sum :=
  weighted_count h _ _ (fun z => bit (test z))

def Plan.count (w : Plan) :=
  let l := w.left.readout
  let r := w.right.readout
  (w.blocks.map fun b => l b.1 * r b.2).sum

def Plan.pairs (w : Plan) :=
  (products w.left.items).flatMap fun x => (products w.right.items).map (x, ·)

def Plan.hits (w : Plan) (z : Item × Item) :=
  (w.blocks.map fun b => bit (b.1 (w.left.round z.1)) * bit (b.2 (w.right.round z.2))).sum

private theorem distribute (xs ys : List Item) (u v : Item → Nat) :
    (xs.map u).sum * (ys.map v).sum =
      ((xs.flatMap fun x => ys.map (x, ·)).map fun z => u z.1 * v z.2).sum := by
  have h (c : Nat) : c * (ys.map v).sum = (ys.map fun y => c * v y).sum := by
    induction ys with
    | nil => simp
    | cons y ys ih => simp only [List.map_cons, List.sum_cons, Nat.mul_add, ih]
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.map_cons, List.sum_cons, Nat.add_mul, ih, h, List.flatMap_cons,
      List.map_append, List.sum_append, List.map_map]; rfl

private theorem exchange {α β : Type} (xs : List α) (ys : List β) (g : α → β → Nat) :
    (xs.map fun x => (ys.map (g x)).sum).sum = (ys.map fun y => (xs.map fun x => g x y).sum).sum := by
  have add (u v : β → Nat) : (ys.map fun y => u y + v y).sum = (ys.map u).sum + (ys.map v).sum := by
    induction ys with
    | nil => rfl
    | cons y ys ih => simp only [List.map_cons, List.sum_cons, ih]; omega
  induction xs with
  | nil =>
    simp only [List.map_nil, List.sum_nil]
    clear add
    induction ys with
    | nil => rfl
    | cons y ys ih => simp only [List.map_cons, List.sum_cons, Nat.zero_add]; exact ih
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    exact (add (g x) (fun y => (xs.map fun a => g a y).sum)).symm

theorem count_spec {w : Plan} (hl : w.left.Valid) (hr : w.right.Valid) :
    w.count = (w.pairs.map w.hits).sum := by
  let f := fun (b : Tile) (z : Item × Item) =>
    bit (b.1 (w.left.round z.1)) * bit (b.2 (w.right.round z.2))
  refine Eq.trans ?_ (exchange w.blocks w.pairs f)
  apply congrArg List.sum
  apply List.map_congr_left
  intro b _
  rw [readout_spec hl, readout_spec hr]
  exact distribute _ _ (fun t => bit (b.1 (w.left.round t))) (fun t => bit (b.2 (w.right.round t)))

/-- Geometric obligations: disjoint rounded tiles, exact agreement away
from a boundary set, and a bound on that set, counted with multiplicity. -/
structure Boundary (w : Plan) (truth edge : Item × Item → Bool) (B : Nat) : Prop where
  disjoint : ∀ z ∈ w.pairs, w.hits z ≤ 1
  agree : ∀ z ∈ w.pairs, edge z = false → w.hits z = bit (truth z)
  small : w.pairs.countP edge ≤ B

theorem error_bound {w : Plan} (hl : w.left.Valid) (hr : w.right.Valid)
    {truth edge : Item × Item → Bool} {B : Nat} (h : Boundary w truth edge B) :
    w.count ≤ w.pairs.countP truth + B ∧ w.pairs.countP truth ≤ w.count + B := by
  have aux (xs : List (Item × Item)) (sub : xs ⊆ w.pairs) :
      (xs.map w.hits).sum ≤ xs.countP truth + xs.countP edge ∧
      xs.countP truth ≤ (xs.map w.hits).sum + xs.countP edge := by
    induction xs with
    | nil => simp
    | cons z xs ih =>
      obtain ⟨hz, hsub⟩ := List.cons_subset.mp sub
      have := ih hsub
      have := h.disjoint z hz
      rw [List.map_cons, List.sum_cons, List.countP_cons, List.countP_cons]
      cases he : edge z with
      | true => simp only [ite_true]; split <;> omega
      | false => rw [h.agree z hz he]; unfold bit; split <;> omega
  have := aux w.pairs (List.Subset.refl _)
  have := h.small
  rw [count_spec hl hr]; omega

def Axis.visits (a : Axis) (n : Nat) := (a.items.length + 1 + n) * cells a.m a.cap

def Plan.visits (w : Plan) := w.left.visits w.blocks.length + w.right.visits w.blocks.length

def Axis.rate (a : Axis) (n H : Nat) := (a.items.length + 1 + n) * a.P * H

theorem visits_bound {a : Axis} {X W H : Nat} (n : Nat)
    (mesh : (a.cap + 1) * a.M ≤ H * (1 + X / W)) :
    a.visits n ≤ a.rate n H * (1 + X / W) := by
  calc
    _ = ((a.items.length + 1 + n) * a.P) * ((a.cap + 1) * a.M) := by
      unfold Axis.visits cells Axis.m; grind
    _ ≤ _ := Nat.mul_le_mul_left _ mesh
    _ = _ := by unfold Axis.rate; rw [Nat.mul_assoc ((a.items.length + 1 + n) * a.P)]

end Tiles

/-- Data generator for one field row; neither the true wide predicate nor
the exceptional set is consulted when running the counter. -/
structure Projection where
  value : Point → Rat
  small : Nat → Point → Window.Plan
  large : Nat → Point → Tiles.Plan

def density (A k : Nat) := (A : Rat)⁻¹ * (1/4 : Rat)^k

def Projection.row (p : Projection) (A : Nat) : Row where
  value := p.value
  narrow := fun k x => let w := p.small k x; (density A k * (w.count : Rat), w.visits)
  wide := fun k x => let w := p.large k x; (density A k * (w.count : Rat), w.visits)

structure NarrowSetup (w : Window.Plan) (A k K : Nat) (mean : Rat) : Prop where
  valid : w.Valid
  exact : density A k * (w.exactCount : Rat) = mean
  lengths : ∃ P D, w.masks.length ≤ P ∧ w.ys.length ≤ D * 2^k ∧ w.queries.length ≤ D * 2^k ∧
    P*(D+1) + D ≤ K

structure WideSetup (w : Tiles.Plan) (A k X K : Nat) (e mean : Rat) : Prop where
  left : w.left.Valid
  right : w.right.Valid
  geometry : ∃ truth edge B, Tiles.Boundary w truth edge B ∧
    density A k * (w.pairs.countP truth : Rat) = mean ∧ density A k * (B : Rat) ≤ e
  mesh : ∃ H, (w.left.cap + 1) * w.left.M ≤ H * (1 + X / 2^k) ∧
    (w.right.cap + 1) * w.right.M ≤ H * (1 + X / 2^k) ∧
    w.left.rate w.blocks.length H + w.right.rate w.blocks.length H ≤ K

theorem certify {F : Field} {X K : Nat} {e : Rat} (ha : 0 < F.A) (he : 0 ≤ e)
    (plans : ∀ r ∈ F.rows, ∃ p : Projection, r = p.row F.A ∧ ∀ k < F.d, ∀ x, F.Valid k x →
      (2^k ≤ X / 2^k → NarrowSetup (p.small k x) F.A k K (avg (box F.A k x) p.value)) ∧
      (X / 2^k < 2^k → WideSetup (p.large k x) F.A k X K e (avg (box F.A k x) p.value))) :
    Certified F X K e := by
  refine ⟨ha, he, ?_, ?_⟩
  · intro r hr k hk hn x hx
    obtain ⟨p, rfl, setups⟩ := plans r hr
    have h := (setups k hk x hx).1 hn
    obtain ⟨_, _, hp, hy, hq, hc⟩ := h.lengths
    simp only [Projection.row, Window.count_spec h.valid]
    exact ⟨h.exact, Nat.le_trans (Window.visits_bound hp hy hq) (Nat.mul_le_mul_right _ hc)⟩
  · intro r hr k hk hw x hx
    obtain ⟨p, rfl, setups⟩ := plans r hr
    have h := (setups k hk x hx).2 hw
    obtain ⟨truth, edge, B, hb, hm, ht⟩ := h.geometry
    obtain ⟨hl, hr⟩ := Tiles.error_bound h.left h.right hb
    obtain ⟨H, h₁, h₂, hc⟩ := h.mesh
    simp only [Projection.row]
    constructor
    · have hd : 0 ≤ density F.A k := Rat.mul_nonneg
        (Rat.le_of_lt (Rat.inv_pos.mpr (Rat.natCast_pos.mpr ha))) (Rat.pow_nonneg (by decide +kernel))
      have l := Rat.mul_le_mul_of_nonneg_left (Rat.natCast_le_natCast.mpr hl) hd
      have r := Rat.mul_le_mul_of_nonneg_left (Rat.natCast_le_natCast.mpr hr) hd
      rw [Rat.natCast_add, Rat.mul_add] at l r
      unfold Near; grind
    · have hc' := Nat.mul_le_mul_right (1 + X / 2^k) hc
      rw [Nat.add_mul] at hc'
      exact Nat.le_trans (Nat.add_le_add (Tiles.visits_bound _ h₁) (Tiles.visits_bound _ h₂)) hc'

#print axioms Window.count_spec
#print axioms Tiles.count_spec
#print axioms Tiles.error_bound
#print axioms certify
end SquareSearch
