import SquareCounts

/-!
Geometry for two smooth projections. The combinatorial hypotheses in
`wide_geometry` are pointwise; the boundary count and the normalization to
true expectations are conclusions. Endpoints and coordinates are integral.
-/
namespace SquareSearch
open Moment

/-- The residue of the signed product modulo M P suffices both for
divisibility and for the exact residue of the inverse projection. -/
theorem projection_mod (f s n M P : Int) (hm : M ≠ 0) :
    let r := n % (M*P)
    (f - s*n) % M = (f - s*r) % M ∧
    ((f - s*n) / M) % P = ((f - s*r) / M) % P := by
  intro r
  let t := -s * (n / (M*P))
  have h : f - s*n = (f - s*r) + M * (P * t) := by
    have he : n = r + M*P * (n / (M*P)) := (Int.emod_add_mul_ediv _ _).symm
    calc
      f - s*n = f - s*(r + M*P * (n / (M*P))) := congrArg (fun z => f - s*z) he
      _ = _ := by unfold t; grind
  rw [h, Int.add_mul_emod_self_left, Int.add_mul_ediv_left _ _ hm,
    Int.add_mul_emod_self_left]; exact ⟨rfl, rfl⟩

def ridge (a : Int) (p : Point) := p.1 + a*p.2

def inverse (a b u v : Int) : Point :=
  let y := (v-u)/(b-a)
  (u - a*y, y)

theorem inverse_ridge {a b : Int} (h : b ≠ a) (p : Point) :
    inverse a b (ridge a p) (ridge b p) = p := by
  have he : ridge b p - ridge a p = (b-a)*p.2 := by unfold ridge; grind
  simp only [inverse, he, Int.mul_ediv_cancel_left _ (show b-a ≠ 0 by omega)]
  unfold ridge; simp

/-- Shifting either projection by ΔQ preserves integrality and both
coefficient residues, hence any root or derivative mask modulo Q. -/
theorem lattice_shift (a b u v Q i j : Int) (h : b ≠ a) :
    let d := b-a
    let u' := u + d*Q*i
    let v' := v + d*Q*j
    let p := inverse a b u v
    let p' := inverse a b u' v'
    (v'-u') % d = (v-u) % d ∧ p'.1 % Q = p.1 % Q ∧ p'.2 % Q = p.2 % Q := by
  intro d u' v' p p'
  have hd : d ≠ 0 := by unfold d; omega
  have he : v'-u' = (v-u) + d * (Q * (j-i)) := by unfold u' v'; grind
  have hy : p'.2 = p.2 + Q * (j-i) := by
    change (v'-u')/d = (v-u)/d + _
    rw [he, Int.add_mul_ediv_left _ _ hd]
  have hx : p'.1 = p.1 + Q * (d*i - a*(j-i)) := by
    change u' - a*p'.2 = u - a*p.2 + _
    rw [hy]; unfold u'; grind
  rw [he, hx, hy, Int.add_mul_emod_self_left, Int.add_mul_emod_self_left,
    Int.add_mul_emod_self_left]; exact ⟨rfl, rfl, rfl⟩

/-- Error amplification of the two-projection inverse on integral sites. -/
theorem inverse_error {a b : Int} {p q : Point} {r : Nat} (h : b ≠ a)
    (hu : (ridge a p - ridge a q).natAbs ≤ r) (hv : (ridge b p - ridge b q).natAbs ≤ r) :
    (p.1-q.1).natAbs ≤ r + a.natAbs * (2*r) ∧ (p.2-q.2).natAbs ≤ 2*r := by
  have hy : (p.2-q.2).natAbs ≤ 2*r := by
    have hd : 1 ≤ (b-a).natAbs := Int.natAbs_pos.mpr (by omega)
    have hl := Nat.mul_le_mul_right (p.2-q.2).natAbs hd
    rw [Nat.one_mul, ← Int.natAbs_mul,
      show (b-a)*(p.2-q.2) = (ridge b p-ridge b q) - (ridge a p-ridge a q) by unfold ridge; grind] at hl
    exact Nat.le_trans hl (Nat.le_trans (Int.natAbs_sub_le _ _) (by omega))
  refine ⟨?_, hy⟩
  rw [show p.1-q.1 = (ridge a p-ridge a q) - a*(p.2-q.2) by unfold ridge; grind]
  apply Nat.le_trans (Int.natAbs_sub_le _ _)
  rw [Int.natAbs_mul]
  exact Nat.add_le_add hu (Nat.mul_le_mul_left _ hy)

private def rect (x y : Int) (u v : Nat) :=
  (List.range u).flatMap fun i : Nat => (List.range v).map fun j : Nat => (x+i, y+j)

private theorem rect_len (x y : Int) (u v : Nat) : (rect x y u v).length = u*v := by
  induction u with
  | zero => simp [rect]
  | succ u ih =>
    simp only [rect, List.range_succ (n := u), List.flatMap_append, List.length_append,
      List.flatMap_cons, List.flatMap_nil, List.append_nil, List.length_map, List.length_range,
      Nat.succ_mul] at ih ⊢
    rw [ih]

private theorem rect_mem (x y : Int) (u v : Nat) (p : Point) :
    p ∈ rect x y u v ↔ x ≤ p.1 ∧ p.1 < x+u ∧ y ≤ p.2 ∧ p.2 < y+v := by
  cases p with
  | mk a b =>
    simp only [rect, List.mem_flatMap, List.mem_map, List.mem_range, Prod.mk.injEq]
    constructor
    · rintro ⟨i, hi, j, hj, h⟩; omega
    · intro h; exact ⟨(a-x).toNat, by omega, (b-y).toNat, by omega, by omega⟩

private def strips (A k : Nat) (o : Point) (r s : Nat) :=
  let u := A * 2^k
  let v := 2^k
  rect (o.1-r) (o.2-s) (2*r) (v+2*s) ++ rect (o.1+u-r) (o.2-s) (2*r) (v+2*s) ++
  rect (o.1-r) (o.2-s) (u+2*r) (2*s) ++ rect (o.1-r) (o.2+v-s) (u+2*r) (2*s)

def fringe (A k r s : Nat) := 4*r*(2^k+2*s) + 4*s*(A*2^k+2*r)

private theorem strips_len (A k : Nat) (o : Point) (r s : Nat) :
    (strips A k o r s).length = fringe A k r s := by
  simp only [strips, List.length_append, rect_len, fringe]; grind

private theorem strips_mem {A k r s : Nat} {o p q : Point}
    (hx : (p.1-q.1).natAbs ≤ r) (hy : (p.2-q.2).natAbs ≤ s)
    (h : ¬(InBox A k o p ↔ InBox A k o q)) : p ∈ strips A k o r s := by
  simp only [strips, List.mem_append, rect_mem, Int.natCast_add]
  unfold InBox at h; omega

private theorem indicator_avg (A k : Nat) (o : Point) (xs : List Point) (hn : xs.Nodup)
    (hb : ∀ p ∈ xs, InBox A k o p) :
    avg (box A k o) (fun p => if p ∈ xs then 1 else 0) = density A k * (xs.length : Rat) := by
  induction xs with
  | nil =>
    have hz (s : Dist Point) : avg s (fun _ => 0) = 0 := by
      induction s with
      | nil => rfl
      | cons a s ih => rw [avg_cons, ih, Rat.mul_zero, Rat.add_zero]
    simp [hz, Rat.mul_zero]
  | cons x xs ih =>
    obtain ⟨hx, ht⟩ := List.nodup_cons.mp hn
    have he : (fun p => if p ∈ x :: xs then (1 : Rat) else 0) =
        fun p => (if p = x then 1 else 0) + (if p ∈ xs then 1 else 0) := by
      funext p; by_cases hp : p = x <;> simp [hp, hx, Rat.add_zero, Rat.zero_add]
    rw [he, avg_add, box_point, ite_eq_left (hb x (by simp)),
      ih ht (fun y hy => hb y (by simp [hy])), List.length_cons, Rat.natCast_add]
    unfold density; change _ = (_ : Rat) * ((_ : Rat) + 1); grind

private theorem avg_agree {f g : Point → Rat} {s : Dist Point}
    (h : ∀ x ∈ support s, f x = g x) : avg s f = avg s g := by
  induction s with
  | nil => rfl
  | cons a s ih =>
    rw [avg_cons, avg_cons, h a.1 (by simp [support]), ih (fun x hx => h x (List.mem_cons_of_mem _ hx))]

namespace Window

/-- Reference expansion of accepted windows. The index identifies the first
projection even when two queries use exactly the same second-projection mask. -/
def sites (w : Plan) (site : Nat → Int → Point) : List Point :=
  w.queries.zipIdx.flatMap fun t =>
    let q := t.1
    ((((w.ys.drop q.lo).take q.len).filter
      (w.masks[q.mask]?.getD (fun _ => false))).map (site t.2))

theorem sites_size (w : Plan) (site : Nat → Int → Point) :
    (sites w site).length = w.exactCount := by
  let size := fun q : Query => (((w.ys.drop q.lo).take q.len).filter
    (w.masks[q.mask]?.getD (fun _ => false))).length
  simp only [sites, List.length_flatMap, List.length_map]
  change (w.queries.zipIdx.map (size ∘ Prod.fst)).sum = _
  rw [← List.map_map, List.zipIdx_map_fst]; rfl

structure Geometry (w : Plan) (A k : Nat) (o : Point) (value : Point → Rat) where
  site : Nat → Int → Point
  unique : (sites w site).Nodup
  inside : ∀ p ∈ sites w site, InBox A k o p
  represents : ∀ p, InBox A k o p → value p = if p ∈ sites w site then 1 else 0

theorem narrow_geometry {w : Plan} {A k : Nat} {o : Point} {value : Point → Rat}
    (g : Geometry w A k o value) :
    density A k * (w.exactCount : Rat) = avg (box A k o) value := by
  rw [← sites_size w g.site, ← indicator_avg _ _ _ _ g.unique g.inside]
  exact avg_agree fun p hp => (g.represents p ((box_mem _ _ _ _).mp hp)).symm

end Window

namespace Tiles
open DP
abbrev Source := Item × Item

/-- `eligible` handles all arithmetic flags, including inverse integrality.
`site` and `center` are exact and rounded integral coordinates respectively. -/
structure Geometry (w : Plan) (A k : Nat) (o : Point) (value : Point → Rat) where
  eligible : Source → Bool
  site : Source → Point
  center : Source → Point
  r : Nat
  s : Nat
  unique : ((w.pairs.filter eligible).map site).Nodup
  represents : ∀ p, InBox A k o p → value p =
    if p ∈ (w.pairs.filter eligible).map site then 1 else 0
  rounded : ∀ z ∈ w.pairs, w.hits z = bit (eligible z && decide (InBox A k o (center z)))
  close : ∀ z ∈ w.pairs, eligible z = true →
    ( (site z).1 - (center z).1 ).natAbs ≤ r ∧ ( (site z).2 - (center z).2 ).natAbs ≤ s

theorem wide_geometry {w : Plan} {A k : Nat} {o : Point} {value : Point → Rat}
    (g : Geometry w A k o value) :
    ∃ truth edge, Boundary w truth edge (fringe A k g.r g.s) ∧
      density A k * (w.pairs.countP truth : Rat) = avg (box A k o) value := by
  let actual := fun z => decide (InBox A k o (g.site z))
  let approx := fun z => decide (InBox A k o (g.center z))
  let truth := fun z => g.eligible z && actual z
  let edge := fun z => g.eligible z && (actual z != approx z)
  have unique (p : Source → Bool) :
      ((w.pairs.filter (fun z => g.eligible z && p z)).map g.site).Nodup := by
    rw [show (fun z => g.eligible z && p z) = (fun z => p z && g.eligible z) from
      funext fun z => Bool.and_comm _ _, ← List.filter_filter]
    exact g.unique.sublist ((List.filter_sublist).map _)
  refine ⟨truth, edge, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro z hz; rw [g.rounded z hz]; unfold bit; split <;> omega
  · intro z hz he
    rw [g.rounded z hz]
    change bit (g.eligible z && approx z) = bit (g.eligible z && actual z)
    unfold edge at he
    cases h : g.eligible z <;> cases ha : actual z <;> cases hb : approx z <;>
      first | rfl | simp [h, ha, hb] at he
  · have sub : (w.pairs.filter edge).map g.site ⊆ strips A k o g.r g.s := by
      intro p hp
      obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hp
      obtain ⟨hz, he⟩ := List.mem_filter.mp hz
      obtain ⟨hel, hne⟩ := Bool.and_eq_true _ _ |>.mp he
      obtain ⟨hx, hy⟩ := g.close z hz hel
      apply strips_mem hx hy
      intro eq
      simp [actual, approx, eq] at hne
    have nodup : ((w.pairs.filter edge).map g.site).Nodup := unique _
    have h := nodup.length_le_of_subset sub
    rw [List.length_map, strips_len] at h
    rw [List.countP_eq_length_filter]; exact h
  · let xs := (w.pairs.filter truth).map g.site
    have hm (p : Point) : p ∈ xs ↔ p ∈ (w.pairs.filter g.eligible).map g.site ∧ InBox A k o p := by
      simp only [xs, List.mem_map, List.mem_filter, truth, Bool.and_eq_true, actual, decide_eq_true_eq]
      constructor
      · rintro ⟨z, ⟨hz, h, hi⟩, rfl⟩; exact ⟨⟨z, ⟨hz,h⟩, rfl⟩, hi⟩
      · rintro ⟨⟨z, ⟨hz,h⟩, rfl⟩, hi⟩; exact ⟨z, ⟨hz,h,hi⟩, rfl⟩
    have he (p : Point) (hp : p ∈ support (box A k o)) :
        value p = if p ∈ xs then 1 else 0 := by
      have h := (box_mem _ _ _ _).mp hp
      simp only [g.represents p h, hm, h, and_true]
    rw [avg_agree he, indicator_avg _ _ _ xs (unique actual)
      (fun p hp => ((hm p).mp hp).2), List.countP_eq_length_filter]
    simp only [xs, List.length_map]
end Tiles

#print axioms projection_mod
#print axioms inverse_ridge
#print axioms lattice_shift
#print axioms inverse_error
#print axioms Window.narrow_geometry
#print axioms Tiles.wide_geometry
end SquareSearch
