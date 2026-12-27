import SenderDisabled
import SenderChipProgram

/-! Public OR windows for the ordered chip itinerary. The internal gates are
indexed by the addresses actually visited, not by paths: paths with a common
prefix use the same gate. A base address, in contrast, recovers the entire
path and its root. -/
namespace DepthThree.Sender.Decoder
open Finset Nested Placement A5Switch Classical
noncomputable section

variable {a h k n : ℕ} {w : ℕ → ℕ} {g c : G} {U : Finset (Fin n)}
  {d : Fin n → ℕ} {chips : List (Chip a)} {I : Finset (Fin k)}
  {card : I.card = chips.length}

/-- Geometry only: one public window per script occurrence. -/
structure Windows (n m : ℕ) where
  span : Fin m → Finset (Fin n)
  occupied : ∀ i, (span i).Nonempty
  disjoint : ∀ i j, i ≠ j → Disjoint (span i) (span j)

namespace Windows
variable {l : List Slot} (pack : Packed U d w l)

def position : Fin l.length ↪o Fin n :=
  pack.chosen.orderEmbOfFin (by simpa using congrArg List.length pack.order)

def Aligned (B : Windows n l.length) (p : Packed U d w l) : Prop :=
  ∀ i, position p i ∈ B.span i

/-- Give each occurrence the gap up to the next chosen position. This
works for any `Packed`, even when its original width windows were forgotten. -/
def around : Windows n l.length where
  span i := univ.filter fun r => position pack i ≤ r ∧ ∀ j, position pack j ≤ r → j ≤ i
  occupied i := ⟨position pack i,mem_filter.mpr ⟨mem_univ _,le_rfl,
    fun _ e => (position pack).le_iff_le.mp e⟩⟩
  disjoint i j ne := disjoint_left.mpr fun _ hi hj => by
    obtain ⟨_,li,ui⟩ := mem_filter.mp hi
    obtain ⟨_,lj,uj⟩ := mem_filter.mp hj
    exact ne (le_antisymm (uj i li) (ui j lj))

lemma aligned_around : (around pack).Aligned pack := fun _ =>
  mem_filter.mpr ⟨mem_univ _,le_rfl,fun _ e => (position pack).le_iff_le.mp e⟩

private lemma code (i : Fin l.length) : pack.code (position pack i) = l.get i := by
  have eq := List.getElem_of_eq pack.order.symm i.isLt
  rw [List.getElem_map] at eq
  rw [position,orderEmbOfFin_apply]
  exact eq.symm

lemma padded {B : Windows n l.length} (ok : B.Aligned pack) (z : Data) (i : Fin l.length) :
    Padded (pack.raw z) (B.span i) ((l.get i).eval z) := by
  refine ⟨position pack i,ok i,fun r hr => ?_⟩
  by_cases mem : r ∈ pack.chosen
  · have ran : r ∈ Set.range (position pack) := by
      rw [position,range_orderEmbOfFin]; exact mem
    obtain ⟨j,rfl⟩ := ran
    have eq : i = j := by
      by_contra ne
      exact disjoint_left.mp (B.disjoint _ _ ne) hr (ok j)
    subst j
    rw [Packed.raw,ite_eq_left mem,code,ite_eq_left rfl]
  · have ne : r ≠ position pack i := by
      rintro rfl; exact mem (pack.chosen.orderEmbOfFin_mem _ _)
    rw [Packed.raw,ite_eq_right mem,ite_eq_right ne]

end Windows

private lemma digits {q j k : ℕ} {x y : Fin q} (eq : j*q + x.val = k*q + y.val) :
    j = k ∧ x = y := by
  rw [Nat.mul_comm j,Nat.mul_comm k] at eq
  have pos : 0 < q := Nat.zero_lt_of_lt x.isLt
  constructor
  · simpa only [Nat.mul_add_div pos,Nat.div_eq_of_lt x.isLt,Nat.div_eq_of_lt y.isLt,
      Nat.add_zero] using congrArg (· / q) eq
  · exact Fin.ext (by simpa only [Nat.mul_add_mod,Nat.mod_eq_of_lt x.isLt,
      Nat.mod_eq_of_lt y.isLt] using congrArg (· % q) eq)

/-- Row-major addressing loses neither the root nor any child index. -/
theorem routes_base_injective (h : ℕ) (w : ℕ → ℕ) (remaining level j k : ℕ)
    (p q : (routes h w remaining level).Path)
    (eq : (routes h w remaining level).base j p = (routes h w remaining level).base k q) :
    j = k ∧ p = q := by
  induction remaining generalizing level j k with
  | zero => exact digits (x := p) (y := q) eq
  | succ r ih =>
    change Fin (fan h w level) × (routes h w r (level+1)).Path at p q
    obtain ⟨e,t⟩ := ih (level+1) (j*fan h w level+p.1.val) (k*fan h w level+q.1.val) p.2 q.2 eq
    obtain ⟨jk,first⟩ := digits e
    exact ⟨jk,Prod.ext first t⟩

private def baseSlot (j : ℕ) (b : Bool) : Slot :=
  ⟨.base j b,fun (v : Bool) => if v then (if b then D else T0) else 1⟩

private lemma base_mem (h : ℕ) (w : ℕ → ℕ) (r i j : ℕ) (p : (routes h w r i).Path) (b : Bool) :
    baseSlot ((routes h w r i).base j p) b ∈ forest h w r i j := by
  induction r generalizing i j with
  | zero =>
    change Fin (w i) at p
    rw [forest]
    refine List.mem_flatMap.mpr ⟨p,List.mem_finRange _,?_⟩
    cases b <;> simp [routes,baseSlot,leaf,bracket]
  | succ r ih =>
    change Fin (fan h w i) × (routes h w r (i+1)).Path at p
    rw [forest]
    refine List.mem_flatMap.mpr ⟨p.1,List.mem_finRange _,?_⟩
    simp only [bracket,List.mem_append]
    exact .inl (.inl (.inr (ih _ _ p.2)))

private lemma inner_mem (h : ℕ) (w : ℕ → ℕ) (r i j : ℕ) (p : (routes h w r i).Path) (e : Fin r) :
    let u := (routes h w r i).inner j p e
    0 < u.1 ∧ hook (u.1-1) u.2 ∈ forest h w r i j := by
  induction r generalizing i j with
  | zero => exact Fin.elim0 e
  | succ r ih =>
    change Fin (fan h w i) × (routes h w r (i+1)).Path at p
    cases e using Fin.cases with
    | zero =>
      refine ⟨Nat.succ_pos i,?_⟩
      rw [forest]
      refine List.mem_flatMap.mpr ⟨p.1,List.mem_finRange _,?_⟩
      simp [routes,bracket]
    | succ e =>
      obtain ⟨pos,mem⟩ := ih (i+1) (j*fan h w i+p.1.val) p.2 e
      refine ⟨pos,?_⟩
      rw [forest]
      refine List.mem_flatMap.mpr ⟨p.1,List.mem_finRange _,?_⟩
      simp only [bracket,List.mem_append]
      exact .inl (.inl (.inr mem))

/-- Forward copies in the *same* increasing placement used by `Cells`. -/
def Designation.ordered (Dg : Designation chips) (sz : I.card = chips.length) : Outer a ↪ Fin k :=
  ⟨fun o => I.orderEmbOfFin sz (Dg.index o),(I.orderEmbOfFin sz).injective.comp Dg.index.injective⟩

namespace Itinerary
variable (h : ℕ) (w : ℕ → ℕ) (E : Outer a ↪ Fin k)

def root (E : Outer a ↪ Fin k) (i : Fin a) := (E (.inr (i,false))).val

def node (t : Fin a × (column h w).Path × Fin (h-1)) :=
  let u := (column h w).inner (root E t.1) t.2.1 t.2.2
  (u.1-1,u.2)

abbrev Nodes := ↥(Set.range (node h w E))

private def outer : Outer a → Slot
  | .inl u => gate (E (.inl u)).val tap
  | .inr (i,false) => rowBit h (root E i)
  | .inr (i,true) => gate (E (.inr (i,true))).val tap

private def request : First a (column h w).Path (Nodes h w E) → Slot
  | .inl o => outer h E o
  | .inr (.inl (i,p,b)) => baseSlot ((column h w).base (root E i) p) b
  | .inr (.inr u) => hook u.val.1 u.val.2

private lemma request_injective : Function.Injective (request h w E) := by
  have inj {u v : Outer a} (eq : (E u).val = (E v).val) : u = v := E.injective (Fin.ext eq)
  rintro (o | (⟨i,p,b⟩ | u)) (o' | (⟨i',p',b'⟩ | u')) eq <;>
    replace eq := congrArg Slot.port eq
  · let address : Port → ℕ
      | .row j | .ctl j => j
      | _ => 0
    have loc (v : Outer a) : address (outer h E v).port = (E v).val := by
      rcases v with (u|⟨j,_|_⟩) <;> rfl
    apply congrArg Sum.inl
    apply inj
    rw [← loc,← loc]
    exact congrArg address eq
  · rcases o with (v|⟨j,_|_⟩) <;> contradiction
  · rcases o with (v|⟨j,_|_⟩) <;> contradiction
  · rcases o' with (v|⟨j,_|_⟩) <;> contradiction
  · obtain ⟨e,rfl⟩ := Port.base.inj eq
    obtain ⟨ri,rfl⟩ := routes_base_injective h w (h-1) 0 (root E i) (root E i') p p' e
    have ii : i = i' := (Prod.mk.inj (Sum.inr.inj (inj ri))).1
    rw [ii]
  · contradiction
  · rcases o' with (v|⟨j,_|_⟩) <;> contradiction
  · contradiction
  · obtain ⟨e,f⟩ := Port.inner.inj eq
    rw [show u = u' from Subtype.ext (Prod.ext e f)]

private lemma cell_mem (g : G) (j : Fin k) {s : Slot} (mem : s ∈ cell h w j.val) :
    s ∈ script g k h w :=
  List.mem_append_right _ (List.mem_flatMap.mpr ⟨j,List.mem_finRange _,mem⟩)

private lemma column_mem (g : G) (i : Fin a) {s : Slot}
    (mem : s ∈ forest h w (h-1) 0 (root E i)) : s ∈ script g k h w := by
  apply cell_mem h w g (E (.inr (i,false)))
  simp only [cell,switch,band,List.mem_append]
  exact .inr (.inl (.inl (.inl (.inl (.inr (.inl mem))))))

private lemma request_mem (g : G) (v) : request h w E v ∈ script g k h w := by
  rcases v with (o | (⟨i,p,b⟩ | ⟨u,⟨⟨i,p,e⟩,rfl⟩⟩))
  · apply cell_mem h w g (E o)
    rcases o with (v|⟨j,_|_⟩) <;> simp [request,outer,root,cell,switch]
  · exact column_mem h w E g i (base_mem h w (h-1) 0 _ p b)
  · exact column_mem h w E g i (inner_mem h w (h-1) 0 _ p e).2

private def occurrence (g : G) (v : First a (column h w).Path (Nodes h w E)) :
    Fin (script g k h w).length :=
  ⟨_,List.idxOf_lt_length_iff.mpr (request_mem h w E g v)⟩

private lemma at_occurrence (g : G) (v) :
    (script g k h w).get (occurrence h w E g v) = request h w E v :=
  List.getElem_idxOf _

/-- One first occurrence per requested port. The decoder's wiring knows
only the ordered itinerary and windows, never which pin in a window is live. -/
def layout (g : G) (B : Windows n (script g k h w).length) : Public n a h w (Nodes h w E) where
  slot v := B.span (occurrence h w E g v)
  occupied _ := B.occupied _
  disjoint u v ne := B.disjoint _ _ fun e => ne (request_injective h w E (by
    rw [← at_occurrence h w E g u,← at_occurrence h w E g v,e]))
  internal i p e := Set.rangeFactorization (node h w E) (i,p,e)
  root := root E

end Itinerary

open Itinerary
variable {pack : Packed U d w (script g k h w)} {B : Windows n (script g k h w).length}
  {V : Type*} {A : V → Type*} {eval : (Fin n → G) → ℕ → ∀ v, A v}
  {z : Bits a → Bits a → Option (Setting a) → Data}

/-- Membership of the chosen physical positions in the public windows is
sufficient. The seven readings follow from the chip equations and script. -/
theorem Cells.readings (Dg : Designation chips) (align : B.Aligned pack)
    {data : Data} {x y : Bits a} {s : Setting a}
    (cells : Cells h w data x y (some s) chips I card) :
    Readings (layout h w (Dg.ordered card) g B) (pack.raw data) data x y s := by
  let E := Dg.ordered card
  let L := layout h w E g B
  have read (v) : Padded (pack.raw data) (L.slot v) ((request h w E v).eval data) := by
    rw [← at_occurrence h w E g v]
    exact Windows.padded pack align data _
  constructor
  · intro i
    have r : data.row (root E i) = x i :=
      (cells.inside (Dg.index (.inr (i,false)))).1.trans (Dg.row i x)
    rw [← r]
    exact read (.inl (.inr (i,false)))
  · intro i
    have t : data.ctl (E (.inr (i,true))).val = (if s.1 i then (Dg.code i s.2).succ else 0) :=
      (cells.inside (Dg.index (.inr (i,true)))).2.2.trans (Dg.shift i s)
    refine ⟨Dg.code i s.2,?_⟩
    rw [← t]
    exact read (.inl (.inr (i,true)))
  · have t : data.ctl (E (.inl ())).val = (if s.2 then Dg.insertCode.succ else 0) :=
      (cells.inside (Dg.index (.inl ()))).2.2.trans (Dg.flip s)
    refine ⟨Dg.insertCode,?_⟩
    rw [← t]
    exact read (.inl (.inl ()))
  · exact fun i => (cells.inside (Dg.index (.inr (i,false)))).2.1.trans (Dg.label i y)
  · intro i p e
    let u := (column h w).inner (root E i) p e
    have pos : 0 < u.1 := (inner_mem h w (h-1) 0 (root E i) p e).1
    have r := read (.inr (.inr (L.internal i p e)))
    change Padded _ _ (if data.inner (u.1-1+1) u.2 then T0 else 1) at r
    rw [Nat.sub_add_cancel pos] at r
    exact r
  · exact fun i p => read (.inr (.inl (i,p,false)))
  · exact fun i p => read (.inr (.inl (i,p,true)))

theorem Play.readings (play : Play eval pack chips I card z) (Dg : Designation chips)
    (x y : Bits a) (s : Setting a) :
    Readings (layout h w (Dg.ordered card) g (Windows.around pack))
      (pack.raw (z x y (some s))) (z x y (some s)) x y s :=
  (play.cells x y (some s)).readings Dg (Windows.aligned_around pack)

/-- The same circuit works for every aligned packing, and hence for every
play on those windows. Alignment constrains positions only. -/
theorem Windows.decoder (B : Windows n (script g k h w).length) (hh : 4 ≤ h)
    (Dg : Designation chips) (sz : I.card = chips.length) (prog : Program h c chips)
    (f : G → Bool) (cross : f g ≠ f (g*c)) :
    ∃ C : FiveLayers n a (column h w).Path (Nodes h w (Dg.ordered sz)),
      C.wires ≤ (h+19)*n ∧ ∀ {U : Finset (Fin n)} {d : Fin n → ℕ}
        {p : Packed U d w (script g k h w)}, B.Aligned p →
        ∀ {eval : (Fin n → G) → ℕ → ∀ v, A v} {z}, Play eval p chips I sz z →
        ∀ x y s, let word := p.raw (z x y (some s))
          C.eval (oneHot word) = f (List.ofFn word).prod := by
  obtain ⟨C,cost,ok⟩ := aligned_decoder hh (layout h w (Dg.ordered sz) g B) g c f cross
  refine ⟨C,cost,?_⟩
  intro U d p align eval z play x y s
  exact ok x y s _ _ k chips prog (play.placed x y s) (play.installed x y (some s))
    ((play.cells x y (some s)).readings Dg align)

/-- No layout, alignment or reading hypotheses for a single play. -/
theorem Play.aligned (play : Play eval pack chips I card z) (hh : 4 ≤ h)
    (Dg : Designation chips) (prog : Program h c chips) (f : G → Bool) (cross : f g ≠ f (g*c)) :
    ∃ C : FiveLayers n a (column h w).Path (Nodes h w (Dg.ordered card)),
      C.wires ≤ (h+19)*n ∧ ∀ x y s, let word := pack.raw (z x y (some s))
        C.eval (oneHot word) = f (List.ofFn word).prod := by
  obtain ⟨C,cost,ok⟩ := (Windows.around pack).decoder (A := A) hh Dg card prog f cross
  exact ⟨C,cost,ok (Windows.aligned_around pack) play⟩

#check routes_base_injective
#print axioms routes_base_injective
#check Itinerary.layout
#print axioms Itinerary.layout
#check Cells.readings
#print axioms Cells.readings
#check Play.readings
#print axioms Play.readings
#check Windows.decoder
#print axioms Windows.decoder
#check Play.aligned
#print axioms Play.aligned

end
end DepthThree.Sender.Decoder
