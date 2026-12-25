module

public import BandGeometryPrice

@[expose] public section
noncomputable section
namespace SliceCore.Block.Band.Geometry
open Classical Finset TensorBasis Module
variable {C q m p d L k a b c n x y z : ℕ}

/-- Each projected free coordinate is either low (or in the cube), or in one
interval of length `q`, even when different orientations are combined. -/
def levels (q r : ℕ) := Ioc 0 (2*q) ∪ Ioc (base q (r-1)) (base q (r-1)+q)

theorem levels_card (q r : ℕ) : (levels q r).card ≤ 3*q := by
  unfold levels
  apply (card_union_le _ _).trans
  simp only [Nat.card_Ioc]
  omega

private theorem arm_levels {r : ℕ} (hx : 0 < x) (hy : 0 < y)
    (h : arm C q r k x y z) : x ∈ levels q r ∧ y ∈ levels q r ∧ z ∈ levels q r := by
  obtain ⟨l,u,s,_⟩ := h
  have := s.trans side_le
  exact ⟨mem_union_left _ (mem_Ioc.mpr ⟨hx,by omega⟩),mem_union_left _ (mem_Ioc.mpr ⟨hy,by omega⟩),
    mem_union_right _ (mem_Ioc.mpr ⟨l,u⟩)⟩

theorem cell_levels {i : Index q} {u : Grid m p d} (h : u ∈ cells C q m p d i) :
    u.1.val+1 ∈ levels q i.1 ∧ u.2.1.val+1 ∈ levels q i.1 ∧ u.2.2.val+1 ∈ levels q i.1 := by
  rw [mem_cells,holds] at h
  split at h
  · exact ⟨mem_union_left _ (mem_Ioc.mpr ⟨by omega,h.2.1⟩),mem_union_left _
      (mem_Ioc.mpr ⟨by omega,h.2.2.1⟩),mem_union_left _ (mem_Ioc.mpr ⟨by omega,h.2.2.2⟩)⟩
  rcases h with h|h|h
  · exact arm_levels (by omega) (by omega) h
  · obtain ⟨u,v,w⟩ := arm_levels (by omega) (by omega) h
    exact ⟨u,w,v⟩
  obtain ⟨u,v,w⟩ := arm_levels (by omega) (by omega) h
  exact ⟨w,u,v⟩

private theorem projection {i : Index q} (f : Grid m p d → Fin n)
    (h : ∀ u ∈ cells C q m p d i, (f u).val+1 ∈ levels q i.1) :
    ((cells C q m p d i).image f).card ≤ 3*q := by
  apply le_trans _ (levels_card q i.1)
  apply card_le_card_of_injOn (fun j => j.val+1)
  · intro j hj
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hj
    exact h u hu
  exact fun _ _ _ _ e => Fin.ext (Nat.succ.inj e)

private def address (u : Grid m p d) := (u.1.val+1,u.2.1.val+1,u.2.2.val+1)

private theorem address_inj : Function.Injective (address (m := m) (p := p) (d := d)) := by
  rintro ⟨x,y,z⟩ ⟨i,j,k⟩ h
  simpa [address,Fin.val_inj] using h

private theorem early (i : Index q) (hr : i.1.val ≤ 1) :
    (cells C q m p d i).card ≤ if i.2.val = 0 then (3*q)^3 else 0 := by
  split
  · let D := levels q i.1
    have bound := Nat.pow_le_pow_left (levels_card q i.1) 3
    apply le_trans _ bound
    rw [show (levels q i.1).card ^ 3 = (D ×ˢ D ×ˢ D).card by rw [card_product,card_product]; unfold D; ring]
    apply card_le_card_of_injOn address _ address_inj.injOn
    intro u hu
    obtain ⟨a,b,c⟩ := cell_levels hu
    exact mem_product.mpr ⟨a,mem_product.mpr ⟨b,c⟩⟩
  rename_i ne
  apply le_of_eq
  rw [card_eq_zero,eq_empty_iff_forall_notMem]
  intro u hu
  rw [mem_cells,holds] at hu
  split at hu
  · exact ne hu.1
  have r : i.1.val = 1 := by omega
  simp [arm,r,ne] at hu

private def strip (L k a b : ℕ) := omitted L (part k) 0 0 \
  omitted L (part k) (a / (L : ℝ)) (b / (L : ℝ))

private theorem strip_sum (L k a b c : ℕ) :
    (strip L k a b).card + (strip L k a c).card + (strip L k b c).card =
    retainedSites L (part k) (a / (L : ℝ)) (b / (L : ℝ)) (c / (L : ℝ)) := by
  have eq (u v : ℕ) : (strip L k u v).card +
      (omitted L (part k) (u / (L : ℝ)) (v / (L : ℝ))).card = (omitted L (part k) 0 0).card := by
    apply card_sdiff_add_card_eq_card
    rintro ⟨x,y⟩ h
    obtain ⟨hx,hy,s,_,_,t⟩ := mem_omitted.mp h
    exact mem_omitted.mpr ⟨hx,hy,s,by simpa,by simpa,t⟩
  have e := retained_add_saved L (part k) (a / (L : ℝ)) (b / (L : ℝ)) (c / (L : ℝ))
  unfold savedSites at e
  have := eq a b
  have := eq a c
  have := eq b c
  omega

private def box (C q r k a b : ℕ) :=
  Ioc (base q (r-1)) (base q (r-1)+q) ×ˢ strip (side C q (r-1)) k a b

private theorem in_box {r : ℕ} (hr : 1 < r) (hx : 0 < x) (hy : 0 < y)
    (h : arm C q r k x y z) (slab : ¬(a < x ∧ b < y)) : (z,x,y) ∈ box C q r k a b := by
  obtain ⟨l,u,s,t⟩ := h
  rw [ite_eq_right (by omega)] at t
  refine mem_product.mpr ⟨mem_Ioc.mpr ⟨l,u⟩,mem_sdiff.mpr ⟨mem_omitted.mpr
    ⟨hx,hy,s,by simpa,by simpa,t⟩,?_⟩⟩
  intro e
  have ne := (mem_omitted_nat (by omega : 0 < side C q (r-1))).mp e
  exact slab ⟨ne.2.1,ne.2.2.1⟩

private theorem positive {i : Index q} (hr : 1 < i.1.val) (tot : a+b+c ≤ q)
    (E : Finset (Grid m p d)) (sub : E ⊆ cells C q m p d i)
    (slab : ∀ u ∈ E, ¬(a ≤ u.1.val ∧ b ≤ u.2.1.val ∧ c ≤ u.2.2.val)) :
    E.card ≤ q * retainedSites (side C q (i.1.val-1)) (part i.2)
      (a / (side C q (i.1.val-1) : ℝ)) (b / (side C q (i.1.val-1) : ℝ))
      (c / (side C q (i.1.val-1) : ℝ)) := by
  let D := box C q i.1 i.2
  let f (t : ℕ × ℕ × ℕ) := (t.2.1,t.2.2,t.1)
  let g (t : ℕ × ℕ × ℕ) := (t.2.1,t.1,t.2.2)
  have sub' : E.card ≤ ((D a b).image f ∪ (D a c).image g ∪ D b c).card := by
    apply card_le_card_of_injOn address _ address_inj.injOn
    intro u hu
    have miss := slab u hu
    have h := mem_cells.mp (sub hu)
    rw [holds,ite_eq_right (by omega)] at h
    have big : 2*q ≤ base q (i.1.val-1) := Nat.le_add_right _ _
    rcases h with h|h|h
    · have l := h.1
      exact mem_union_left _ (mem_union_left _ (mem_image.mpr ⟨_,in_box hr (by omega) (by omega) h
        (a := a) (b := b) (by omega),rfl⟩))
    · have l := h.1
      exact mem_union_left _ (mem_union_right _ (mem_image.mpr ⟨_,in_box hr (by omega) (by omega) h
        (a := a) (b := c) (by omega),rfl⟩))
    have l := h.1
    exact mem_union_right _ (in_box hr (by omega) (by omega) h (by omega))
  apply sub'.trans
  apply (card_union_le _ _).trans
  apply (Nat.add_le_add_right (card_union_le _ _) _).trans
  apply (Nat.add_le_add_right (Nat.add_le_add card_image_le card_image_le) _).trans
  simp only [D,box,card_product,Nat.card_Ioc,Nat.add_sub_cancel_left,← Nat.mul_add,strip_sum]
  exact le_rfl

variable {F : Type} [Field F] {W : Submodule F (Fin m → F)}

/-- Initial singleton pivots: evaluation on the first `dim W` coordinates is faithful. -/
def initial (W : Submodule F (Fin m → F)) : Prop :=
  ∀ v ∈ W, (∀ i : Fin m, i.val < finrank F W → v i = 0) → v = 0

theorem keep_after (A : AxisCut W) (h : initial W) (i : Fin m) (hi : finrank F W ≤ i.val) :
    i ∈ Set.range A.keep := by
  by_contra out
  let v : Fin m → F := fun j => if j = i then 1 else 0
  have z := h _ (A.err v) fun j hj => by
    have ne : j ≠ i := by intro eq; subst j; omega
    rw [Pi.sub_apply,show v j = 0 from ite_eq_right ne,zero_sub,neg_eq_zero]
    by_cases r : j ∈ Set.range A.keep
    · obtain ⟨l,rfl⟩ := r
      rw [A.at_keep]
      apply A.local_zero
      intro k hk
      exact ite_eq_right (by intro eq; subst k; exact (not_lt.mpr (le_trans hi hk)) hj)
    exact A.off _ _ r
  have e := congrFun (sub_eq_zero.mp z) i
  rw [A.off _ _ out] at e
  simp [v] at e

variable {S U : Submodule F (Grid m p d → F)}

def relevant (C : ℕ) (H : Presentation S U q) := need C q
  (finrank F H.X + finrank F H.Y + finrank F H.Z) (pair (finrank F H.X) (finrank F H.Y) (finrank F H.Z))

theorem portion_price (hq : 0 < q) (H : Presentation S U q)
    (A : AxisCut H.X) (B : AxisCut H.Y) (D : AxisCut H.Z)
    (ha : initial H.X) (hb : initial H.Y) (hd : initial H.Z) (i : Index q) (hi : i ∈ relevant C H) :
    let E := cells C q m p d i
    (slabs A B D E).card + (H.d * (E.image fun t => t.2.2).card +
      (H.h₁ * (E.image fun t => t.2.1).card + (H.h₂ * (E.image Prod.fst).card + H.g))) ≤ price C q i := by
  let E := cells C q m p d i
  have budget := H.budget
  have sub : slabs A B D E ⊆ E := filter_subset _ _
  apply Nat.add_le_add
  · split
    · rename_i hr
      exact (card_le_card sub).trans (early i hr)
    rename_i hr
    rcases hi with small|⟨sum,w⟩
    · contradiction
    by_cases hl : 0 < side C q (i.1.val-1)
    · apply le_trans _ (Nat.mul_le_mul_left q (raw_rate hl sum w))
      apply positive (by omega) (by omega) _ sub
      intro u hu e
      obtain ⟨x,hx⟩ := keep_after A ha u.1 e.1
      obtain ⟨y,hy⟩ := keep_after B hb u.2.1 e.2.1
      obtain ⟨z,hz⟩ := keep_after D hd u.2.2 e.2.2
      exact (mem_filter.mp hu).2 ⟨(x,y,z),Prod.ext hx (Prod.ext hy hz)⟩
    have empty : E = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro u hu
      rw [mem_cells,holds,ite_eq_right (by omega)] at hu
      rcases hu with h|h|h <;> have := h.2.2.1 <;> omega
    exact (card_le_card sub).trans (by rw [empty,card_empty]; omega)
  · have x := projection (i := i) (C := C) (m := m) (p := p) (d := d) Prod.fst
      (fun _ h => (cell_levels h).1)
    have y := projection (i := i) (C := C) (m := m) (p := p) (d := d) (fun t => t.2.1)
      (fun _ h => (cell_levels h).2.1)
    have z := projection (i := i) (C := C) (m := m) (p := p) (d := d) (fun t => t.2.2)
      (fun _ h => (cell_levels h).2.2)
    apply (Nat.add_le_add (Nat.mul_le_mul_left H.d z) (Nat.add_le_add (Nat.mul_le_mul_left H.h₁ y)
      (Nat.add_le_add (Nat.mul_le_mul_left H.h₂ x) (Nat.le_mul_of_pos_right H.g
        (show 0 < 3*q by omega))))).trans
    rw [← Nat.add_mul,← Nat.add_mul,← Nat.add_mul,show 3*q^2 = q*(3*q) by ring]
    exact Nat.mul_le_mul_right _ (by omega)

#check portion_price
#print axioms portion_price
end SliceCore.Block.Band.Geometry
