module

public import MonomialCover
public import Guards

@[expose] public section
noncomputable section
namespace SliceCore.Block.Rectangular.MonomialCover.Example
open Classical Finset Guard

variable {r t p : ℕ} {J F : Type} [Field F]

abbrev Link (r t p : ℕ) := {z : Atom r t p × Atom r t p // Pair z.1 z.2}
abbrev Label (r t p : ℕ) := Tuple r t ⊕ Link r t p ⊕ Fin p

def Alphabet (J : Type) (r t p : ℕ) : Option (Fin r) → Type
  | none => J × Label r t p
  | some _ => Atom r t p ⊕ Link r t p

instance [Fintype J] (i : Option (Fin r)) : Fintype (Alphabet J r t p i) := by
  cases i <;> unfold Alphabet <;> infer_instance

/-- The two guard lists go on different other input axes. -/
def site (hr : 3 ≤ r) : Atom r t p → Fin r
  | .x i _ => i
  | .a i _ => other (by omega) i
  | .b i _ => if i.val = 2 then ⟨1,by omega⟩ else ⟨2,by omega⟩
  | .pad _ => ⟨0,by omega⟩

def vertex (hr : 3 ≤ r) : Label r t p → Fin r → Atom r t p ⊕ Link r t p
  | .inl e, i => .inl (.x i (e i))
  | .inr (.inl z), i => if i = site hr z.val.1 then .inl z.val.1 else
      if i = site hr z.val.2 then .inl z.val.2 else .inr z
  | .inr (.inr k), _ => .inl (.pad k)

def row (hr : 3 ≤ r) (z : J × Label r t p) : ∀ i, Alphabet J r t p i
  | none => z
  | some i => vertex hr z.2 i

abbrev Vert (J : Type) (r t p : ℕ) := Σ i, Alphabet J r t p i

def charge : Vert J r t p → V r t p
  | ⟨none, _⟩ => .inr (fun _ => none, Fin.last r)
  | ⟨some _, .inl u⟩ => .inl u
  | ⟨some _, .inr z⟩ => .inl z.val.1

def place (J : Type) (hr : 3 ≤ r) (e : Tuple r t) : V r t p → Vert J r t p
  | .inl u => ⟨some (site hr u), Sum.inl u⟩
  | .inr _ => ⟨some ⟨0,by omega⟩, vertex hr (.inl e) ⟨0,by omega⟩⟩

private theorem distinct (hr : 3 ≤ r) {u v : Atom r t p} (h : Pair u v) :
    site hr u ≠ site hr v := by
  cases h with
  | xa i j => exact (other_ne (by omega) i).symm
  | ab | xb =>
    intro eq
    have val := congrArg Fin.val eq
    simp only [site, other] at val
    split_ifs at val <;> simp only at val <;> omega

/-- Output copies share their input points. A private guard filler can
always be charged to the first endpoint of its own link. -/
theorem price (hr : 3 ≤ r) (ht : 1 ≤ t) {w : J × Label r t p → F}
    (active : ∃ j, ∀ l, w (j,l) ≠ 0) {S : Finset (Vert J r t p)}
    (h : Covers (A := Alphabet J r t p) none (row hr) w S) :
    r * (2*t-1) + 1 + p ≤ S.card := by
  obtain ⟨j,hj⟩ := active
  let D := S.image charge
  have hit (l : Label r t p) :
      ∃ i : Fin r, charge (J := J) ⟨some i, vertex hr l i⟩ ∈ D := by
    obtain ⟨a,ha⟩ := h.2 (j,l) (hj l)
    cases a with
    | none => exact (h.1 _ ha rfl).elim
    | some i => exact ⟨i, mem_image_of_mem charge ha⟩
  have costs : Costs D := by
    constructor
    · intro e
      obtain ⟨i,hi⟩ := hit (.inl e)
      exact Or.inl ⟨i,hi⟩
    · intro u v huv
      obtain ⟨i,hi⟩ := hit (.inr (.inl ⟨(u,v),huv⟩))
      simp only [vertex] at hi
      split at hi
      · exact Or.inl hi
      split at hi
      · exact Or.inr hi
      · exact Or.inl hi
    · intro k
      obtain ⟨i,hi⟩ := hit (.inr (.inr k))
      exact hi
  exact (costs.lower ht).trans card_image_le

def near (J : Type) (hr : 3 ≤ r) (e : Tuple r t) (p : ℕ) : Finset (Vert J r t p) :=
  ((plan e).erase (W e)).image (place J hr e)

theorem near_size (J : Type) (hr : 3 ≤ r) (ht : 1 ≤ t) (e : Tuple r t) (p : ℕ) :
    (near J hr e p).card + 1 ≤ r * (2*t-1) + 1 + p := by
  apply le_trans (Nat.add_le_add_right card_image_le 1)
  rw [card_erase_add_one (plan_w e)]
  exact plan_bound e ht

theorem inputs (J : Type) (hr : 3 ≤ r) (e : Tuple r t) (S : Finset (V r t p)) :
    ∀ v ∈ S.image (place J hr e), v.1 ≠ none := by
  intro v hv
  obtain ⟨u,_,rfl⟩ := mem_image.mp hv
  cases u <;> simp [place]

/-- Removing the payment for `e` leaves a cover of all other rows, in
every copy. The guard pairs use distinct actual input axes. -/
theorem critical_cover (J : Type) (hr : 3 ≤ r) (e : Tuple r t)
    (l : Label r t p) (ne : l ≠ .inl e) :
    ∃ i : Fin r, (⟨some i, vertex hr l i⟩ : Vert J r t p) ∈ near J hr e p := by
  have pay (u : Atom r t p) (hu : Sum.inl u ∈ plan e) :
      (⟨some (site hr u), Sum.inl u⟩ : Vert J r t p) ∈ near J hr e p :=
    mem_image_of_mem (place J hr e) (mem_erase.mpr ⟨by simp [W],hu⟩)
  rcases l with f | z | k
  · obtain ⟨i,hi⟩ := Function.ne_iff.mp (show f ≠ e from fun h => ne (congrArg Sum.inl h))
    exact ⟨i,pay (.x i (f i)) ((plan_x e i _).mpr hi)⟩
  · rcases (plan_costs (p := p) e).pair z.property with hu | hv
    · refine ⟨site hr z.val.1, ?_⟩
      rw [vertex, ite_eq_left rfl]
      exact pay _ hu
    · refine ⟨site hr z.val.2, ?_⟩
      rw [vertex, ite_eq_right (distinct hr z.property).symm, ite_eq_left rfl]
      exact pay _ hv
  · exact ⟨site hr (.pad (r := r) (n := t) k), pay (.pad k) ((plan_costs e).pad k)⟩

theorem full_cover (hr : 3 ≤ r) (e : Tuple r t) (w : J × Label r t p → F) :
    Covers (A := Alphabet J r t p) none (row hr) w ((plan e).image (place J hr e)) := by
  refine ⟨inputs J hr e _, ?_⟩
  rintro ⟨j,l⟩ _
  by_cases h : l = .inl e
  · subst l
    exact ⟨some ⟨0,by omega⟩, mem_image_of_mem (place J hr e) (plan_w e)⟩
  obtain ⟨i,hi⟩ := critical_cover J hr e l h
  exact ⟨some i, image_mono (place J hr e) (erase_subset _ _) hi⟩

#check price
#print axioms price
#check full_cover
#print axioms full_cover
#check critical_cover
#print axioms critical_cover
end SliceCore.Block.Rectangular.MonomialCover.Example
