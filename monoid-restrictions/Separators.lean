module

public import ImageLoops
public import Mathlib.Data.Fintype.EquivFin

@[expose] public section
namespace MonoidRestrictions.Separators
open Finset ImageLoops

variable {M : Type} [Monoid M] [Fintype M] [DecidableEq M]

/-- Principal left ideal: the full image under right multiplication. -/
def im (a : M) : Finset M := univ.image (· * a)

def rank (a : M) := (im a).card

theorem advance (a b : M) : (im a).image (· * b) = im (a*b) := by
  simp [im, image_image, Function.comp_def, mul_assoc]

theorem inside (a b : M) : im (a*b) ⊆ im b := by
  rw [← advance]
  exact image_subset_iff.mpr fun x _ => mem_image_of_mem _ (mem_univ x)

theorem left (a b : M) : rank (a*b) ≤ rank a := by
  unfold rank
  rw [← advance]
  exact card_image_le

theorem right (a b : M) : rank (a*b) ≤ rank b := card_le_card (inside a b)

private theorem realize {a b c : M} (onto : im (a*b) = im c) (same : rank a = rank c) :
    ∃ e : ↥(im a) ≃ ↥(im c), Acts e b := by
  rw [← advance] at onto
  let f : im a → im c := fun x => ⟨x.val*b, by rw [← onto]; exact mem_image_of_mem _ x.property⟩
  have surj : Function.Surjective f := by
    intro y
    obtain ⟨x,hx,eq⟩ := mem_image.mp (show y.val ∈ (im a).image (· * b) by rw [onto]; exact y.property)
    exact ⟨⟨x,hx⟩, Subtype.ext eq⟩
  have card : Fintype.card (im a) = Fintype.card (im c) := by
    rw [Fintype.card_coe, Fintype.card_coe]; exact same
  exact ⟨Equiv.ofBijective f ((Fintype.bijective_iff_surjective_and_card f).mpr ⟨surj,card⟩),
    fun _ => rfl⟩

/-- Test the full parent separately at either value of the owner. The
    exterior multipliers may differ between tests, even for a repeated site. -/
theorem bridge (a b c u v : M) (ha : rank a ≤ rank (u*a*b*c*v))
    (hc : rank c ≤ rank (u*a*b*c*v)) : ∃ e : ↥(im a) ≃ ↥(im c), Acts e (b*c) := by
  have sub : rank (u*a*b*c*v) ≤ rank (a*(b*c)) := by
    apply (left _ _).trans
    rw [mul_assoc u a b, mul_assoc u, mul_assoc a]
    exact right _ _
  have lower := hc.trans sub
  have upper := ha.trans sub
  apply realize
  · apply eq_of_subset_of_card_le _ lower
    rw [← mul_assoc]; exact inside _ _
  · apply le_antisymm
    · apply upper.trans; rw [← mul_assoc]; exact right _ _
    · exact lower.trans (left _ _)

/-- The prefix fills the first image, and the suffix loses no information
    on the last one. -/
theorem ends (u a v : M) (h : rank a ≤ rank (u*a*v)) :
    im (u*a) = im a ∧ Set.InjOn (· * v) (im a : Set M) := by
  have full := eq_of_subset_of_card_le (inside u a) (h.trans (left _ _))
  refine ⟨full, card_image_iff.mp ?_⟩
  apply le_antisymm card_image_le
  rw [← full, advance, full]
  exact h

/-- All future images, including the lower ranks, still have the form Mx.
    Their number is at most |M|, not the size of the powerset of M. -/
def future (a : M) : Finset (Finset M) := univ.image fun b => im (a*b)

def fuel (a : M) := (future a).card

private theorem here (a : M) : im a ∈ future a := mem_image.mpr ⟨1,mem_univ _,by rw [mul_one]⟩

def Edge (a c : M) : Prop := ∃ b, im (a*b) = im c ∧ rank a = rank c

private theorem descend {a c : M} (edge : Edge a c) : future c ⊆ future a := by
  obtain ⟨b,eq,_⟩ := edge
  intro s hs
  obtain ⟨x,_,rfl⟩ := mem_image.mp hs
  exact mem_image.mpr ⟨b*x,mem_univ _,by rw [← mul_assoc, ← advance, eq, advance]⟩

theorem same_component {a c : M} (edge : Edge a c) (h : fuel a = fuel c) :
    ∃ r : ↥(im c) ≃ ↥(im a), Realized r := by
  have eq := eq_of_subset_of_card_le (descend edge) h.le
  have mem := here a
  rw [← eq] at mem
  obtain ⟨x,_,hx⟩ := mem_image.mp mem
  obtain ⟨_,_,rankEq⟩ := edge
  obtain ⟨r,hr⟩ := realize hx rankEq.symm
  exact ⟨r,x,hr⟩

def Linked : M → List M → Prop
  | _, [] => True
  | a, c :: cs => Edge a c ∧ Linked c cs

def runs : M → List M → ℕ
  | _, [] => 1
  | a, c :: cs => (if fuel a = fuel c then 0 else 1) + runs c cs

theorem run_bound {a : M} {cs : List M} (path : Linked a cs) : runs a cs ≤ Fintype.card M := by
  have bound : runs a cs ≤ fuel a := by
    induction cs generalizing a with
    | nil => exact card_pos.mpr ⟨_,here a⟩
    | cons c cs ih =>
      obtain ⟨edge,tail⟩ := path
      have le : fuel c ≤ fuel a := card_le_card (descend edge)
      have rest := ih tail
      rw [runs]; split <;> omega
  exact bound.trans (card_image_le.trans (card_univ.le))

end MonoidRestrictions.Separators
