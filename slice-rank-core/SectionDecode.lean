module

public import RigidSections
public import UniversalRow

@[expose] public section
noncomputable section
namespace SliceCore
open Classical Proxy
variable {I J F : Type} [Field F] {X : I → Type} {S : ∀ i, Finset (X i)}

namespace Proxy.Decoder
variable {V : Type} {A : Finset V}

/-- The actual linear section on the smaller alphabet; no inhabitedness
    assumption is required on the retained set. -/
def sectionMap (D : Decoder F A) : (↥A → F) →ₗ[F] (V → F) :=
  D.lift.comp ({
    toFun := fun y v => if h : v ∈ A then y ⟨v,h⟩ else 0
    map_add' := by intro y z; ext v; by_cases h : v ∈ A <;> simp [h]
    map_smul' := by intro a y; ext v; by_cases h : v ∈ A <;> simp [h] } :
      (↥A → F) →ₗ[F] (V → F))

theorem sectionMap_restrict (D : Decoder F A) (y : ↥A → F) (v : ↥A) :
    D.sectionMap y v = y v := by
  simp [sectionMap,D.section_eq _ _ v.property,v.property]

theorem sectionMap_lift (D : Decoder F A) (y : V → F) :
    D.sectionMap (fun v => y v) = D.lift y := by
  apply D.localize
  intro v hv
  simp [hv]
end Proxy.Decoder

namespace Rect
variable [Fintype I]
/-- Release the axes in the given order from a zero extension of the physical box. -/
def decode (D : ∀ i, Decoder F (S i)) (T : (∀ i, X i) → F) : List I → (∀ i, X i) → F
  | [] => keep S T
  | i :: is => fun x => (D i).sectionMap (fun v => decode D T is (Function.update x i v.val)) (x i)

/-- Agreement and the fibre identities characterize the actual decoded table.
    Any order covering the axes gives this same answer, even with repetitions. -/
theorem reconstruct (D : ∀ i, Decoder F (S i)) (T U : (∀ i, X i) → F)
    (agree : ∀ x, (∀ i, x i ∈ S i) → U x = T x)
    (fix : ∀ i x, (D i).lift (fun v => U (Function.update x i v)) (x i) = U x)
    (axes : List I) (all : ∀ i, i ∈ axes) : decode D T axes = U := by
  suffices ∀ x, (∀ i, i ∉ axes → x i ∈ S i) → decode D T axes x = U x from
    funext fun x => this x fun i h => False.elim (h (all i))
  clear all
  induction axes with
  | nil =>
    intro x hx
    have h (i) := hx i (by simp)
    simp [decode,keep,h,agree x h]
  | cons i is ih =>
    intro x hx
    have eq (v : ↥(S i)) : decode D T is (Function.update x i v.val) = U (Function.update x i v.val) := by
      apply ih
      intro j hj
      by_cases e : j = i
      · subst j; simp
      · rw [Function.update_of_ne e]
        exact hx j (by simp [e,hj])
    simp only [decode,eq]
    exact (congrFun ((D i).sectionMap_lift (fun v => U (Function.update x i v))) (x i)).trans (fix i x)
end Rect

namespace Block
/-- The original recurrence remains available when a sharper probe is chosen. -/
theorem cost_recurrence (q r : ℕ) : cost q r ≤ q ^ (r * degree r) := by
  apply (cost_le_basic q r).trans
  rw [Nat.mul_comm r, basicCost]
  split
  · exact min_le_left _ _
  · exact le_rfl

/-- Lemma 9, counting positions with independent choices of the extension,
    combination, length, and generated space at each position. -/
theorem exceptional_count [Fintype I] [Fintype J] {V : Type} [Fintype V] [Nonempty V]
    (T : J → Table I V F) (s : I) (A : Finset V) (t : ℕ)
    (bad : ∀ u ∈ A, ∃ (E : Type) (_ : Field E) (g : F →+* E) (c : J → E)
      (l : ℕ) (_ : l ≤ t) (G : System (Finset.univ.erase s) V E l),
      let U := fun x => ∑ j, c j * g (T j x)
      (∀ v, v ≠ u → rows s U v ∈ G.space) ∧ rows s U u ∉ G.space) :
    A.card ≤ Fintype.card J * cost (t+1) (Fintype.card I - 1) := by
  by_contra! large
  obtain ⟨u,hu,good⟩ := universal_row T s A t large
  obtain ⟨E,inst,g,c,l,hl,G,inside,out⟩ := bad u hu
  exact out (good E g c hl G inside)
end Block

#check Proxy.Decoder.sectionMap_restrict
#print axioms Proxy.Decoder.sectionMap_restrict
#check Proxy.Decoder.sectionMap_lift
#print axioms Proxy.Decoder.sectionMap_lift
#check Rect.reconstruct
#print axioms Rect.reconstruct
#check Block.cost_recurrence
#print axioms Block.cost_recurrence
#check Block.exceptional_count
#print axioms Block.exceptional_count
end SliceCore
