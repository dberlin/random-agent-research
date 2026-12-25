module

public import CliqueGeneric
public import NormalProbe

@[expose] public section
noncomputable section
namespace SliceCore.Block.JointKernel.Clique
open Finset Finset.Colex Module Submodule
open scoped FinsetFamily
variable {k : Type} [Field k] {n t : ℕ}

abbrev Level (n t : ℕ) := ↥((univ : Finset (Fin n)).powersetCard t)

theorem level_card (s : Level n t) : #s.val = t := (mem_powersetCard.mp s.property).2

theorem level_size (n t : ℕ) : Fintype.card (Level n t) = n.choose t := by
  simp [Level]

def slot (s : Level n t) := s.val.orderEmbOfFin (level_card s)

theorem slot_mem (s : Level n t) (i : Fin t) : slot s i ∈ s.val := orderEmbOfFin_mem _ _ _

theorem slot_onto (s : Level n t) {j : Fin n} (hj : j ∈ s.val) : ∃ i, slot s i = j := by
  change j ∈ Set.range (slot s)
  rwa [slot,range_orderEmbOfFin]

def face (s : Level n (t+1)) (i : Fin (t+1)) : Level n t :=
  ⟨s.val.erase (slot s i), mem_powersetCard.mpr ⟨subset_univ _, by
    rw [card_erase_of_mem (slot_mem _ _), level_card]; rfl⟩⟩

theorem slot_face (s : Level n (t+1)) (i : Fin (t+1)) (l : Fin t) :
    slot (face s i) l = slot s (i.succAbove l) := by
  have e := orderEmbOfFin_unique (level_card (face s i)) (f := slot s ∘ i.succAbove)
    (fun a => mem_erase.mpr ⟨(slot s).injective.ne (Fin.succAbove_ne _ _), slot_mem _ _⟩)
    ((slot s).strictMono.comp (Fin.strictMono_succAbove i))
  exact congrFun e.symm l

/-- Exterior multiplication by the `j`th coordinate vector, in ordered subset bases. -/
def wedge (k : Type) [Field k] (n t : ℕ) (j : Fin n) : Matrix (Level n (t+1)) (Level n t) k :=
  Matrix.of fun s a => ∑ i : Fin (t+1),
    if j = slot s i then (if a = face s i then (-1 : k)^i.val else 0) else 0

theorem wedge_at (v : Level n t → k) (s : Level n (t+1)) (i : Fin (t+1)) :
    (wedge k n t (slot s i)).mulVecLin v s = (-1 : k)^i.val * v (face s i) := by
  simp [wedge, Matrix.mulVec, dotProduct, ite_mul]

private theorem wedge_off (v : Level n t → k) (s : Level n (t+1)) {j : Fin n} (hj : j ∉ s.val) :
    (wedge k n t j).mulVecLin v s = 0 := by
  have ne (i) : j ≠ slot s i := ne_of_mem_of_not_mem (slot_mem s i) hj |>.symm
  simp [wedge, Matrix.mulVec, dotProduct, ne]

private theorem neighbor (a : Level n t) {j : Fin n} (hj : j ∉ a.val) :
    ∃ (s : Level n (t+1)) (i : Fin (t+1)), s.val = insert j a.val ∧ slot s i = j ∧ face s i = a := by
  let s : Level n (t+1) := ⟨insert j a.val, mem_powersetCard.mpr
    ⟨subset_univ _, by rw [card_insert_of_notMem hj, level_card]⟩⟩
  obtain ⟨i,hi⟩ := slot_onto s (j := j) (mem_insert_self _ _)
  refine ⟨s,i,rfl,hi,Subtype.ext ?_⟩
  change s.val.erase (slot s i) = a.val
  rw [hi]
  exact erase_insert hj

theorem wedge_joint (ht : t < n) (v : Level n t → k)
    (zero : ∀ j, (wedge k n t j).mulVecLin v = 0) : v = 0 := by
  funext a
  obtain ⟨j,_,hj⟩ := exists_mem_notMem_of_card_lt_card
    (show #a.val < #(univ : Finset (Fin n)) by simpa [level_card] using ht)
  obtain ⟨s,i,_,_,eq⟩ := neighbor a hj
  have h := wedge_at v s i
  rw [zero,Pi.zero_apply,eq] at h
  exact (mul_eq_zero.mp h.symm).resolve_left (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))

private theorem middle_shadow {A : Finset (Finset (Fin (2*t+1)))}
    (a : Set.Sized t (A : Set (Finset (Fin (2*t+1))))) : #A ≤ #(∂⁺ A) := by
  have sized : Set.Sized (t+1) (A.compls : Set (Finset (Fin (2*t+1)))) := by
    intro x hx
    have e := a (mem_compls.mp hx)
    rw [card_compl,Fintype.card_fin] at e
    have b := card_le_univ x
    rw [Fintype.card_fin] at b
    omega
  have le := local_lubell_yamamoto_meshalkin_inequality_mul sized
  rw [shadow_compls, card_compls, card_compls, Fintype.card_fin, show 2*t+1-(t+1) = t by omega] at le
  exact Nat.le_of_mul_le_mul_right le (Nat.succ_pos _)

private abbrev levelOrder (n t : ℕ) : LinearOrder (Level n t) :=
  LinearOrder.lift' (fun s => toColex s.val) (toColex.injective.comp Subtype.val_injective)

/-- Every upper neighbor of a leading set is a leading output set. The
regular incidence of the two middle levels then gives zero price. -/
theorem wedge_price (k : Type) [Field k] (t e : ℕ) :
    Price (fun j => (wedge k (2*t+1) t j).mulVecLin) e := by
  intro U B sub
  let n := 2*t+1
  let _ := levelOrder n t
  let _ := levelOrder n (t+1)
  let p : Level n t → Dual k (Level n t → k) := LinearMap.proj
  let q : Level n (t+1) → Dual k (Level n (t+1) → k) := LinearMap.proj
  let A := (probePivots p U).image Subtype.val
  let C := (probePivots q B).image Subtype.val
  have da : finrank k U = #A := by
    rw [(LinearEquiv.ofBijective _ (pivotRestriction_bijective p (fun _ _ h => h) U)).finrank_eq,
      finrank_pi, Fintype.card_coe, show #A = _ from card_image_of_injective _ Subtype.val_injective]
  have dc : finrank k B = #C := by
    rw [(LinearEquiv.ofBijective _ (pivotRestriction_bijective q (fun _ _ h => h) B)).finrank_eq,
      finrank_pi, Fintype.card_coe, show #C = _ from card_image_of_injective _ Subtype.val_injective]
  have sized : Set.Sized t (A : Set (Finset (Fin n))) := by
    intro x hx
    obtain ⟨a,_,rfl⟩ := mem_image.mp hx
    exact level_card a
  have inc : ∂⁺ A ⊆ C := by
    intro x hx
    obtain ⟨u,hu,j,hj,rfl⟩ := mem_upShadow_iff.mp hx
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hu
    obtain ⟨s,i,eq,_,fa⟩ := neighbor a hj
    obtain ⟨v,nz,first⟩ := mem_probePivots.mp ha
    refine mem_image.mpr ⟨s,mem_probePivots.mpr
      ⟨⟨_,sub (slot s i) ⟨v.val,v.property,rfl⟩⟩,?_,?_⟩,eq⟩
    · change (wedge k n t (slot s i)).mulVecLin v.val s ≠ 0
      rw [wedge_at,fa]
      exact mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) nz
    intro w hw
    change (wedge k n t (slot s i)).mulVecLin v.val w = 0
    by_cases mem : slot s i ∈ w.val
    · obtain ⟨l,hl⟩ := slot_onto w mem
      have lt : toColex (face w l).val < toColex (face s i).val := by
        change toColex (w.val.erase (slot w l)) < toColex (s.val.erase (slot s i))
        rw [hl, ← sdiff_singleton_eq_erase, ← sdiff_singleton_eq_erase]
        exact (toColex_sdiff_lt_toColex_sdiff (singleton_subset_iff.mpr mem)
          (singleton_subset_iff.mpr (slot_mem s i))).mpr hw
      rw [fa] at lt
      rw [← hl, wedge_at, show v.val (face w l) = 0 from first _ lt, mul_zero]
    exact wedge_off _ _ mem
  rw [da, dc]
  exact ((middle_shadow sized).trans (card_le_card inc)).trans (Nat.le_add_right _ _)

#check level_card
#print axioms level_card
#check level_size
#print axioms level_size
#check slot_mem
#print axioms slot_mem
#check slot_onto
#print axioms slot_onto
#check slot_face
#print axioms slot_face
#check wedge_at
#print axioms wedge_at
#check wedge_joint
#print axioms wedge_joint
#check wedge_price
#print axioms wedge_price
end SliceCore.Block.JointKernel.Clique
