module

public import Thm12_Budget
public import Thm6S_Main
public import CubeCount

set_option autoImplicit false
@[expose] public section
namespace SelectiveLookup.Thm12
open Finset
open Thm6 (Probe cube)
open scoped Classical
noncomputable section

variable {b B : ℕ}

/-- Only full predictions are charged; every domain is allowed. -/
def Predicts (C : Circuit b B 5) (free : Finset (Fin B × Fin b)) (pin : Fin B → Word b)
    (h : ℕ) (P : Finset ((Fin B → Word b) → Bool)) (δ : ℝ) (Y : Word b → Bool) : Prop :=
  Selects C free pin h (univ ×ˢ P) δ Y

def functionsAt (C : Circuit b B 5) (j i : ℕ) :=
  univ.image fun Y : Word b → Bool => fun x => C.vals (Y, x) 5 j i

def paid (C : Circuit b B 5) (j i : ℕ) :=
  if j < 4 ∧ 0 < (C.upper j i).pins.length then functionsAt C j i else ∅

/-- The two constant functions cover all zero-arity gates, regardless of width. -/
def signedConditions (C : Circuit b B 5) : Finset (((Fin B → Word b) → Bool) × Bool) :=
  ((univ.image fun v : Bool => fun _ : Fin B → Word b => v) ∪
    ((range (C.width 0)).biUnion (functionsAt C 0) ∪
      (Icc 1 4).biUnion fun j => (range (C.width j)).biUnion (paid C j))) ×ˢ univ

set_option maxHeartbeats 800000 in
lemma signedConditions_card (C : Circuit b B 5) (hs : Shape C) (ht : TwoFunctions C) :
    (signedConditions C).card ≤ 4 * (1 + totalWires C) := by
  have hf (j i : ℕ) (hj : j < 4) (hi : i < C.width j) : (functionsAt C j i).card ≤ 2 := by
    obtain ⟨f,g,h⟩ := ht j hj i hi
    have sub : functionsAt C j i ⊆ {f,g} := by
      intro u hu
      obtain ⟨Y,-,rfl⟩ := mem_image.mp hu
      simpa only [mem_insert,mem_singleton] using h Y
    exact (card_le_card sub).trans card_le_two
  have h0 : ((range (C.width 0)).biUnion (functionsAt C 0)).card ≤
      (∑ i ∈ range (C.width 0), (C.bottom i).lits.length) * 2 := by
    rw [sum_mul]
    refine card_biUnion_le.trans (sum_le_sum fun i hi => ?_)
    rw [hs.literal i (mem_range.mp hi),one_mul]
    exact hf _ _ (by decide) (mem_range.mp hi)
  have h1 : ((Icc 1 4).biUnion fun j => (range (C.width j)).biUnion (paid C j)).card ≤
      (∑ j ∈ Icc 1 4, ∑ i ∈ range (C.width j), (C.upper j i).pins.length) * 2 := by
    rw [sum_mul]
    refine card_biUnion_le.trans (sum_le_sum fun j _ => ?_)
    rw [sum_mul]
    refine card_biUnion_le.trans (sum_le_sum fun i hi => ?_)
    unfold paid
    split
    · next h => have := hf j i h.1 (mem_range.mp hi); omega
    · simp
  unfold signedConditions totalWires
  rw [card_product,card_univ,Fintype.card_bool]
  have hc : (univ.image fun v : Bool => fun _ : Fin B → Word b => v).card ≤ 2 :=
    card_image_le.trans (by simp)
  exact (Nat.mul_le_mul_right 2 (card_union_le _ _)).trans
    ((Nat.mul_le_mul_right 2 (Nat.add_le_add hc ((card_union_le _ _).trans
      (Nat.add_le_add h0 h1)))).trans (by omega))

private lemma zero_constant (C : Circuit b B 5) (hs : Shape C) {j i : ℕ}
    (hj : j < 4) (hz : j ≠ 0) (hi : i < C.width j) (hp : ¬0 < (C.upper j i).pins.length)
    (x y : LookupInput b B) : C.vals x 5 j i = C.vals y 5 j i := by
  refine (CubeCount.vals_gate C hs.wf x (by omega) (by omega) hi).trans
    (Eq.trans ?_ (CubeCount.vals_gate C hs.wf y (by omega) (by omega) hi).symm)
  apply congrArg (C.upper j i).rule.val
  funext k
  have := k.isLt
  omega

set_option maxHeartbeats 800000 in
private lemma signed_mem (C : Circuit b B 5) (hs : Shape C) (Y : Word b → Bool)
    (p : Probe) (hj : p.1 < 4) (hi : p.2.1 < C.width p.1) :
    ((fun x => C.vals (Y,x) 5 p.1 p.2.1),p.2.2) ∈ signedConditions C := by
  obtain ⟨j,i,v⟩ := p
  change j < 4 at hj
  change i < C.width j at hi
  refine mem_product.mpr ⟨?_,mem_univ _⟩
  have hf : (fun x => C.vals (Y,x) 5 j i) ∈ functionsAt C j i :=
    mem_image.mpr ⟨Y,mem_univ _,rfl⟩
  by_cases hz : j = 0
  · subst j
    exact mem_union_right _ (mem_union_left _ (mem_biUnion.mpr ⟨i,mem_range.mpr hi,hf⟩))
  by_cases hp : 0 < (C.upper j i).pins.length
  · exact mem_union_right _ (mem_union_right _ (mem_biUnion.mpr ⟨j,mem_Icc.mpr (by omega),
      mem_biUnion.mpr ⟨i,mem_range.mpr hi,by simpa [paid,hj,hp] using hf⟩⟩))
  refine mem_union_left _ (mem_image.mpr ⟨C.vals (Y,fun _ _ => false) 5 j i,mem_univ _,?_⟩)
  funext x
  exact zero_constant C hs hj hz hi hp (Y,fun _ _ => false) (Y,x)

/-- Intersections indexed by unordered sets, not transcripts. -/
def fullDomains (C : Circuit b B 5) (free : Finset (Fin B × Fin b))
    (pin : Fin B → Word b) (h : ℕ) :=
  ((signedConditions C).powerset.filter fun s => s.card ≤ h).image fun s =>
    (cube free pin).filter fun x => ∀ q ∈ s, q.1 x = q.2

lemma fullDomains_bound (C : Circuit b B 5) (free : Finset (Fin B × Fin b))
    (pin : Fin B → Word b) (h : ℕ) {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1) :
    ((fullDomains C free pin h).card : ℝ) ≤
      (1/t)^h * Real.exp ((signedConditions C).card * t) :=
  (Nat.cast_le.mpr card_image_le).trans (Thm6S.card_small_le _ h t ht ht')

lemma predicts_count (C : Circuit b B 5) (hs : Shape C) (free : Finset (Fin B × Fin b))
    (pin : Fin B → Word b) (h : ℕ) (P : Finset ((Fin B → Word b) → Bool)) (δ : ℝ) :
    (univ.filter fun Y => Predicts C free pin h P δ Y).card ≤
      (univ.filter fun Y => Selects C free pin h (fullDomains C free pin h ×ˢ P) δ Y).card := by
  refine card_le_card fun Y hY => mem_filter.mpr ⟨mem_univ _,?_⟩
  obtain ⟨T,hv,hd,hl,ha⟩ := (mem_filter.mp hY).2
  refine ⟨T,hv,hd,fun p hp hn => mem_product.mpr ⟨?_,(mem_product.mp (hl p hp hn)).2⟩,ha⟩
  obtain ⟨hlen,hval⟩ := leaves_spec C.width T hv p hp
  let sign := fun q : Probe => ((fun x => C.vals (Y,x) 5 q.1 q.2.1),q.2.2)
  let S := p.1.toFinset.image sign
  refine mem_image.mpr ⟨S,mem_filter.mpr ⟨mem_powerset.mpr ?_,
    card_image_le.trans (p.1.toFinset_card_le.trans (hlen.trans hd))⟩,?_⟩
  · intro u hu
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hu
    obtain ⟨hj,hi⟩ := hval q (List.mem_toFinset.mp hq)
    exact signed_mem C hs Y q hj hi
  · ext x
    simp only [S,pathDomain,mem_filter,forall_mem_image,List.mem_toFinset,sign]

#print axioms signedConditions_card
#print axioms predicts_count
#print axioms fullDomains_bound
end
end SelectiveLookup.Thm12
