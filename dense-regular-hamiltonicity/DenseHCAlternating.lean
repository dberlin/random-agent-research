module

public import DenseHCEnergy
public import DenseHCTypeCycle

@[expose] public section

namespace DenseHC.Factor.Approx
open Finset
open scoped Classical

variable {V : Type}

/-- Directed discrepancies between a tentative matrix and an exact factor. -/
def direction (A R : DGraph V) : DGraph (V ⊕ V)
  | .inl i, .inr j => A i j ∧ ¬ R i j
  | .inr j, .inl i => R i j ∧ ¬ A i j
  | _,_ => False

variable {A R G : DGraph V} {d : ℕ}

namespace Exchange
variable (c : TypeCycle (direction A R))

def up (i j : V) := (Sum.inl i,Sum.inr j) ∈ c.types
def down (i j : V) := (Sum.inr j,Sum.inl i) ∈ c.types

def update (i j : V) := (R i j ∧ ¬ down c i j) ∨ up c i j

theorem up_edge {i j : V} (e : up c i j) : A i j ∧ ¬ R i j := c.types_edge e

theorem down_edge {i j : V} (e : down c i j) : R i j ∧ ¬ A i j := c.types_edge e

theorem actual (ha : Contains G A) (hr : Contains G R) : Contains G (update c) := by
  intro i j he
  exact he.elim (fun h => hr i j h.1) (fun h => ha i j (up_edge c h).1)

theorem delta (i j : V) : ind (update c i j) = ind (R i j) + ind (up c i j) - ind (down c i j) := by
  by_cases e : up c i j
  · have ne := (up_edge c e).2
    have no : ¬ down c i j := fun h => ne (down_edge c h).1
    simp [update,ind,e,ne,no]
  by_cases b : down c i j
  · simp [update,ind,e,b,(down_edge c b).1]
  · simp [update,ind,e,b]

private theorem mem_types {I : Type} {H : DGraph I} (t : TypeCycle H) {x y : I} :
    (x,y) ∈ t.types ↔ ∃ a : t.labels, (a.val,(t.next a).val) = (x,y) := by
  simp only [TypeCycle.types,mem_image,mem_univ,true_and]

theorem outgoing (x : V ⊕ V) : ∀ y, (x,y) ∈ c.types → x ∈ c.labels ∧
    ∀ z, (x,z) ∈ c.types → z = y := by
  intro y he
  obtain ⟨a,eq⟩ := (mem_types c).mp he
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
  refine ⟨a.2,?_⟩
  intro z hz
  obtain ⟨b,eq⟩ := (mem_types c).mp hz
  have ab : b = a := Subtype.ext (congrArg Prod.fst eq)
  subst b
  exact (congrArg Prod.snd eq).symm

theorem incoming (x : V ⊕ V) : ∀ y, (y,x) ∈ c.types → x ∈ c.labels ∧
    ∀ z, (z,x) ∈ c.types → z = y := by
  intro y he
  obtain ⟨a,eq⟩ := (mem_types c).mp he
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
  refine ⟨(c.next a).2,?_⟩
  intro z hz
  obtain ⟨b,eq⟩ := (mem_types c).mp hz
  have ab : b = a := c.next.injective (Subtype.ext (congrArg Prod.snd eq))
  subst b
  exact (congrArg Prod.fst eq).symm

theorem out_exists {x : V ⊕ V} (hx : x ∈ c.labels) : ∃ y, (x,y) ∈ c.types :=
  ⟨_,(mem_types c).mpr ⟨⟨x,hx⟩,rfl⟩⟩

theorem in_exists {x : V ⊕ V} (hx : x ∈ c.labels) : ∃ y, (y,x) ∈ c.types := by
  let a : c.labels := ⟨x,hx⟩
  refine ⟨(c.next.symm a).val,(mem_types c).mpr ⟨c.next.symm a,?_⟩⟩
  rw [c.next.apply_symm_apply]

variable [Fintype V]

theorem singleton_count {X : V → Prop} {P : Prop} (sub : ∀ i, X i → P)
    (witness : P → ∃ i, X i) (single : ∀ i j, X i → X j → i = j) :
    ∑ i, ind (X i) = ind P := by
  by_cases h : P
  · obtain ⟨i,hi⟩ := witness h
    rw [sum_eq_single i]
    · simp [ind,hi,h]
    · intro j _ ne
      simp [ind,show ¬ X j from fun e => ne (single j i e hi)]
    · simp
  · have no : ∀ i, ¬ X i := fun i hi => h (sub i hi)
    simp [ind,no,h]

theorem row_balance (i : V) : (∑ j, ind (up c i j)) = ∑ j, ind (down c i j) := by
  apply Eq.trans (b := ind (Sum.inl i ∈ c.labels))
  · apply singleton_count (fun j e => (outgoing c _ _ e).1) _
      (fun j k ej ek => Sum.inr.inj ((outgoing c _ _ ek).2 _ ej))
    intro hi
    obtain ⟨x|x,hx⟩ := out_exists c hi
    · exact False.elim (c.types_edge hx)
    · exact ⟨x,hx⟩
  · symm
    apply singleton_count (fun j e => (incoming c _ _ e).1) _
      (fun j k ej ek => Sum.inr.inj ((incoming c _ _ ek).2 _ ej))
    intro hi
    obtain ⟨x|x,hx⟩ := in_exists c hi
    · exact False.elim (c.types_edge hx)
    · exact ⟨x,hx⟩

theorem col_balance (j : V) : (∑ i, ind (up c i j)) = ∑ i, ind (down c i j) := by
  apply Eq.trans (b := ind (Sum.inr j ∈ c.labels))
  · apply singleton_count (fun i e => (incoming c _ _ e).1) _
      (fun i k ei ek => Sum.inl.inj ((incoming c _ _ ek).2 _ ei))
    intro hj
    obtain ⟨x|x,hx⟩ := in_exists c hj
    · exact ⟨x,hx⟩
    · exact False.elim (c.types_edge hx)
  · symm
    apply singleton_count (fun i e => (outgoing c _ _ e).1) _
      (fun i k ei ek => Sum.inl.inj ((outgoing c _ _ ek).2 _ ei))
    intro hj
    obtain ⟨x|x,hx⟩ := out_exists c hj
    · exact ⟨x,hx⟩
    · exact False.elim (c.types_edge hx)

theorem regular (reg : Regular R d) : Regular (update c) d := by
  intro i
  constructor
  · have eq : size (update c i) = size (R i) := by
      simp_rw [size_sum,delta,sum_sub_distrib,sum_add_distrib,row_balance]
      ring
    exact (Nat.cast_injective (R := ℝ) eq).trans (reg i).1
  · have eq : size (fun j => update c j i) = size (fun j => R j i) := by
      simp_rw [size_sum,delta,sum_sub_distrib,sum_add_distrib,col_balance]
      ring
    exact (Nat.cast_injective (R := ℝ) eq).trans (reg i).2

theorem closer : distance A (update c) < distance A R := by
  let bad := fun F : DGraph V => univ.filter (fun e : V × V => ¬ (A e.1 e.2 ↔ F e.1 e.2))
  have strict : bad (update c) ⊂ bad R := by
    constructor
    · rintro ⟨i,j⟩ h
      refine mem_filter.mpr ⟨mem_univ _,?_⟩
      intro same
      have u : ¬ up c i j := fun e => (up_edge c e).2 (same.mp (up_edge c e).1)
      have b : ¬ down c i j := fun e => (down_edge c e).2 (same.mpr (down_edge c e).1)
      apply (mem_filter.mp h).2
      change A i j ↔ update c i j
      simpa only [update,u,b,not_false_eq_true,and_true,or_false] using same
    · intro back
      obtain ⟨⟨i|i,j|j⟩,e⟩ := c.types_nonempty
      · exact c.types_edge e
      · obtain ⟨a,r⟩ := up_edge c e
        have mem : (i,j) ∈ bad R := mem_filter.mpr ⟨mem_univ _,fun h => r (h.mp a)⟩
        exact (mem_filter.mp (back mem)).2 (iff_of_true a (Or.inr e))
      · obtain ⟨r,a⟩ := down_edge c e
        have mem : (j,i) ∈ bad R := mem_filter.mpr ⟨mem_univ _,fun h => a (h.mpr r)⟩
        have no : ¬ update c j i := fun h => h.elim (fun x => x.2 e) (fun x => a (up_edge c x).1)
        exact (mem_filter.mp (back mem)).2 (iff_of_false a no)
      · exact c.types_edge e
  unfold distance
  rw [entries_pair,entries_pair,size_nat,size_nat,Nat.card_eq_fintype_card,
    Nat.card_eq_fintype_card,Fintype.card_subtype,Fintype.card_subtype]
  exact Nat.cast_lt.mpr (card_lt_card strict)

end Exchange

/-- Closeness is minimized over all factors of G, not a particular witness. -/
theorem closest [Fintype V] (ha : Contains G A) (feasible : ∃ R, Contains G R ∧ Regular R d) :
    ∃ R, Contains G R ∧ Regular R d ∧ ∀ B, ¬ Live (direction A R) B := by
  let P := fun t : ℕ => ∃ R, Contains G R ∧ Regular R d ∧ distance A R = t
  have ne : ∃ t, P t := by
    obtain ⟨R,sub,reg⟩ := feasible
    have ex : ∃ t : ℕ, distance A R = t := by
      unfold distance; rw [entries_pair]; exact ⟨_,size_nat _⟩
    obtain ⟨t,ht⟩ := ex
    exact ⟨t,R,sub,reg,ht⟩
  obtain ⟨R,sub,reg,eq⟩ := Nat.find_spec ne
  refine ⟨R,sub,reg,?_⟩
  intro B live
  obtain ⟨c⟩ := live.cycle
  have le : ∀ t, distance A (Exchange.update c) = (t : ℕ) → Nat.find ne ≤ t := fun t h =>
    Nat.find_min' ne ⟨_,Exchange.actual c ha sub,Exchange.regular c reg,h⟩
  have lt := Exchange.closer c
  rw [eq] at lt
  have ex : ∃ t : ℕ, distance A (Exchange.update c) = t := by
    unfold distance; rw [entries_pair]; exact ⟨_,size_nat _⟩
  obtain ⟨t,ht⟩ := ex
  exact (not_lt_of_ge (Nat.cast_le.mpr (le t ht))) (ht.symm.trans_lt lt)

end DenseHC.Factor.Approx
