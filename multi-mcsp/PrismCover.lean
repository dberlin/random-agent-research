module

public import PrismModel

@[expose] public section
noncomputable section
namespace Multi.Prism
open Finset Classical

variable {V I : Type} (m : Marks V I) {E : Finset (Finset V)}

/-- Keep originals, and use q only when its original is missing. -/
def keep (C : Finset (Vertex V I)) : Vertex V I → Prop
  | .inl _ => True
  | .inr (i,j) => j = 1 ∧ old (m.mark i) ∉ C

def projectCover (C : Finset (Vertex V I)) := (C.filter (keep m C)).image (owner m)

theorem mem_projectCover (C : Finset (Vertex V I)) (v : V) :
    v ∈ projectCover m C ↔ old v ∈ C ∨ ∃ i, m.mark i = v ∧ new i 1 ∈ C := by
  unfold projectCover
  rw [mem_image]
  constructor
  · rintro ⟨x,hx,rfl⟩
    obtain ⟨hx,h⟩ := mem_filter.mp hx
    rcases x with v | ⟨i,j⟩
    · exact .inl hx
    · obtain ⟨rfl,_⟩ : j = 1 ∧ old (m.mark i) ∉ C := h
      exact .inr ⟨i,rfl,hx⟩
  · by_cases h : old v ∈ C
    · exact fun _ => ⟨old v,mem_filter.mpr ⟨h,trivial⟩,rfl⟩
    · rintro (hv | ⟨i,rfl,hi⟩)
      · contradiction
      · exact ⟨new i 1,mem_filter.mpr ⟨hi,show 1 = (1 : Fin 8) ∧ _ from ⟨rfl,h⟩⟩,rfl⟩

variable [Fintype I]

theorem projectCover_covers {C : Finset (Vertex V I)} (h : Cover (graph m E) C) :
    Cover E (projectCover m C) := by
  intro e he
  obtain ⟨x,hx,hC⟩ := h (rep m e) ((mem_graph m).mpr (.inl ⟨e,he,rfl⟩))
  obtain ⟨v,hv,rfl⟩ := mem_image.mp hx
  refine ⟨v,hv,(mem_projectCover m C v).mpr ?_⟩
  rcases port_cases m e v with hp | ⟨i,hi,_,hp⟩
  · exact .inl (hp ▸ hC)
  · exact .inr ⟨i,hi,hp ▸ hC⟩

def fresh (S : I → Finset (Fin 8)) : Finset (Vertex V I) :=
  univ.biUnion fun i => (S i).image (new i)

private theorem card_fresh (S : I → Finset (Fin 8)) :
    (fresh (V := V) S).card = ∑ i, (S i).card := by
  unfold fresh
  rw [card_biUnion]
  · exact sum_congr rfl fun i _ => card_image_of_injective _ (by simp [Function.Injective,new])
  · intro i _ j _ hij
    apply disjoint_left.mpr
    simp [new,hij.symm]

private theorem triangle (s : Finset (Fin 8)) {a b c : Fin 8}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (ab : a ∈ s ∨ b ∈ s) (ac : a ∈ s ∨ c ∈ s) (bc : b ∈ s ∨ c ∈ s) :
    2 ≤ (s ∩ {a,b,c}).card := by
  apply one_lt_card.mpr
  by_cases ha : a ∈ s
  · rcases bc with hb | hc
    · exact ⟨a,by simp [ha],b,by simp [hb],hab⟩
    · exact ⟨a,by simp [ha],c,by simp [hc],hac⟩
  · exact ⟨b,by simp [ab.resolve_left ha],c,by simp [ac.resolve_left ha],hbc⟩

private theorem five (s : Finset (Fin 8))
    (pq : 0 ∈ s ∨ 1 ∈ s)
    (a : 2 ∈ s ∨ 3 ∈ s) (b : 2 ∈ s ∨ 4 ∈ s) (c : 3 ∈ s ∨ 4 ∈ s)
    (d : 5 ∈ s ∨ 6 ∈ s) (e : 5 ∈ s ∨ 7 ∈ s) (f : 6 ∈ s ∨ 7 ∈ s) :
    5 ≤ s.card := by
  have h₁ := triangle s (by decide) (by decide) (by decide) a b c
  have h₂ := triangle s (by decide) (by decide) (by decide) d e f
  have h₀ : 0 < (s ∩ {0,1}).card := by
    apply card_pos.mpr
    rcases pq with h | h
    · exact ⟨0,by simp [h]⟩
    · exact ⟨1,by simp [h]⟩
  have sub : s ∩ {0,1} ∪ s ∩ {2,3,4} ∪ s ∩ {5,6,7} ⊆ s := by
    simp only [union_subset_iff]; exact ⟨⟨inter_subset_left,inter_subset_left⟩,inter_subset_left⟩
  have bound := card_le_card sub
  rw [card_union_of_disjoint (Disjoint.mono (union_subset_union inter_subset_right inter_subset_right)
    inter_subset_right (by decide)), card_union_of_disjoint (Disjoint.mono inter_subset_right
    inter_subset_right (by decide))] at bound
  omega

/-- The discarded vertices include at least five distinct positions at every mark. -/
theorem projectCover_card {C : Finset (Vertex V I)} (h : Cover (graph m E) C) :
    (projectCover m C).card + 5 * Fintype.card I ≤ C.card := by
  let R := C.filter (fun x => ¬keep m C x)
  let S (i : I) := univ.filter (fun j : Fin 8 => new i j ∈ R)
  have cost (i : I) : 5 ≤ (S i).card := by
    have edge (x y : Vertex V I) (he : {x,y} ∈ block m i) : x ∈ C ∨ y ∈ C := by
      obtain ⟨z,hz,hC⟩ := h _ ((mem_graph m).mpr (.inr ⟨i,he⟩))
      simp only [mem_insert,mem_singleton] at hz
      rcases hz with rfl | rfl <;> simp [hC]
    have memS (j : Fin 8) : j ∈ S i ↔ new i j ∈ C ∧ ¬(j = 1 ∧ old (m.mark i) ∉ C) := by
      simp only [S,R,mem_filter,mem_univ,true_and]
      rfl
    apply five
    · have hp := edge (old (m.mark i)) (new i 0) (by simp [block])
      have hq := edge (new i 0) (new i 1) (by simp [block])
      by_cases h₀ : new i 0 ∈ C
      · left; simp [memS,h₀]
      · right
        have ho := hp.resolve_right h₀
        have h₁ := hq.resolve_left h₀
        simp [memS,ho,h₁]
    all_goals
      simp [memS]
      apply edge
      simp [block]
  have sub : fresh S ⊆ R := by
    intro x hx
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp hx
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
    exact (mem_filter.mp hj).2
  have bound : 5 * Fintype.card I ≤ R.card := calc
    _ = ∑ _i : I, 5 := by simp [Nat.mul_comm]
    _ ≤ ∑ i, (S i).card := sum_le_sum fun i _ => cost i
    _ = (fresh (V := V) S).card := (card_fresh S).symm
    _ ≤ _ := card_le_card sub
  exact (Nat.add_le_add card_image_le bound).trans_eq (card_filter_add_card_filter_not (keep m C))

def choice (D : Finset V) (i : I) : Finset (Fin 8) :=
  {if m.mark i ∈ D then 1 else 0, 2, 3, 5, 7}

def liftCover (D : Finset V) : Finset (Vertex V I) :=
  D.image old ∪ fresh (choice m D)

private theorem lift_old (D : Finset V) (v : V) : old v ∈ liftCover m D ↔ v ∈ D := by
  simp [liftCover,fresh,new,old]

private theorem lift_new (D : Finset V) (i : I) (j : Fin 8) :
    new i j ∈ liftCover m D ↔ j ∈ choice m D i := by
  simp [liftCover,fresh,new,old]

theorem project_liftCover (D : Finset V) : projectCover m (liftCover m D) = D := by
  ext v
  rw [mem_projectCover,lift_old]
  refine or_iff_left_of_imp ?_
  rintro ⟨i,rfl,h⟩
  rw [lift_new] at h
  by_contra hn
  simp [choice,hn] at h

theorem liftCover_card (D : Finset V) :
    (liftCover m D).card = D.card + 5 * Fintype.card I := by
  have hc (i : I) : (choice m D i).card = 5 := by
    unfold choice; split <;> decide
  unfold liftCover
  rw [card_union_of_disjoint,card_fresh,card_image_of_injective _ (by simp [Function.Injective,old])]
  · simp [hc,Nat.mul_comm]
  · simp [disjoint_left,fresh,old,new]

theorem liftCover_covers {D : Finset V} (h : Cover E D) : Cover (graph m E) (liftCover m D) := by
  intro f hf
  rcases (mem_graph m).mp hf with ⟨e,he,rfl⟩ | ⟨i,hi⟩
  · obtain ⟨v,hv,hD⟩ := h e he
    refine ⟨port m e v,mem_image_of_mem _ hv,?_⟩
    rcases port_cases m e v with hp | ⟨i,rfl,_,hp⟩
    · rwa [hp,lift_old]
    · simp [hp,lift_new,choice,hD]
  · simp only [block,mem_insert,mem_singleton] at hi
    rcases hi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      simp [lift_old,lift_new,choice] <;>
      by_cases hd : m.mark i ∈ D <;> simp [hd]

theorem cover_iff (E : Finset (Finset V)) (k : ℕ) :
    (∃ C, Cover (graph m E) C ∧ C.card ≤ k) ↔
    (∃ D, Cover E D ∧ D.card + 5 * Fintype.card I ≤ k) := by
  constructor
  · rintro ⟨C,h,hk⟩
    exact ⟨_,projectCover_covers m h,(projectCover_card m h).trans hk⟩
  · rintro ⟨D,h,hk⟩
    exact ⟨_,liftCover_covers m h,by rwa [liftCover_card]⟩

#check mem_projectCover
#check projectCover_covers
#check liftCover_covers
#check projectCover_card
#check project_liftCover
#check liftCover_card
#check cover_iff
#print axioms project_liftCover
#print axioms cover_iff
end Multi.Prism
