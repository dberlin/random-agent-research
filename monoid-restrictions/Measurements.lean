module

public import Components
public import Mathlib.Data.List.Nodup

@[expose] public section
namespace MonoidRestrictions.Components
open Finset ImageLoops Separators SymmetricPeriods.Run
open scoped Classical
noncomputable section

variable {I M P : Type} [Monoid M]

private theorem once {rs : List (Block I M)} (h : (rs.flatMap used).Nodup)
    {r : Block I M} (hr : r ∈ rs) : (used r).Nodup := by
  induction rs with
  | nil => contradiction
  | cons b bs ih =>
    rw [List.flatMap_cons] at h
    rcases List.mem_cons.mp hr with rfl | tail
    · exact h.of_append_left
    · exact ih h.of_append_right tail

private theorem unique {rs : List (Block I M)} (h : (rs.flatMap used).Nodup) {i : I}
    {r s : Block I M} (hr : r ∈ rs) (hs : s ∈ rs) (ri : i ∈ used r) (si : i ∈ used s) : r = s := by
  induction rs with
  | nil => contradiction
  | cons b bs ih =>
    rw [List.flatMap_cons] at h
    rcases List.mem_cons.mp hr with rfl | rt <;> rcases List.mem_cons.mp hs with rfl | st
    · rfl
    · exact (h.disjoint ri (List.mem_flatMap.mpr ⟨s,st,si⟩)).elim
    · exact (h.disjoint si (List.mem_flatMap.mpr ⟨r,rt,ri⟩)).elim
    · exact ih h.of_append_right rt st

private theorem request [DecidableEq I] {G : Type} [Group G] (l : List (I × G)) (i : I)
    (h : (l.map Prod.fst).Nodup) : (∃ z, accepts l z i) ∧ weight l i ≤ 1 := by
  induction l with
  | nil => exact ⟨⟨1,by simp [accepts]⟩,by simp [weight]⟩
  | cons a l ih =>
    obtain ⟨j,x⟩ := a
    rw [List.map_cons,List.nodup_cons] at h
    obtain ⟨⟨z,hz⟩,cap⟩ := ih h.2
    by_cases e : i = j
    · subst j
      have zero (v : List (I × G)) (no : i ∉ v.map Prod.fst) : weight v i = 0 := by
        induction v with
        | nil => rfl
        | cons a v ih =>
          obtain ⟨k,y⟩ := a
          simp only [List.map_cons,List.mem_cons,not_or] at no
          simp [weight,no.1,ih no.2]
      refine ⟨⟨x,?_⟩,?_⟩
      · intro y hy
        rcases List.mem_cons.mp hy with eq | tail
        · exact Or.inr (congrArg Prod.snd eq)
        · exact (h.1 (List.mem_map.mpr ⟨_,tail,rfl⟩)).elim
      · rw [weight,zero _ h.1]; split_ifs <;> decide
    · refine ⟨⟨z,?_⟩,by simpa [weight,e] using cap⟩
      intro y hy
      exact hz _ ((List.mem_cons.mp hy).resolve_left (fun eq => e (congrArg Prod.fst eq)))

variable [DecidableEq I] [Fintype M] [DecidableEq M] [Fintype P]

def owners (l : List (Step I M)) : List I := l.flatMap fun s => s.owner.toList

/-- One bit coefficient per site, encoded by membership in a finite set. -/
def reading (q : ℕ × Finset I) (B : Finset I) : ℕ := (B ∩ q.2).card % q.1

omit [Fintype M] [DecidableEq M] in
private theorem incidence (rs : P → List (Block I M)) (l : P → List (Step I M))
    (sub : ∀ p, ((rs p).flatMap used).Sublist (owners (l p)))
    (distinct : ∀ p, (owners (l p)).Nodup) (i : I) :
    ((univ.biUnion fun p => (rs p).toFinset).filter fun r => i ∈ used r).card ≤
      (univ.filter fun p => i ∈ owners (l p)).card := by
  let f := fun p => (rs p).toFinset.filter fun r => i ∈ used r
  have incl : ((univ.biUnion fun p => (rs p).toFinset).filter fun r => i ∈ used r) ⊆
      (univ.filter fun p => i ∈ owners (l p)).biUnion f := by
    intro r hr
    obtain ⟨hm,hi⟩ := mem_filter.mp hr
    obtain ⟨p,hp,rp⟩ := mem_biUnion.mp hm
    have inside := (sub p).subset (List.mem_flatMap.mpr ⟨r,List.mem_toFinset.mp rp,hi⟩)
    exact mem_biUnion.mpr ⟨p,mem_filter.mpr ⟨hp,inside⟩,mem_filter.mpr ⟨rp,hi⟩⟩
  apply (card_le_card incl).trans
  apply card_biUnion_le.trans
  apply (sum_le_sum (g := fun _ => 1) ?_).trans
  · simp
  intro p _
  apply card_le_one.mpr
  intro a ha b hb
  simp only [f,mem_filter,List.mem_toFinset] at ha hb
  exact unique ((distinct p).sublist (sub p)) ha.1 hb.1 ha.2 hb.2

omit [DecidableEq M] in
private theorem choosePicks {t : ℕ} (A : Finset (Block I M)) (S : Finset I)
    (onceA : ∀ r ∈ A, (used r).Nodup) (light : ∀ i, (A.filter fun r => i ∈ used r).card ≤ t) :
    ∃ (z : ∀ r : A, loops r.val.origin) (T : Finset I), T ⊆ S ∧
      S.card ≤ (Fintype.card M)^t * T.card ∧
      ∀ (r : A) i, i ∈ T → accepts (changes r.val.slots) (z r) i := by
  let scope (i : S) := univ.filter fun r : A => i.val ∈ used r.val
  have cap (i : S) : (scope i).card ≤ t := by
    apply le_trans _ (light i.val)
    exact card_le_card_of_injOn Subtype.val (fun r hr => mem_filter.mpr ⟨r.property,
      (mem_filter.mp hr).2⟩) Subtype.val_injective.injOn
  choose want hw using fun (i : S) (r : A) =>
    (request (changes r.val.slots) i.val (onceA _ r.property)).1
  obtain ⟨z,U,num,ok⟩ := SymmetricPeriods.Run.select (H := fun r : A => loops r.val.origin)
    Fintype.card_pos (fun r => card_bound r.val.origin) scope cap want
  let j : S ↪ I := ⟨Subtype.val,Subtype.val_injective⟩
  refine ⟨z,U.map j,?_,?_,?_⟩
  · intro i hi
    obtain ⟨a,_,rfl⟩ := mem_map.mp hi
    exact a.property
  · rw [card_map]; rwa [Fintype.card_coe] at num
  intro r i hi x hx
  obtain ⟨a,ha,rfl⟩ := mem_map.mp hi
  have inside : r ∈ scope a := mem_filter.mpr ⟨mem_univ _,List.mem_map.mpr ⟨_,hx,rfl⟩⟩
  rw [ok a ha r inside]
  exact hw a r x hx

omit [DecidableEq M] [Fintype M] in
private theorem asBits (r : Block I M) (h : (used r).Nodup) (S B : Finset I) (sub : B ⊆ S) :
    (∑ i ∈ B, weight (changes r.slots) i) =
      (B ∩ S.filter fun i => weight (changes r.slots) i = 1).card := by
  have bit (i : I) : weight (changes r.slots) i =
      if weight (changes r.slots) i = 1 then 1 else 0 := by
    have binary (k : ℕ) (hk : k ≤ 1) : k = if k = 1 then 1 else 0 := by split <;> omega
    exact binary _ (request (changes r.slots) i h).2
  rw [sum_congr rfl (fun i (_ : i ∈ B) => bit i),sum_boole,Nat.cast_id]
  apply congrArg Finset.card
  ext i
  simp only [mem_filter,mem_inter]
  exact ⟨fun h => ⟨h.1,sub h.1,h.2⟩,fun h => ⟨h.1,h.2.2⟩⟩

/-- One set of globally pinned owners and one family of cyclic sums suffice
    simultaneously. No group representation, picks or candidate sites are inputs. -/
theorem measurements {n e t : ℕ} (law : ∀ x : M, x^(n+e) = x^n)
    (a : P → M) (l : P → List (Step I M)) (h : ∀ p, Tested (a p) (l p))
    (distinct : ∀ p, (owners (l p)).Nodup)
    (light : ∀ i, (univ.filter fun p => i ∈ owners (l p)).card ≤ t)
    (S : Finset I) :
    ∃ (T : Finset I) (Q : Finset (ℕ × Finset I)), T ⊆ S ∧
      S.card ≤ Fintype.card P * Fintype.card M + Fintype.card M ^ t * T.card ∧
      Q.card ≤ Fintype.card P * Fintype.card M ∧
      (∀ q ∈ Q, 0 < q.1 ∧ q.1 ∣ e ∧ q.2 ⊆ T) ∧
      ∀ B ⊆ T, ∀ C ⊆ T, (∀ q ∈ Q, reading q B = reading q C) →
        ∀ p, ∀ x ∈ im (a p), x * eval B (l p) = x * eval C (l p) := by
  choose rs pins len price sub dec using fun p => compile (h p)
  let A := univ.biUnion fun p => (rs p).toFinset
  let F := univ.biUnion pins
  have budget (f : P → ℕ) (bound : ∀ p, f p ≤ Fintype.card M) :
      ∑ p, f p ≤ Fintype.card P * Fintype.card M := by
    simpa only [sum_const,card_univ,smul_eq_mul] using
      sum_le_sum (s := univ) (fun p _ => bound p)
  have pinsPrice : F.card ≤ Fintype.card P * Fintype.card M :=
    card_biUnion_le.trans (budget _ fun p => (price p).le.trans (len p))
  have runsPrice : A.card ≤ Fintype.card P * Fintype.card M :=
    card_biUnion_le.trans (budget _ fun p => (List.toFinset_card_le _).trans (len p))
  have single (r) (hr : r ∈ A) : (used r).Nodup := by
    obtain ⟨p,_,hp⟩ := mem_biUnion.mp hr
    exact once ((distinct p).sublist (sub p)) (List.mem_toFinset.mp hp)
  obtain ⟨z,T,ts,num,ok⟩ := choosePicks (t := t) A (S \ F) single
    (fun i => (incidence rs l sub distinct i).trans (light i))
  let test := fun r : A => (orderOf (z r),T.filter fun i => weight (changes r.val.slots) i = 1)
  refine ⟨T,univ.image test,ts.trans sdiff_subset,?_,?_,?_,?_⟩
  · exact (card_le_card_sdiff_add_card (s := S) (t := F)).trans
      ((Nat.add_le_add num pinsPrice).trans_eq (Nat.add_comm _ _))
  · exact card_image_le.trans (by rw [card_univ,Fintype.card_coe]; exact runsPrice)
  · intro q hq
    obtain ⟨r,_,rfl⟩ := mem_image.mp hq
    exact ⟨orderOf_pos _,orderOf_dvd_of_pow_eq_one (exponent law _),filter_subset _ _⟩
  intro B hb C hc eq p x hx
  have free {D : Finset I} (hd : D ⊆ T) : Disjoint D (pins p) := by
    exact disjoint_left.mpr fun i hi hp => (mem_sdiff.mp (ts (hd hi))).2
      (mem_biUnion.mpr ⟨p,mem_univ _,hp⟩)
  apply dec p B C (free hb) (free hc) _ x hx
  intro r hr
  let b : A := ⟨r,mem_biUnion.mpr ⟨p,mem_univ _,List.mem_toFinset.mpr hr⟩⟩
  have iden (D : Finset I) (hd : D ⊆ T) :
      value D r.slots = base r.slots * z b ^ reading (test b) D := by
    rw [aggregate D r.slots (z b) (fun i hi => ok b i (hd hi)),asBits r (single _ b.property) T D hd]
    rfl
  rw [iden B hb,iden C hc,eq _ (mem_image_of_mem test (mem_univ b))]

end
end MonoidRestrictions.Components
