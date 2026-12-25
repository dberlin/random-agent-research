module

public import BatchMasks
public import Selector

@[expose] public section
noncomputable section
namespace Multi.Lookup
open Finset Classical

variable {D : Type} {I J B R : Type*} {l : List (Table D)} {n : ℕ}

/-- A gate budget usable even after other outputs have been computed. -/
private def Builds (l : List (Table D)) (n : ℕ) (f : Table D) : Prop :=
  ∀ ⦃k : List (Table D)⦄, Program k → l.toFinset ⊆ k.toFinset →
    ∃ p, Program (p ++ k) ∧ p.length ≤ n ∧ Has (p ++ k).toFinset f

private theorem keep (p : List (Table D)) {f : Table D} (h : Has l.toFinset f) :
    Has (p ++ l).toFinset f :=
  h.imp_right fun hf => List.mem_toFinset.mpr (List.mem_append_right p (List.mem_toFinset.mp hf))

/-- Start with the shared false wire, then accumulate one disjunct at a time. -/
private theorem buildOr [Fintype I] (x : I → Table D)
    (hz : Has l.toFinset (fun _ _ => False)) (hx : ∀ i, Builds l n (x i)) :
    Builds l (Fintype.card I * (n + 1)) (fun b u => ∃ i, x i b u) := by
  suffices h : ∀ s : Finset I, Builds l (s.card * (n + 1)) (unionOf x s) by
    have e : unionOf x univ = (fun b u => ∃ i, x i b u) := by funext b u; simp [unionOf]
    rw [← e]
    exact h univ
  intro s
  induction s using Finset.induction_on with
  | empty =>
    intro k hk sub
    have e : unionOf x ∅ = (fun _ _ => False) := by funext b u; simp [unionOf]
    rw [e]
    exact ⟨[], hk, Nat.zero_le _, hz.imp_right (fun h => sub h)⟩
  | @insert i s hi ih =>
    intro k hk sub
    obtain ⟨p, hp, np, prev⟩ := ih hk sub
    obtain ⟨q, hq, nq, next⟩ := hx i hp (sub.trans (by simp))
    have e : unionOf x (insert i s) = either (x i) (unionOf x s) := by
      funext b u; simp [unionOf, either]
    rw [e]
    refine ⟨either (x i) (unionOf x s) :: (q ++ p), ?_, ?_, .inr (by simp)⟩
    · rw [List.cons_append, List.append_assoc]
      exact .cons hq (.disj next (keep q prev))
    · rw [List.length_cons, List.length_append, card_insert_of_notMem hi, Nat.succ_mul]
      omega

/-- Retain all outputs while charging only for the new gates of each one. -/
private theorem buildAll [Fintype R] (x : R → Table D) (hl : Program l)
    (hx : ∀ r, Builds l n (x r)) :
    ∃ p, Program (p ++ l) ∧ p.length ≤ Fintype.card R * n ∧
      ∀ r, Has (p ++ l).toFinset (x r) := by
  suffices h : ∀ s : Finset R, ∃ p, Program (p ++ l) ∧ p.length ≤ s.card * n ∧
      ∀ r ∈ s, Has (p ++ l).toFinset (x r) by
    simpa using h univ
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨[], hl, Nat.zero_le _, by simp⟩
  | @insert r s hr ih =>
    obtain ⟨p, hp, np, prev⟩ := ih
    obtain ⟨q, hq, nq, next⟩ := hx r hp (by simp)
    refine ⟨q ++ p, by rwa [List.append_assoc], ?_, ?_⟩
    · rw [List.length_append, card_insert_of_notMem hr, Nat.succ_mul]
      omega
    · rw [List.append_assoc]
      intro a ha
      rcases mem_insert.mp ha with rfl | ha
      · exact next
      · exact keep q (prev a ha)

/-- Assemble arbitrary output bits from high indicators and batched low indicators.
    All bits and blocks share the mask gates. No indicators need be disjoint. -/
theorem assembleTables [Fintype I] [Fintype J] [Fintype B] [Fintype R]
    (high : B → Table D) (low : J → I → Table D) (S : R → B → J → Finset I)
    (hl : Program l) (hz : Has l.toFinset (fun _ _ => False))
    (hh : ∀ t, Has l.toFinset (high t)) (hlo : ∀ j i, Has l.toFinset (low j i)) :
    ∃ p, Program (p ++ l) ∧ p.length ≤ Fintype.card J * (2 ^ Fintype.card I - 1) +
        Fintype.card R * Fintype.card B * (Fintype.card J + 2) ∧
      ∀ r, Has (p ++ l).toFinset (fun b u =>
        ∃ t, high t b u ∧ ∃ j, unionOf (low j) (S r t j) b u) := by
  obtain ⟨p, hp, np, masks⟩ := parallelMasks low hl hz hlo
  let selected (r : R) (t : B) (j : J) := unionOf (low j) (S r t j)
  let block (r : R) (t : B) := both (high t) (fun b u => ∃ j, selected r t j b u)
  have blocks (r : R) (t : B) : Builds (p ++ l) (Fintype.card J + 1) (block r t) := by
    have join := buildOr (n := 0) (selected r t) (keep p hz) (by
      intro j k hk sub
      exact ⟨[], hk, le_rfl, (masks j (S r t j)).imp_right (fun h => sub h)⟩)
    intro k hk sub
    obtain ⟨q, hq, nq, out⟩ := join hk sub
    have top := (keep p (hh t)).imp_right (fun h => sub h)
    refine ⟨block r t :: q, .cons hq (.conj (keep q top) out), ?_, .inr (by simp)⟩
    simpa using Nat.succ_le_succ nq
  obtain ⟨q, hq, nq, all⟩ := buildAll _ hp (fun r => buildOr (block r) (keep p hz) (blocks r))
  refine ⟨q ++ p, by rwa [List.append_assoc], ?_, ?_⟩
  · rw [List.length_append, Nat.add_comm, Nat.mul_assoc]
    exact Nat.add_le_add np nq
  · rw [List.append_assoc]
    exact all

open Clone

private theorem decode {H : Type} [Fintype H] [Fintype B] (pos : H → D) (tag : B → Finset H)
    (hl : Program l) :
    ∃ p, Program (p ++ l) ∧ p.length ≤ Fintype.card B * (2 + Fintype.card H * 2) ∧
      ∀ t, Has (p ++ l).toFinset (matchBits pos (tag t)) := by
  apply buildAll _ hl
  intro t k hk _
  obtain ⟨p,hp,hc,ha⟩ := matchCost pos (tag t)
  exact ⟨p,concatenate hp hk,hc,ha.imp_right fun h =>
    List.mem_toFinset.mpr (List.mem_append_left k (List.mem_toFinset.mp h))⟩

variable {H L : Type} {A : Type*}

/-- A table on split addresses. Omitted addresses read as zero. Repeated addresses
give the OR of their rows, so padding a batch needs no extra address bits. -/
def readTable [Fintype H] [Fintype L] (hi : H → D) (lo : L → D)
    (block : B → Finset H) (slot : J → I → Finset L)
    (addr : A → B × J × I) (bits : A → Finset R) (r : R) : Table D :=
  fun b u => ∃ a, r ∈ bits a ∧ matchBits hi (block (addr a).1) b u ∧
    matchBits lo (slot (addr a).2.1 (addr a).2.2) b u

/-- Include the two gates for false and charge every negation in both decoders. -/
theorem lookup [Fintype H] [Fintype L] [Fintype I] [Fintype J] [Fintype B] [Fintype R]
    (hi : H → D) (lo : L → D) (block : B → Finset H) (slot : J → I → Finset L)
    (addr : A → B × J × I) (bits : A → Finset R) :
    Fits (univ.image (readTable hi lo block slot addr bits))
      (2 + Fintype.card B * (2 + Fintype.card H * 2) +
        Fintype.card J * Fintype.card I * (2 + Fintype.card L * 2) +
        Fintype.card J * (2 ^ Fintype.card I - 1) +
        Fintype.card R * Fintype.card B * (Fintype.card J + 2)) := by
  let high := fun t => matchBits hi (block t)
  let low := fun j i => matchBits lo (slot j i)
  let S := fun (r : R) (t : B) (j : J) =>
    univ.filter fun i => ∃ a, addr a = (t,j,i) ∧ r ∈ bits a
  let z : Table D := fun _ _ => False
  let l₀ := [z, neg (guard D)]
  have base : Program l₀ := by
    have f : z = both (guard D) (neg (guard D)) := by funext b u; simp [z,both,neg]
    unfold l₀
    rw [f]
    exact .cons (.cons .nil (.inv (.inl (.inl rfl))))
      (.conj (.inl (.inl rfl)) (.inr (by simp)))
  obtain ⟨p,hp,np,top⟩ := decode hi block base
  obtain ⟨q,hq,nq,bot⟩ := decode lo (Function.uncurry slot) hp
  rw [Fintype.card_prod] at nq
  have hz : Has l₀.toFinset z := .inr (by simp [l₀])
  obtain ⟨a,ha,na,all⟩ := assembleTables high low S hq (keep q (keep p hz))
    (fun t => keep q (top t)) (fun j i => bot (j,i))
  refine ⟨_,ha,?_,?_⟩
  · simp only [List.length_append, l₀, List.length_cons, List.length_nil]
    omega
  intro f hf
  obtain ⟨r,_,rfl⟩ := mem_image.mp hf
  have eq : readTable hi lo block slot addr bits r =
      fun b u => ∃ t, high t b u ∧ ∃ j, unionOf (low j) (S r t j) b u := by
    funext b u
    apply propext
    constructor
    · rintro ⟨x,hx,hb,hs⟩
      exact ⟨_,hb,_,_,mem_filter.mpr ⟨mem_univ _,x,rfl,hx⟩,hs⟩
    · rintro ⟨t,ht,j,i,hi',hs⟩
      obtain ⟨x,hx,hb⟩ := (mem_filter.mp hi').2
      exact ⟨x,hb,by rw [hx]; exact ht,by rw [hx]; exact hs⟩
  rw [eq]
  exact all r

#check lookup
#print axioms lookup
#check assembleTables
#print axioms assembleTables

end Multi.Lookup
end
