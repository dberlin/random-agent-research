module

public import Model

@[expose] public section
namespace Multi
noncomputable section
open Finset
open scoped Classical

variable {V D : Type} {S : V → Finset D} {A : Finset (Finset D)}
  {E : Finset (Finset V)} {C : Finset V} {U W : Finset (Table D)} {f : Table D}

theorem Has.mono (h : Has U f) (sub : U ⊆ W) : Has W f :=
  h.imp_right fun hf => sub hf

theorem Step.mono (h : Step U f) (sub : U ⊆ W) : Step W f := by
  cases h with
  | conj p q => exact .conj (p.mono sub) (q.mono sub)
  | disj p q => exact .disj (p.mono sub) (q.mono sub)
  | inv p => exact .inv (p.mono sub)

/-- Take the first occurrence of each distinct paid table. Its parents have
    different tables, even if the program later recomputes it. -/
theorem Program.parents {l : List (Table D)} (h : Program l) :
    ∀ f ∈ l.toFinset, Step (l.toFinset.erase f) f := by
  induction h with
  | nil => simp
  | @cons l g _ hg ih =>
    intro f hf
    by_cases old : f ∈ l.toFinset
    · exact (ih f old).mono (erase_subset_erase _ (by simp))
    · have eq : f = g := by simpa [List.toFinset_cons, old] using hf
      subst f
      simpa [List.toFinset_cons, erase_insert old] using hg

private theorem tiny {s : Finset D} (he : s ≠ ∅) (h : s.card ≤ 1) : Free (mono s) := by
  obtain ⟨i, hi⟩ := card_eq_one.mp (show s.card = 1 from
    le_antisymm h (card_pos.mpr (nonempty_iff_ne_empty.mpr he)))
  exact Or.inr ⟨i, by rw [hi]⟩

private theorem mono_union (a b : Finset D) : mono (a ∪ b) = both (mono a) (mono b) := by
  funext x r
  exact propext union_subset_iff

/-- A finite, ranked system of binary decompositions can be scheduled
    topologically without ever charging twice for a common subproduct. -/
private theorem schedule (B : Finset (Finset D))
    (h : ∀ a ∈ B, ∃ b c : Finset D, b ∪ c = a ∧ b.card < a.card ∧ c.card < a.card ∧
      (b.card ≤ 1 ∨ b ∈ B) ∧ (c.card ≤ 1 ∨ c ∈ B)) :
    ∃ l : List (Table D), Program l ∧ l.length = B.card ∧ ∀ a ∈ B, mono a ∈ l.toFinset := by
  induction B using Finset.strongInductionOn with
  | _ B ih =>
    rcases B.eq_empty_or_nonempty with rfl | hn
    · exact ⟨[], .nil, by simp⟩
    obtain ⟨a, ha, hm⟩ := exists_max_image B Finset.card hn
    have keep {s : Finset D} (hs : s.card < a.card) (hb : s.card ≤ 1 ∨ s ∈ B) :
        s.card ≤ 1 ∨ s ∈ B.erase a :=
      hb.imp_right fun hh => mem_erase.mpr ⟨ne_of_apply_ne Finset.card hs.ne, hh⟩
    obtain ⟨l, hl, len, haveB⟩ := ih (B.erase a) (erase_ssubset ha) (by
      intro t ht
      have ht' := (mem_erase.mp ht).2
      obtain ⟨b, c, he, hb, hc, mb, mc⟩ := h t ht'
      exact ⟨b, c, he, hb, hc, keep (hb.trans_le (hm t ht')) mb,
        keep (hc.trans_le (hm t ht')) mc⟩)
    have avail {s : Finset D} (ne : s ≠ ∅) (hh : s.card ≤ 1 ∨ s ∈ B.erase a) :
        Has l.toFinset (mono s) := hh.imp (tiny ne) (haveB s)
    refine ⟨mono a :: l, .cons hl ?_, ?_, ?_⟩
    · obtain ⟨b, c, he, hb, hc, mb, mc⟩ := h a ha
      have nb : b ≠ ∅ := by
        intro hz; rw [hz, empty_union] at he; exact hc.ne (congrArg Finset.card he)
      have nc : c ≠ ∅ := by
        intro hz; rw [hz, union_empty] at he; exact hb.ne (congrArg Finset.card he)
      rw [← he, mono_union]
      exact .conj (avail nb (keep hb mb)) (avail nc (keep hc mc))
    · rw [List.length_cons, len, card_erase_add_one ha]
    · intro s hs
      rw [List.toFinset_cons, mem_insert]
      by_cases eq : s = a
      · exact Or.inl (by rw [eq])
      · exact Or.inr (haveB _ (mem_erase.mpr ⟨eq, hs⟩))

/-- Append a batch of gates with all predecessors already available. -/
private theorem batch {I : Type} (B : Finset I) (t : I → Table D)
    {l : List (Table D)} (hl : Program l) (h : ∀ i ∈ B, Step l.toFinset (t i)) :
    ∃ p : List (Table D), Program p ∧ p.length = l.length + B.card ∧
      l.toFinset ⊆ p.toFinset ∧ ∀ i ∈ B, t i ∈ p.toFinset := by
  induction B using Finset.induction_on with
  | empty => exact ⟨l, hl, by simp⟩
  | @insert i B hi ih =>
    obtain ⟨p, hp, lp, sub, prev⟩ := ih fun j hj => h j (mem_insert_of_mem hj)
    refine ⟨t i :: p, .cons hp ((h i (mem_insert_self ..)).mono sub), ?_, ?_, ?_⟩
    · simp [lp, hi, add_assoc]
    · exact sub.trans (by simp)
    · intro j hj
      rcases mem_insert.mp hj with rfl | hj
      · simp
      · rw [List.toFinset_cons]; exact mem_insert_of_mem (prev j hj)

def star (S : V → Finset D) (v : V) := both (guard D) (mono (S v))

theorem synthesize (hs : Separates S) (hg : Graph E) (ha : Dictionary S A) (hc : Cover E C) :
    Fits (targets S A E) (A.card + E.card + C.card) := by
  obtain ⟨l, hl, len, aux⟩ := schedule A ha.split
  have nonempty (v : V) : S v ≠ ∅ := by
    intro h; apply hs v ∅ (by simp) (by simp); rw [h]; exact empty_subset _
  have data (v : V) : Has l.toFinset (mono (S v)) :=
    (ha.complete v).imp (tiny (nonempty v)) (aux _)
  obtain ⟨p, hp, lp, sub, stars⟩ := batch C (star S) hl fun v _ =>
    Step.conj (Or.inl (Or.inl rfl)) (data v)
  have mk (e) (he : e ∈ E) : Step p.toFinset (edge S e) := by
    obtain ⟨v, hv, cv⟩ := hc e he
    obtain ⟨w, hw⟩ := card_eq_one.mp (show (e.erase v).card = 1 by
      rw [card_erase_of_mem hv, hg e he])
    have eq : edge S e = both (star S v) (mono (S w)) := by
      have huu : e.biUnion S = S v ∪ S w := by
        conv => lhs; arg 1; rw [← insert_erase hv, hw]
        simp
      unfold edge star
      rw [huu, mono_union]
      funext b r
      exact propext and_assoc.symm
    rw [eq]
    exact .conj (.inr (stars v cv)) ((data w).mono sub)
  obtain ⟨q, hq, lq, sub', outs⟩ := batch E (edge S) hp mk
  refine ⟨q, hq, by omega, fun f hf => Or.inr ?_⟩
  rcases mem_union.mp hf with hf | hf
  · obtain ⟨a, h, rfl⟩ := mem_image.mp hf
    exact sub' (sub (aux a h))
  · obtain ⟨e, h, rfl⟩ := mem_image.mp hf
    exact outs e h

theorem target_paid (hs : Separates S) (hg : Graph E) (ha : Dictionary S A)
    (hf : f ∈ targets S A E) : ¬Free f := by
  rcases mem_union.mp hf with h | h
  · obtain ⟨a, hab, rfl⟩ := mem_image.mp h
    have hsize := ha.small a hab
    have hit : mono a false a := Subset.rfl
    rintro (eq | ⟨i, eq⟩)
    · rw [eq] at hit; cases hit
    · have z : mono a false {i} := by rw [eq]; exact Subset.rfl
      have hle := card_le_card (show a ⊆ {i} from z)
      simp at hle; omega
  · obtain ⟨e, he, rfl⟩ := mem_image.mp h
    have no (r : Finset D) : ¬edge S e false r := fun z => Bool.false_ne_true z.1
    rintro (eq | ⟨i, eq⟩)
    · obtain ⟨v, hv⟩ := card_pos.mp (show 0 < e.card by rw [hg e he]; decide)
      have z : edge S e true ∅ := by rw [eq]; rfl
      apply hs v ∅ (by simp) (by simp)
      have sub : S v ⊆ e.biUnion S := fun i hi => mem_biUnion.mpr ⟨v, hv, hi⟩
      exact (sub.trans z.2).trans (empty_subset _)
    · apply no {i}; rw [eq]; exact Subset.rfl

end
end Multi
