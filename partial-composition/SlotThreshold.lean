module
public import SlotSharp

@[expose] public section
namespace PartialComposition.Secret.Linear.Slot
open Finset Unbounded
open scoped Classical
noncomputable section
variable {S G A : Type} [Fintype S] {t : ℕ}

/-- Slots with no empty group. On the threshold promise each is a single word. -/
def liveSlots (x : Cube (S × G × A)) : Finset S :=
  univ.filter fun s => ¬ dead (atSlot x s)

def wordOrBroken (x : Cube (S × G × A)) : Prop :=
  ∀ s ∈ liveSlots x, ∃ a, atSlot x s = single a

/-- At least `t` words, with every other slot broken. -/
def threshold (S G A : Type) [Fintype S] (t : ℕ) : Promise (Cube (S × G × A)) := fun x =>
  if wordOrBroken x then some (decide (t ≤ (liveSlots x).card)) else none

/-- The same test restricted to the two layers straddling the threshold. -/
def adjacentThreshold (S G A : Type) [Fintype S] (t : ℕ) : Promise (Cube (S × G × A)) := fun x =>
  if (liveSlots x).card = t - 1 ∨ (liveSlots x).card = t then threshold S G A t x else none

private theorem broken_of_not_live {x : Cube (S × G × A)} {s : S} (h : s ∉ liveSlots x) :
    dead (atSlot x s) := by simpa [liveSlots] using h

private theorem threshold_spec {x : Cube (S × G × A)} {b : Bool}
    (h : threshold S G A t x = some b) : wordOrBroken x ∧ (t ≤ (liveSlots x).card ↔ b = true) := by
  unfold threshold at h
  split at h
  · cases h; exact ⟨by assumption, by simp⟩
  contradiction

variable [Fintype G] [Fintype A]

private theorem count_ceiling : sdeg (ordinary _) (threshold S G A t) ≤ Fintype.card G := by
  have d := Deg.sum univ (fun (s : S) (x : Cube (S × G × A)) => words (atSlot x s))
    (fun s _ => words_degree s)
  apply sdeg_le (d.sub (Deg.constant ((t : ℝ) - 1/2)))
  intro x b h
  obtain ⟨legal, test⟩ := threshold_spec h
  have count : (∑ s : S, words (atSlot x s)) = ((liveSlots x).card : ℝ) := by
    rw [← sum_subset (subset_univ (liveSlots x)) (fun _ _ hs => words_dead (broken_of_not_live hs))]
    calc
      _ = ∑ _s ∈ liveSlots x, (1 : ℝ) := by
        apply sum_congr rfl
        intro s hs
        obtain ⟨a,ha⟩ := legal s hs
        rw [ha]; simp [words,single]
      _ = _ := by simp
  rw [count]
  cases b with
  | false =>
    have lt : ((liveSlots x).card : ℝ) + 1 ≤ t := by
      exact_mod_cast Nat.succ_le_of_lt (lt_of_not_ge (fun ht => Bool.false_ne_true (test.mp ht)))
    norm_num [sgn]; linarith
  | true =>
    have le : (t : ℝ) ≤ (liveSlots x).card := by exact_mod_cast test.mpr rfl
    norm_num [sgn]; linarith

/-- The elementary symmetric polynomial of order `s-t+1` in the defects
    vanishes above threshold and is at least one below it. -/
private theorem defect_ceiling (hs : t ≤ Fintype.card S) : sdeg (ordinary _) (threshold S G A t) ≤
    2 * (Fintype.card S - t + 1) := by
  let r := Fintype.card S - t + 1
  let D (x : Cube (S × G × A)) (s : S) := defect (atSlot x s)
  let coord (s : S) (z : S → ℝ) := z s
  have d : Deg (ordinary _).coord (2 * r)
      (fun x => ∑ U ∈ powersetCard r (univ : Finset S), ∏ s ∈ U, D x s) := by
    apply Deg.sum
    intro U hU
    have dp := Deg.prod U coord (fun s _ => Deg.var (x:=coord) s)
    rw [Nat.mul_comm, ← (mem_powersetCard.mp hU).2]
    exact dp.subst D (fun s => defect_degree s)
  apply sdeg_le ((Deg.constant (1/2)).sub d)
  intro x b h
  obtain ⟨legal, test⟩ := threshold_spec h
  let p (U : Finset S) := ∏ s ∈ U, D x s
  change 0 < sgn b * (1/2 - ∑ U ∈ powersetCard r univ, p U)
  have size := card_compl (liveSlots x)
  cases b with
  | false =>
    have lt : (liveSlots x).card < t := lt_of_not_ge (fun ht => Bool.false_ne_true (test.mp ht))
    obtain ⟨U,sub,hu⟩ := exists_subset_card_eq (s:=(liveSlots x)ᶜ)
      (show r ≤ (liveSlots x)ᶜ.card by unfold r; omega)
    have lb : 1 ≤ ∑ V ∈ powersetCard r univ, p V := by
      refine le_trans ?_ (single_le_sum (fun V _ => ?_)
        (mem_powersetCard.mpr ⟨subset_univ U, hu⟩))
      · exact one_le_prod₀ (fun s hs => defect_dead (broken_of_not_live (mem_compl.mp (sub hs))))
      · exact prod_nonneg (fun s _ => sum_nonneg (fun _ _ => sq_nonneg _))
    norm_num [sgn]; linarith
  | true =>
    have le := test.mpr rfl
    have zero : (∑ U ∈ powersetCard r univ, p U) = 0 := by
      apply sum_eq_zero
      intro U hU
      have hu := (mem_powersetCard.mp hU).2
      obtain ⟨s,hs,hw⟩ := not_subset.mp (show ¬U ⊆ (liveSlots x)ᶜ by
        intro sub; have := card_le_card sub; unfold r at hu; omega)
      obtain ⟨a,ha⟩ := legal s (by simpa using hw)
      exact prod_eq_zero hs (by unfold D; rw [ha]; simp [defect,single])
    rw [zero]; norm_num [sgn]

/-- Keep `s-t+1` free slots and fill their complement with fixed words.
    The gate's two cases then hit exactly the two adjacent layers. -/
private theorem pad_gate [Nonempty A] (ht : 1 ≤ t) (T : Finset S) (size : Tᶜ.card = t - 1) :
    sdeg (ordinary _) (gate ↥T G A) ≤ sdeg (ordinary _) (adjacentThreshold S G A t) := by
  let a : G → A := fun _ => Classical.choice ‹Nonempty A›
  let pad (x : Cube (↥T × G × A)) (i : S × G × A) :=
    if h : i.1 ∈ T then x (⟨i.1,h⟩,i.2) else single a i.2
  obtain ⟨p,d,sign⟩ := sign_spec (adjacentThreshold S G A t)
  have pull := d.subst (y:=(ordinary (↥T × G × A)).coord) (a:=1) pad (by
    intro i; by_cases h : i.1 ∈ T
    · simp only [Bits.coord,ordinary,bit,id_eq,pad,dite_eq_left h]
      exact Deg.var (x:=(ordinary (↥T × G × A)).coord) (⟨i.1,h⟩,i.2)
    · simp only [Bits.coord,ordinary,bit,id_eq,pad,dite_eq_right h]; exact Deg.constant _)
  rw [mul_one] at pull
  apply sdeg_le pull
  intro x b h
  have keep (i : ↥T) : atSlot (pad x) i.val = atSlot x i := by
    funext j; simp [atSlot,pad,i.property]
  have fill (i : S) (hi : i ∈ Tᶜ) : atSlot (pad x) i = single a := by
    funext j; simp [atSlot,pad,mem_compl.mp hi]
  have live (i : S) : i ∈ liveSlots (pad x) ↔ ¬ dead (atSlot (pad x) i) := by simp [liveSlots]
  have fixed : Tᶜ ⊆ liveSlots (pad x) := by
    intro i hi; rw [live,fill i hi]; exact single_live a
  apply sign (pad x) b
  cases b with
  | false =>
    have eq : liveSlots (pad x) = Tᶜ := by
      refine Subset.antisymm ?_ fixed
      intro i hi
      apply mem_compl.mpr
      intro hit
      apply (live i).mp hi
      rw [keep ⟨i,hit⟩]; exact gate_false.mp h _
    have legal : wordOrBroken (pad x) := fun i hi => ⟨a,fill i (eq ▸ hi)⟩
    simp [adjacentThreshold,threshold,legal,eq,size,show ¬t ≤ t - 1 by omega]
  | true =>
    obtain ⟨i,z,e,rest⟩ := gate_true.mp h
    have win := (keep i).trans e
    have eq : liveSlots (pad x) = insert i.val Tᶜ := by
      apply Subset.antisymm
      · intro j hj
        by_cases hjt : j ∈ T
        · by_cases ji : j = i.val
          · exact mem_insert.mpr (.inl ji)
          exfalso
          apply (live j).mp hj
          rw [keep ⟨j,hjt⟩]; exact rest _ (fun he => ji (congrArg Subtype.val he))
        exact mem_insert.mpr (.inr (mem_compl.mpr hjt))
      · apply insert_subset _ fixed
        rw [live,win]; exact single_live z
    have legal : wordOrBroken (pad x) := by
      intro j hj
      rw [eq,mem_insert] at hj
      rcases hj with rfl | hj
      · exact ⟨z,win⟩
      exact ⟨a,fill j hj⟩
    have count : (liveSlots (pad x)).card = t := by
      rw [eq,card_insert_of_notMem (by simp),size]; omega
    simp [adjacentThreshold,threshold,legal,count]

private theorem adjacent_le : sdeg (ordinary _) (adjacentThreshold S G A t) ≤
    sdeg (ordinary _) (threshold S G A t) := by
  obtain ⟨p,d,sign⟩ := sign_spec (threshold S G A t)
  apply sdeg_le d
  intro x b h
  unfold adjacentThreshold at h
  split at h
  · exact sign x b h
  contradiction

/-- Even on the two adjacent layers the full threshold cost is necessary. -/
theorem sharp_adjacent_threshold (ht : 1 ≤ t) (hs : t ≤ Fintype.card S)
    (room : 1152 * min (Fintype.card G) (2 * (Fintype.card S - t + 1)) ^ 2 ≤ Fintype.card A) :
    sdeg (ordinary _) (adjacentThreshold S G A t) =
      min (Fintype.card G) (2 * (Fintype.card S - t + 1)) := by
  refine le_antisymm (adjacent_le.trans (le_min count_ceiling (defect_ceiling hs))) ?_
  by_cases hg : Fintype.card G = 0
  · simp [hg]
  have dp : 0 < min (Fintype.card G) (2 * (Fintype.card S - t + 1)) := by omega
  let _ : Nonempty A := Fintype.card_pos_iff.mp (lt_of_lt_of_le (by positivity) room)
  obtain ⟨T,_,size⟩ := exists_subset_card_eq (s:=(univ : Finset S))
    (show Fintype.card S - t + 1 ≤ (univ : Finset S).card by rw [card_univ]; omega)
  have card := (Fintype.card_coe T).trans size
  have lower := pad_gate (G:=G) (A:=A) ht T (by rw [card_compl,size]; omega)
  rw [sharp_gate (by rwa [card]),card] at lower
  exact lower

/-- Exact strict sign degree of threshold on arbitrary word/broken slots. -/
theorem sharp_threshold (ht : 1 ≤ t) (hs : t ≤ Fintype.card S)
    (room : 1152 * min (Fintype.card G) (2 * (Fintype.card S - t + 1)) ^ 2 ≤ Fintype.card A) :
    sdeg (ordinary _) (threshold S G A t) =
      min (Fintype.card G) (2 * (Fintype.card S - t + 1)) := by
  exact le_antisymm (le_min count_ceiling (defect_ceiling hs))
    ((sharp_adjacent_threshold ht hs room).ge.trans adjacent_le)

#check sharp_adjacent_threshold
#print axioms sharp_adjacent_threshold
#check sharp_threshold
#print axioms sharp_threshold
end
end PartialComposition.Secret.Linear.Slot
