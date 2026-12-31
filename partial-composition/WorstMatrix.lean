module

public import WorstWindow

@[expose] public section
noncomputable section
namespace PartialComposition.Secret.Linear.Worst
open Finset
open scoped Classical
variable {m k : ℕ}

/-- The row weights are made odd at once; every combination changes
    on at most this same single column, irrespective of its support. -/
def fixColumn (X : Table m k) (z : Fin k) : Table m k := fun j i =>
  if j = z then decide (((line X {i}).erase z).card % 2 = 1) else X j i

lemma off (X : Table m k) (z : Fin k) (S : Finset (Fin m)) :
    (line (fixColumn X z) S).erase z = (line X S).erase z := by
  ext j
  by_cases e : j = z
  · simp [e]
  have h : fixColumn X z j = X j := by funext i; simp [fixColumn,e]
  simp only [mem_erase,line,mem_filter,h]

lemma fixed_odd (X : Table m k) (z : Fin k) (i : Fin m) :
    (line (fixColumn X z) {i}).card % 2 = 1 := by
  have mem : z ∈ line (fixColumn X z) {i} ↔ ((line X {i}).erase z).card % 2 ≠ 1 := by
    rw [line_single]; simp [fixColumn]
  by_cases h : z ∈ line (fixColumn X z) {i}
  · have e := card_erase_add_one h
    rw [off] at e
    have := mem.mp h
    omega
  have e := off X z {i}
  rw [erase_eq_of_notMem h] at e
  rw [e]
  exact not_not.mp (mt mem.mpr h)

lemma difference (X : Table m k) (z : Fin k) (S : Finset (Fin m)) :
    (line X S).card ≤ (line (fixColumn X z) S).card + 1 ∧
    (line (fixColumn X z) S).card ≤ (line X S).card + 1 := by
  have h (T : Finset (Fin k)) : T.card ≤ (T.erase z).card + 1 ∧ (T.erase z).card ≤ T.card := by
    by_cases hz : z ∈ T
    · exact ⟨(card_erase_add_one hz).symm.le,card_erase_le⟩
    simp [erase_eq_of_notMem hz]
  have a := h (line X S)
  have b := h (line (fixColumn X z) S)
  rw [off] at b
  omega

structure Separated (X : Table m k) : Prop where
  odd : ∀ i, (line X {i}).card % 2 = 1
  lower : ∀ i, 38*k ≤ 100*(line X {i}).card
  upper : ∀ i, 100*(line X {i}).card ≤ 40*k
  other : ∀ S, 2 ≤ S.card → 42*k ≤ 100*(line X S).card

theorem separated (hm : 65536 ≤ m) (hk : 128*m ≤ k) : ∃ X : Table m k, Separated X := by
  obtain ⟨X,s,t⟩ := window hm hk
  let z : Fin k := ⟨0,by omega⟩
  refine ⟨fixColumn X z,fixed_odd X z,fun i => ?_,fun i => ?_,fun S h => ?_⟩
  · have := difference X z {i}; have := (s i).1; omega
  · have := difference X z {i}; have := (s i).2; omega
  · have := difference X z S; have := t S h; omega

theorem Separated.distance {X : Table m k} (h : Separated X) (hk : 0 < k)
    (S : Finset (Fin m)) (hs : S.Nonempty) : 4*k/11 + 1 ≤ (line X S).card := by
  by_cases e : S.card = 1
  · obtain ⟨i,rfl⟩ := card_eq_one.mp e
    have := h.lower i
    omega
  have a := card_pos.mpr hs
  have := h.other S (by omega)
  omega

end PartialComposition.Secret.Linear.Worst
