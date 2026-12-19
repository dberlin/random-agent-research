module
public import TailModel

@[expose] public section
noncomputable section
namespace CutTail
open Finset
variable {V : Type} [DecidableEq V]

private theorem Bracket.insert_fresh {r : V → ℝ} {S T : Finset V} {i : V}
    (h : Bracket r S T) (hS : i ∉ S) (hT : i ∉ T) :
    Bracket r (insert i S) (insert i T) := by
  simpa only [Bracket, insert_sdiff_insert, sdiff_insert_of_notMem hS,
    sdiff_insert_of_notMem hT] using h

theorem nested (r : V → ℝ) (L : Finset V) (k : ℕ) (hk : 4 * k ≤ L.card) :
    ∃ S : (Fin k → Bool) → Finset V, (∀ x, S x ⊆ L) ∧
      ∀ x y, x ≠ y → Bracket r (S x) (S y) ∨ Bracket r (S y) (S x) := by
  induction k generalizing L with
  | zero =>
    refine ⟨fun _ => ∅, fun _ => empty_subset _, ?_⟩
    exact fun x y h => (h (Subsingleton.elim x y)).elim
  | succ k ih =>
    -- Erasing as we go keeps the four choices distinct even when slopes tie.
    obtain ⟨i, hi, hmin⟩ := L.exists_min_image r (card_pos.mp (by omega))
    have ci := card_erase_of_mem hi
    obtain ⟨j, hj, hmax⟩ := (L.erase i).exists_max_image r (card_pos.mp (by omega))
    have cj := card_erase_of_mem hj
    obtain ⟨a, ha, _⟩ := ((L.erase i).erase j).exists_min_image r (card_pos.mp (by omega))
    have ca := card_erase_of_mem ha
    obtain ⟨b, hb, _⟩ :=
      (((L.erase i).erase j).erase a).exists_max_image r (card_pos.mp (by omega))
    have cb := card_erase_of_mem hb
    obtain ⟨S, hS, sep⟩ := ih ((((L.erase i).erase j).erase a).erase b) (by omega)
    simp only [mem_erase] at hj ha hb
    obtain ⟨hji, hjL⟩ := hj
    obtain ⟨haj, hai, haL⟩ := ha
    obtain ⟨hba, hbj, hbi, hbL⟩ := hb
    let X (x : Fin (k + 1) → Bool) := S fun t => x t.succ
    have inner (x) : i ∉ X x ∧ j ∉ X x ∧ a ∉ X x ∧ b ∉ X x ∧ X x ⊆ L := by
      have hx (z) (hz : z ∈ X x) := hS (fun t => x t.succ) hz
      simp only [mem_erase] at hx
      exact ⟨fun h => (hx i h).2.2.2.1 rfl, fun h => (hx j h).2.2.1 rfl,
        fun h => (hx a h).2.1 rfl, fun h => (hx b h).1 rfl, fun z h => (hx z h).2.2.2.2⟩
    let side (p : Bool) (x) := if p then insert j (insert b (X x)) else insert i (insert a (X x))
    have sub (p x) : side p x ⊆ L := by
      obtain ⟨_, _, _, _, hxL⟩ := inner x
      cases p
      · exact insert_subset_iff.mpr ⟨hi, insert_subset_iff.mpr ⟨haL, hxL⟩⟩
      · exact insert_subset_iff.mpr ⟨hjL, insert_subset_iff.mpr ⟨hbL, hxL⟩⟩
    -- Matching bits add a common pair, leaving both differences unchanged.
    have same (p x y) (h : Bracket r (X x) (X y)) : Bracket r (side p x) (side p y) := by
      obtain ⟨hix, hjx, hax, hbx, _⟩ := inner x
      obtain ⟨hiy, hjy, hay, hby, _⟩ := inner y
      cases p
      · exact (h.insert_fresh hax hay).insert_fresh
          (by simp [hai.symm, hix]) (by simp [hai.symm, hiy])
      · exact (h.insert_fresh hbx hby).insert_fresh
          (by simp [hbj.symm, hjx]) (by simp [hbj.symm, hjy])
    -- At the first differing bit, i and j enclose the entire left difference.
    have cross (x y) : Bracket r (side false x) (side true y) := by
      obtain ⟨hiy, _, hay, _, _⟩ := inner y
      have hjx := (inner x).2.1
      refine ⟨i, ?_, j, ?_, Nonempty.ne_empty ⟨a, ?_⟩, ?_⟩
      · simp [side, hji.symm, hbi.symm, hiy]
      · simp [side, hji, haj.symm, hjx]
      · simp [side, hai, haj, hba.symm, hay]
      · intro z hz
        have hzL := sub false x (mem_sdiff.mp hz).1
        refine ⟨hmin z hzL, ?_⟩
        by_cases he : z = i
        · exact he ▸ hmin j hjL
        · exact hmax z (mem_erase.mpr ⟨he, hzL⟩)
    refine ⟨fun x => side (x 0) x, fun x => sub _ x, ?_⟩
    intro x y hxy
    dsimp only
    by_cases e : x 0 = y 0
    · have ht : (fun t : Fin k => x t.succ) ≠ (fun t => y t.succ) := by
        intro h
        exact hxy (funext fun t => Fin.cases e (fun n => congrFun h n) t)
      rw [e]
      exact (sep _ _ ht).imp (same (y 0) x y) (same (y 0) y x)
    · cases ex : x 0 <;> cases ey : y 0
      · exact (e (ex.trans ey.symm)).elim
      · exact Or.inl (cross x y)
      · exact Or.inr (cross y x)
      · exact (e (ex.trans ey.symm)).elim

end CutTail
